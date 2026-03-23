#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import re
import threading
import time
from flask import Flask, render_template_string, request, jsonify


# ----------------------------------------------------------------------
# Intel 8086 Emulator
# ----------------------------------------------------------------------
class CPU8086:
    """Intel 8086 CPU emulator with memory and register simulation."""
    def __init__(self, memory_size=1024 * 1024):
        self.memory = bytearray(memory_size)
        self.ax = 0
        self.bx = 0
        self.cx = 0
        self.dx = 0
        self.si = 0
        self.di = 0
        self.bp = 0
        self.sp = 0xFFFF
        self.cs = 0
        self.ds = 0
        self.ss = 0
        self.es = 0
        self.ip = 0
        # flags
        self.cf = 0
        self.pf = 0
        self.af = 0
        self.zf = 0
        self.sf = 0
        self.of = 0
        self.tf = 0
        self.if_flag = 1
        self.df = 0
        # output
        self.video_buffer = [[' '] * 80 for _ in range(25)]
        self.output_text = ""
        self.halted = False
        self.instruction_count = 0
        self.max_instructions = 0
        self.delay_us = 0
        self.running = False
        self.step_mode = False

    def phys_addr(self, seg, off):
        return (seg << 4) + off & 0xFFFFF

    def read_byte(self, seg, off):
        addr = self.phys_addr(seg, off)
        if addr >= len(self.memory):
            raise Exception(f"Memory read out of bounds: {addr:05X}")
        return self.memory[addr]

    def write_byte(self, seg, off, val):
        addr = self.phys_addr(seg, off)
        if addr >= len(self.memory):
            raise Exception(f"Memory write out of bounds: {addr:05X}")
        self.memory[addr] = val & 0xFF
        if 0xB8000 <= addr < 0xB8FA0:
            col = (addr - 0xB8000) % 2
            idx = (addr - 0xB8000) // 2
            if col == 0:
                row = idx // 80
                col_idx = idx % 80
                if row < 25:
                    self.video_buffer[row][col_idx] = chr(val)

    def read_word(self, seg, off):
        low = self.read_byte(seg, off)
        high = self.read_byte(seg, off + 1)
        return (high << 8) | low

    def write_word(self, seg, off, val):
        self.write_byte(seg, off, val & 0xFF)
        self.write_byte(seg, off + 1, (val >> 8) & 0xFF)

    def push_word(self, val):
        self.sp = (self.sp - 2) & 0xFFFF
        self.write_word(self.ss, self.sp, val)

    def pop_word(self):
        val = self.read_word(self.ss, self.sp)
        self.sp = (self.sp + 2) & 0xFFFF
        return val

    def set_flags_16(self, result, op1, op2, is_add=True):
        self.zf = 1 if (result & 0xFFFF) == 0 else 0
        self.sf = 1 if (result & 0x8000) != 0 else 0
        if is_add:
            self.cf = 1 if (result & 0x10000) != 0 else 0
        else:
            self.cf = 1 if op1 < op2 else 0
        parity = bin(result & 0xFF).count('1') % 2
        self.pf = 1 if parity == 0 else 0
        sign_op1 = (op1 & 0x8000) != 0
        sign_op2 = (op2 & 0x8000) != 0
        sign_res = (result & 0x8000) != 0
        if is_add:
            self.of = 1 if (sign_op1 == sign_op2 and sign_op1 != sign_res) else 0
        else:
            self.of = 1 if (sign_op1 != sign_op2 and sign_op1 != sign_res) else 0

    def set_flags_8(self, result, op1, op2, is_add=True):
        self.zf = 1 if (result & 0xFF) == 0 else 0
        self.sf = 1 if (result & 0x80) != 0 else 0
        if is_add:
            self.cf = 1 if (result & 0x100) != 0 else 0
        else:
            self.cf = 1 if op1 < op2 else 0
        parity = bin(result & 0xFF).count('1') % 2
        self.pf = 1 if parity == 0 else 0
        sign_op1 = (op1 & 0x80) != 0
        sign_op2 = (op2 & 0x80) != 0
        sign_res = (result & 0x80) != 0
        if is_add:
            self.of = 1 if (sign_op1 == sign_op2 and sign_op1 != sign_res) else 0
        else:
            self.of = 1 if (sign_op1 != sign_op2 and sign_op1 != sign_res) else 0

    def fetch_byte(self):
        val = self.read_byte(self.cs, self.ip)
        self.ip = (self.ip + 1) & 0xFFFF
        return val

    def fetch_word(self):
        low = self.fetch_byte()
        high = self.fetch_byte()
        return (high << 8) | low

    def decode_modrm(self, modrm):
        mod = (modrm >> 6) & 3
        reg = (modrm >> 3) & 7
        rm = modrm & 7
        return mod, reg, rm

    def get_reg16(self, reg):
        return [self.ax, self.cx, self.dx, self.bx, self.sp, self.bp, self.si, self.di][reg]

    def set_reg16(self, reg, val):
        if reg == 0:
            self.ax = val & 0xFFFF
        elif reg == 1:
            self.cx = val & 0xFFFF
        elif reg == 2:
            self.dx = val & 0xFFFF
        elif reg == 3:
            self.bx = val & 0xFFFF
        elif reg == 4:
            self.sp = val & 0xFFFF
        elif reg == 5:
            self.bp = val & 0xFFFF
        elif reg == 6:
            self.si = val & 0xFFFF
        elif reg == 7:
            self.di = val & 0xFFFF

    def get_reg8(self, reg):
        if reg < 4:
            return [self.ax & 0xFF, self.cx & 0xFF, self.dx & 0xFF, self.bx & 0xFF][reg]
        else:
            return [self.ax >> 8, self.cx >> 8, self.dx >> 8, self.bx >> 8][reg - 4]

    def set_reg8(self, reg, val):
        val &= 0xFF
        if reg < 4:
            if reg == 0:
                self.ax = (self.ax & 0xFF00) | val
            elif reg == 1:
                self.cx = (self.cx & 0xFF00) | val
            elif reg == 2:
                self.dx = (self.dx & 0xFF00) | val
            elif reg == 3:
                self.bx = (self.bx & 0xFF00) | val
        else:
            if reg == 4:
                self.ax = (self.ax & 0x00FF) | (val << 8)
            elif reg == 5:
                self.cx = (self.cx & 0x00FF) | (val << 8)
            elif reg == 6:
                self.dx = (self.dx & 0x00FF) | (val << 8)
            elif reg == 7:
                self.bx = (self.bx & 0x00FF) | (val << 8)

    def get_ea(self, mod, rm, default_seg='ds'):
        if mod == 3:
            return None, None
        if mod == 0 and rm == 6:
            disp = self.fetch_word()
            addr = disp
            seg = self.ds
        elif mod == 0:
            if rm == 0:
                addr = self.bx + self.si
            elif rm == 1:
                addr = self.bx + self.di
            elif rm == 2:
                addr = self.bp + self.si
            elif rm == 3:
                addr = self.bp + self.di
            elif rm == 4:
                addr = self.si
            elif rm == 5:
                addr = self.di
            elif rm == 6:
                addr = self.bp
            elif rm == 7:
                addr = self.bx
            seg = self.ds if rm not in (2, 3, 6) else self.ss
        elif mod == 1:
            disp = self.fetch_byte()
            if disp & 0x80:
                disp |= 0xFF00
            if rm == 0:
                addr = self.bx + self.si + disp
            elif rm == 1:
                addr = self.bx + self.di + disp
            elif rm == 2:
                addr = self.bp + self.si + disp
            elif rm == 3:
                addr = self.bp + self.di + disp
            elif rm == 4:
                addr = self.si + disp
            elif rm == 5:
                addr = self.di + disp
            elif rm == 6:
                addr = self.bp + disp
            elif rm == 7:
                addr = self.bx + disp
            seg = self.ds if rm not in (2, 3, 6) else self.ss
        elif mod == 2:
            disp = self.fetch_word()
            if rm == 0:
                addr = self.bx + self.si + disp
            elif rm == 1:
                addr = self.bx + self.di + disp
            elif rm == 2:
                addr = self.bp + self.si + disp
            elif rm == 3:
                addr = self.bp + self.di + disp
            elif rm == 4:
                addr = self.si + disp
            elif rm == 5:
                addr = self.di + disp
            elif rm == 6:
                addr = self.bp + disp
            elif rm == 7:
                addr = self.bx + disp
            seg = self.ds if rm not in (2, 3, 6) else self.ss
        else:
            raise Exception("Invalid ModRM")
        addr &= 0xFFFF
        return seg, addr

    def execute_instruction(self):
        if self.halted:
            return False
        opcode = self.fetch_byte()
        if opcode == 0xCD:
            int_num = self.fetch_byte()
            self.handle_interrupt(int_num)
        elif opcode == 0xEB:
            disp = self.fetch_byte()
            if disp & 0x80:
                disp |= 0xFF00
            self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0xE9:
            disp = self.fetch_word()
            self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0xEA:
            off = self.fetch_word()
            seg = self.fetch_word()
            self.ip = off
            self.cs = seg
        elif opcode == 0x74:
            disp = self.fetch_byte()
            if self.zf:
                if disp & 0x80:
                    disp |= 0xFF00
                self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0x75:
            disp = self.fetch_byte()
            if not self.zf:
                if disp & 0x80:
                    disp |= 0xFF00
                self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0x72:
            disp = self.fetch_byte()
            if self.cf:
                if disp & 0x80:
                    disp |= 0xFF00
                self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0x73:
            disp = self.fetch_byte()
            if not self.cf:
                if disp & 0x80:
                    disp |= 0xFF00
                self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0x7C:
            disp = self.fetch_byte()
            if (self.sf != self.of):
                if disp & 0x80:
                    disp |= 0xFF00
                self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0x7D:
            disp = self.fetch_byte()
            if (self.sf == self.of):
                if disp & 0x80:
                    disp |= 0xFF00
                self.ip = (self.ip + disp) & 0xFFFF
        elif 0xB0 <= opcode <= 0xB7:
            reg = opcode - 0xB0
            imm = self.fetch_byte()
            self.set_reg8(reg, imm)
        elif 0xB8 <= opcode <= 0xBF:
            reg = opcode - 0xB8
            imm = self.fetch_word()
            self.set_reg16(reg, imm)
        elif 0x50 <= opcode <= 0x57:
            reg = opcode - 0x50
            self.push_word(self.get_reg16(reg))
        elif 0x58 <= opcode <= 0x5F:
            reg = opcode - 0x58
            self.set_reg16(reg, self.pop_word())
        elif 0x40 <= opcode <= 0x47:
            reg = opcode - 0x40
            val = self.get_reg16(reg)
            new_val = (val + 1) & 0xFFFF
            self.set_reg16(reg, new_val)
            self.set_flags_16(new_val, val, 1, True)
        elif 0x48 <= opcode <= 0x4F:
            reg = opcode - 0x48
            val = self.get_reg16(reg)
            new_val = (val - 1) & 0xFFFF
            self.set_reg16(reg, new_val)
            self.set_flags_16(new_val, val, 1, False)
        elif opcode == 0xE8:
            disp = self.fetch_word()
            self.push_word(self.ip)
            self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0x9A:
            off = self.fetch_word()
            seg = self.fetch_word()
            self.push_word(self.cs)
            self.push_word(self.ip)
            self.cs = seg
            self.ip = off
        elif opcode == 0xC3:
            self.ip = self.pop_word()
        elif opcode == 0xCB:
            self.ip = self.pop_word()
            self.cs = self.pop_word()
        elif opcode == 0xE2:
            disp = self.fetch_byte()
            self.cx = (self.cx - 1) & 0xFFFF
            if self.cx != 0:
                if disp & 0x80:
                    disp |= 0xFF00
                self.ip = (self.ip + disp) & 0xFFFF
        elif opcode == 0xF4:
            self.halted = True
        elif (opcode & 0xFC) == 0x88:
            modrm = self.fetch_byte()
            mod, reg, rm = self.decode_modrm(modrm)
            if opcode == 0x88:
                if mod == 3:
                    self.set_reg8(rm, self.get_reg8(reg))
                else:
                    seg, ea = self.get_ea(mod, rm)
                    if seg is not None:
                        self.write_byte(seg, ea, self.get_reg8(reg))
            elif opcode == 0x89:
                if mod == 3:
                    self.set_reg16(rm, self.get_reg16(reg))
                else:
                    seg, ea = self.get_ea(mod, rm)
                    if seg is not None:
                        self.write_word(seg, ea, self.get_reg16(reg))
            elif opcode == 0x8A:
                if mod == 3:
                    self.set_reg8(reg, self.get_reg8(rm))
                else:
                    seg, ea = self.get_ea(mod, rm)
                    if seg is not None:
                        self.set_reg8(reg, self.read_byte(seg, ea))
            elif opcode == 0x8B:
                if mod == 3:
                    self.set_reg16(reg, self.get_reg16(rm))
                else:
                    seg, ea = self.get_ea(mod, rm)
                    if seg is not None:
                        self.set_reg16(reg, self.read_word(seg, ea))
        elif (opcode & 0xFC) == 0x00:
            modrm = self.fetch_byte()
            mod, reg, rm = self.decode_modrm(modrm)
            is_8bit = (opcode & 2) == 0
            if is_8bit:
                if mod == 3:
                    src = self.get_reg8(reg)
                    dst = self.get_reg8(rm)
                else:
                    seg, ea = self.get_ea(mod, rm)
                    dst = self.read_byte(seg, ea)
                    src = self.get_reg8(reg)
                if opcode == 0x00:
                    res = dst + src
                    if mod == 3:
                        self.set_reg8(rm, res)
                    else:
                        self.write_byte(seg, ea, res)
                    self.set_flags_8(res, dst, src, True)
                elif opcode == 0x08:
                    res = dst | src
                    if mod == 3:
                        self.set_reg8(rm, res)
                    else:
                        self.write_byte(seg, ea, res)
                    self.set_flags_8(res, dst, src, False)
                elif opcode == 0x20:
                    res = dst & src
                    if mod == 3:
                        self.set_reg8(rm, res)
                    else:
                        self.write_byte(seg, ea, res)
                    self.set_flags_8(res, dst, src, False)
                elif opcode == 0x28:
                    res = dst - src
                    if mod == 3:
                        self.set_reg8(rm, res)
                    else:
                        self.write_byte(seg, ea, res)
                    self.set_flags_8(res, dst, src, False)
                elif opcode == 0x30:
                    res = dst ^ src
                    if mod == 3:
                        self.set_reg8(rm, res)
                    else:
                        self.write_byte(seg, ea, res)
                    self.set_flags_8(res, dst, src, False)
                elif opcode == 0x38:
                    res = dst - src
                    self.set_flags_8(res, dst, src, False)
            else:
                if mod == 3:
                    src = self.get_reg16(reg)
                    dst = self.get_reg16(rm)
                else:
                    seg, ea = self.get_ea(mod, rm)
                    dst = self.read_word(seg, ea)
                    src = self.get_reg16(reg)
                if opcode == 0x01:
                    res = dst + src
                    if mod == 3:
                        self.set_reg16(rm, res)
                    else:
                        self.write_word(seg, ea, res)
                    self.set_flags_16(res, dst, src, True)
                elif opcode == 0x09:
                    res = dst | src
                    if mod == 3:
                        self.set_reg16(rm, res)
                    else:
                        self.write_word(seg, ea, res)
                    self.set_flags_16(res, dst, src, False)
                elif opcode == 0x21:
                    res = dst & src
                    if mod == 3:
                        self.set_reg16(rm, res)
                    else:
                        self.write_word(seg, ea, res)
                    self.set_flags_16(res, dst, src, False)
                elif opcode == 0x29:
                    res = dst - src
                    if mod == 3:
                        self.set_reg16(rm, res)
                    else:
                        self.write_word(seg, ea, res)
                    self.set_flags_16(res, dst, src, False)
                elif opcode == 0x31:
                    res = dst ^ src
                    if mod == 3:
                        self.set_reg16(rm, res)
                    else:
                        self.write_word(seg, ea, res)
                    self.set_flags_16(res, dst, src, False)
                elif opcode == 0x39:
                    res = dst - src
                    self.set_flags_16(res, dst, src, False)
        elif (opcode & 0xFC) == 0x04:
            imm = self.fetch_byte() if opcode & 2 else self.fetch_word()
            if opcode == 0x04:
                res = (self.ax & 0xFF) + imm
                self.ax = (self.ax & 0xFF00) | (res & 0xFF)
                self.set_flags_8(res, self.ax & 0xFF, imm, True)
            elif opcode == 0x05:
                res = self.ax + imm
                self.ax = res & 0xFFFF
                self.set_flags_16(res, self.ax - imm, imm, True)
            elif opcode == 0x0C:
                res = (self.ax & 0xFF) | imm
                self.ax = (self.ax & 0xFF00) | (res & 0xFF)
                self.set_flags_8(res, self.ax & 0xFF, imm, False)
            elif opcode == 0x0D:
                res = self.ax | imm
                self.ax = res & 0xFFFF
                self.set_flags_16(res, self.ax ^ imm, imm, False)
        else:
            print(f"Unknown opcode: {opcode:02X} at {self.cs:04X}:{self.ip - 1:04X}")
            self.halted = True

        self.instruction_count += 1
        return True

    def handle_interrupt(self, num):
        if num == 0x10:
            ah = (self.ax >> 8) & 0xFF
            if ah == 0x0E:
                al = self.ax & 0xFF
                self.output_text += chr(al)
                for row in range(25):
                    for col in range(80):
                        if self.video_buffer[row][col] == ' ':
                            self.video_buffer[row][col] = chr(al)
                            break
                    else:
                        continue
                    break
        elif num == 0x20:
            print("[CPU] Halted by INT 0x20")
            self.halted = True
        else:
            print(f"[CPU] Halted by unknown interrupt {num}")
            self.halted = True

    def run(self):
        self.running = True
        while self.running and not self.halted:
            if self.max_instructions and self.instruction_count >= self.max_instructions:
                self.halted = True
                break
            self.execute_instruction()
            if self.delay_us > 0:
                time.sleep(self.delay_us / 1_000_000)
            if self.step_mode:
                self.running = False
                self.step_mode = False
                break

    def reset(self):
        self.ax = 0
        self.bx = 0
        self.cx = 0
        self.dx = 0
        self.si = 0
        self.di = 0
        self.bp = 0
        self.sp = 0xFFFF
        self.cs = 0
        self.ds = 0
        self.ss = 0
        self.es = 0
        self.ip = 0
        self.cf = self.pf = self.af = self.zf = self.sf = self.of = 0
        self.halted = False
        self.instruction_count = 0
        self.output_text = ""
        self.video_buffer = [[' '] * 80 for _ in range(25)]

    def load_binary(self, data, offset_seg, offset_off):
        addr = self.phys_addr(offset_seg, offset_off)
        for i, b in enumerate(data):
            if addr + i < len(self.memory):
                self.memory[addr + i] = b

    def get_state(self):
        return {
            'ax': self.ax, 'bx': self.bx, 'cx': self.cx, 'dx': self.dx,
            'si': self.si, 'di': self.di, 'bp': self.bp, 'sp': self.sp,
            'cs': self.cs, 'ds': self.ds, 'ss': self.ss, 'es': self.es,
            'ip': self.ip,
            'cf': self.cf, 'pf': self.pf, 'af': self.af, 'zf': self.zf,
            'sf': self.sf, 'of': self.of,
            'halted': self.halted,
            'instructions': self.instruction_count,
            'video': [''.join(row) for row in self.video_buffer],
            'output': self.output_text
        }


# ----------------------------------------------------------------------
# Assembler
# ----------------------------------------------------------------------
class Assembler:
    """Simple assembler for a subset of 8086 instructions."""
    def __init__(self):
        self.labels = {}
        self.org = 0x0100
        self.code = bytearray()
        self.current_addr = 0

    def assemble(self, source):
        self.labels.clear()
        self.code = bytearray()
        lines = source.splitlines()

        self.current_addr = self.org
        for line in lines:
            line = line.split(';')[0].strip()
            if not line:
                continue
            if line.endswith(':'):
                label = line[:-1].strip()
                self.labels[label] = self.current_addr
                print(f"[Assembler] Label {label} -> {self.current_addr:04X}")
            else:
                self.current_addr += self.estimate_instruction_size(line)

        self.current_addr = self.org
        for line in lines:
            line = line.split(';')[0].strip()
            if not line or line.endswith(':'):
                continue
            print(f"[Assembler] Emitting: {line}")
            self.emit_instruction(line)

        hexcode = ' '.join(f'{b:02X}' for b in self.code)
        print(f"[Assembler] Generated {len(self.code)} bytes at {self.org:04X}: {hexcode}")
        return bytes(self.code), self.org

    def estimate_instruction_size(self, instr):
        mnem = instr.split()[0].upper()
        if mnem in ['MOV', 'ADD', 'SUB', 'CMP', 'AND', 'OR', 'XOR']:
            return 3
        elif mnem in ['JMP', 'CALL']:
            return 3
        elif mnem in ['JZ', 'JNZ', 'JC', 'JNC', 'JL', 'JGE', 'LOOP']:
            return 2
        elif mnem in ['PUSH', 'POP', 'INC', 'DEC']:
            return 1
        elif mnem in ['INT', 'RET']:
            return 2
        elif mnem == 'HLT':
            return 1
        else:
            return 3

    def parse_operand(self, op):
        op = op.strip()
        reg16 = {'ax': 0, 'cx': 1, 'dx': 2, 'bx': 3, 'sp': 4, 'bp': 5, 'si': 6, 'di': 7}
        reg8 = {'al': 0, 'ah': 4, 'bl': 3, 'bh': 7, 'cl': 1, 'ch': 5, 'dl': 2, 'dh': 6}
        if op in reg16:
            return ('reg16', reg16[op])
        if op in reg8:
            return ('reg8', reg8[op])
        if (op.startswith("'") and op.endswith("'")) or (op.startswith('"') and op.endswith('"')):
            return ('imm', ord(op[1]))
        if op.startswith('0x') or op.startswith('0X'):
            return ('imm', int(op[2:], 16))
        if op.isdigit():
            return ('imm', int(op))
        if op in self.labels:
            return ('label', self.labels[op])
        return ('label', op)

    def emit_instruction(self, instr):
        parts = instr.split(None, 1)
        mnem = parts[0].upper()
        operands = parts[1] if len(parts) > 1 else ''
        if mnem == 'ORG':
            pass
        elif mnem == 'MOV':
            self.emit_mov(operands)
        elif mnem == 'ADD':
            self.emit_arith(0x00, 0x01, operands)
        elif mnem == 'SUB':
            self.emit_arith(0x28, 0x29, operands)
        elif mnem == 'CMP':
            self.emit_arith(0x38, 0x39, operands)
        elif mnem == 'AND':
            self.emit_arith(0x20, 0x21, operands)
        elif mnem == 'OR':
            self.emit_arith(0x08, 0x09, operands)
        elif mnem == 'XOR':
            self.emit_arith(0x30, 0x31, operands)
        elif mnem == 'JMP':
            self.emit_jmp(operands)
        elif mnem == 'JZ':
            self.emit_jcc(0x74, operands)
        elif mnem == 'JNZ':
            self.emit_jcc(0x75, operands)
        elif mnem == 'JC':
            self.emit_jcc(0x72, operands)
        elif mnem == 'JNC':
            self.emit_jcc(0x73, operands)
        elif mnem == 'JL':
            self.emit_jcc(0x7C, operands)
        elif mnem == 'JGE':
            self.emit_jcc(0x7D, operands)
        elif mnem == 'INT':
            self.emit_int(operands)
        elif mnem == 'PUSH':
            self.emit_push(operands)
        elif mnem == 'POP':
            self.emit_pop(operands)
        elif mnem == 'CALL':
            self.emit_call(operands)
        elif mnem == 'RET':
            self.emit_ret()
        elif mnem == 'LOOP':
            self.emit_loop(operands)
        elif mnem == 'INC':
            self.emit_inc(operands)
        elif mnem == 'DEC':
            self.emit_dec(operands)
        elif mnem == 'HLT':
            self.code.append(0xF4)
            self.current_addr += 1
        else:
            raise Exception(f"Unknown instruction: {mnem}")

    def emit_mov(self, operands):
        ops = [x.strip() for x in operands.split(', ')]
        if len(ops) != 2:
            tokens = operands.split()
            if len(tokens) >= 2:
                ops = [tokens[0], ' '.join(tokens[1:])]
            else:
                raise Exception(f"MOV requires two operands, got: '{operands}'")
        dest, src = ops[0], ops[1]
        dest_type, dest_val = self.parse_operand(dest)
        src_type, src_val = self.parse_operand(src)
        print(f"[Assembler] MOV dest={dest} src={src} dest_type={dest_type} dest_val={dest_val} src_type={src_type} src_val={src_val}")

        if dest_type in ('reg16', 'reg8') and src_type == 'imm':
            if dest_type == 'reg16':
                self.code.append(0xB8 + dest_val)
                self.code.append(src_val & 0xFF)
                self.code.append((src_val >> 8) & 0xFF)
                self.current_addr += 3
            else:
                self.code.append(0xB0 + dest_val)
                self.code.append(src_val & 0xFF)
                self.current_addr += 2
            return
        if dest_type == 'reg16' and src_type == 'reg16':
            self.code.append(0x89)
            modrm = 0xC0 | (src_val << 3) | dest_val
            self.code.append(modrm)
            self.current_addr += 2
            return
        if dest_type == 'reg8' and src_type == 'reg8':
            self.code.append(0x88)
            modrm = 0xC0 | (src_val << 3) | dest_val
            self.code.append(modrm)
            self.current_addr += 2
            return
        if dest_type == 'reg16' and src_type == 'label':
            self.code.append(0xB8 + dest_val)
            self.code.append(src_val & 0xFF)
            self.code.append((src_val >> 8) & 0xFF)
            self.current_addr += 3
            return
        raise Exception(f"Unsupported MOV operands: {dest}, {src}")

    def emit_arith(self, op8, op16, operands):
        ops = [x.strip() for x in operands.split(',')]
        if len(ops) != 2:
            tokens = operands.split()
            if len(tokens) >= 2:
                ops = [tokens[0], ' '.join(tokens[1:])]
            else:
                raise Exception(f"Arithmetic requires two operands, got: '{operands}'")
        dest, src = ops[0], ops[1]
        dest_type, dest_val = self.parse_operand(dest)
        src_type, src_val = self.parse_operand(src)

        if dest_type in ('reg16', 'reg8') and src_type == 'imm':
            if dest_type == 'reg16':
                if -128 <= src_val <= 127:
                    self.code.append(0x83)
                    ext_map = {0x00: 0, 0x08: 1, 0x20: 4, 0x28: 5, 0x30: 6, 0x38: 7,
                                0x01: 0, 0x09: 1, 0x21: 4, 0x29: 5, 0x31: 6, 0x39: 7}
                    ext = ext_map.get(op16, 0)
                    modrm = 0xC0 | (ext << 3) | dest_val
                    self.code.append(modrm)
                    self.code.append(src_val & 0xFF)
                    self.current_addr += 3
                else:
                    self.code.append(0x81)
                    ext_map = {0x00: 0, 0x08: 1, 0x20: 4, 0x28: 5, 0x30: 6, 0x38: 7,
                                0x01: 0, 0x09: 1, 0x21: 4, 0x29: 5, 0x31: 6, 0x39: 7}
                    ext = ext_map.get(op16, 0)
                    modrm = 0xC0 | (ext << 3) | dest_val
                    self.code.append(modrm)
                    self.code.append(src_val & 0xFF)
                    self.code.append((src_val >> 8) & 0xFF)
                    self.current_addr += 4
            else:
                if dest_val == 0:
                    self.code.append(op8 + 0x04)
                    self.code.append(src_val & 0xFF)
                    self.current_addr += 2
                else:
                    self.code.append(0x80)
                    ext_map = {0x00: 0, 0x08: 1, 0x20: 4, 0x28: 5, 0x30: 6, 0x38: 7}
                    ext = ext_map.get(op8, 0)
                    modrm = 0xC0 | (ext << 3) | dest_val
                    self.code.append(modrm)
                    self.code.append(src_val & 0xFF)
                    self.current_addr += 3
            return
        if dest_type in ('reg16', 'reg8') and src_type in ('reg16', 'reg8'):
            if dest_type == 'reg16' and src_type == 'reg16':
                self.code.append(op16)
                modrm = 0xC0 | (src_val << 3) | dest_val
                self.code.append(modrm)
                self.current_addr += 2
            elif dest_type == 'reg8' and src_type == 'reg8':
                self.code.append(op8)
                modrm = 0xC0 | (src_val << 3) | dest_val
                self.code.append(modrm)
                self.current_addr += 2
            return
        raise Exception(f"Unsupported arithmetic operands: {dest}, {src}")

    def emit_jmp(self, operands):
        label = operands.strip()
        if label in self.labels:
            target = self.labels[label]
            offset = target - (self.current_addr + 3)
            self.code.append(0xE9)
            self.code.append(offset & 0xFF)
            self.code.append((offset >> 8) & 0xFF)
            self.current_addr += 3
        else:
            raise Exception(f"Undefined label: {label}")

    def emit_jcc(self, opcode, operands):
        label = operands.strip()
        if label in self.labels:
            target = self.labels[label]
            offset = target - (self.current_addr + 2)
            if -128 <= offset <= 127:
                self.code.append(opcode)
                self.code.append(offset & 0xFF)
                self.current_addr += 2
            else:
                raise Exception("Short jump out of range")
        else:
            raise Exception(f"Undefined label: {label}")

    def emit_int(self, operands):
        num = int(operands.strip(), 0)
        self.code.append(0xCD)
        self.code.append(num & 0xFF)
        self.current_addr += 2

    def emit_push(self, operands):
        reg = operands.strip().lower()
        reg_map = {'ax': 0x50, 'cx': 0x51, 'dx': 0x52, 'bx': 0x53,
                   'sp': 0x54, 'bp': 0x55, 'si': 0x56, 'di': 0x57}
        if reg in reg_map:
            self.code.append(reg_map[reg])
            self.current_addr += 1
        else:
            raise Exception(f"Unsupported PUSH: {reg}")

    def emit_pop(self, operands):
        reg = operands.strip().lower()
        reg_map = {'ax': 0x58, 'cx': 0x59, 'dx': 0x5A, 'bx': 0x5B,
                   'sp': 0x5C, 'bp': 0x5D, 'si': 0x5E, 'di': 0x5F}
        if reg in reg_map:
            self.code.append(reg_map[reg])
            self.current_addr += 1
        else:
            raise Exception(f"Unsupported POP: {reg}")

    def emit_call(self, operands):
        label = operands.strip()
        if label in self.labels:
            target = self.labels[label]
            offset = target - (self.current_addr + 3)
            self.code.append(0xE8)
            self.code.append(offset & 0xFF)
            self.code.append((offset >> 8) & 0xFF)
            self.current_addr += 3
        else:
            raise Exception(f"Undefined label: {label}")

    def emit_ret(self):
        self.code.append(0xC3)
        self.current_addr += 1

    def emit_loop(self, operands):
        label = operands.strip()
        if label in self.labels:
            target = self.labels[label]
            offset = target - (self.current_addr + 2)
            if -128 <= offset <= 127:
                self.code.append(0xE2)
                self.code.append(offset & 0xFF)
                self.current_addr += 2
            else:
                raise Exception("LOOP out of range")
        else:
            raise Exception(f"Undefined label: {label}")

    def emit_inc(self, operands):
        reg = operands.strip().lower()
        reg_map = {'ax': 0x40, 'cx': 0x41, 'dx': 0x42, 'bx': 0x43,
                   'sp': 0x44, 'bp': 0x45, 'si': 0x46, 'di': 0x47}
        if reg in reg_map:
            self.code.append(reg_map[reg])
            self.current_addr += 1
        else:
            raise Exception(f"Unsupported INC: {reg}")

    def emit_dec(self, operands):
        reg = operands.strip().lower()
        reg_map = {'ax': 0x48, 'cx': 0x49, 'dx': 0x4A, 'bx': 0x4B,
                   'sp': 0x4C, 'bp': 0x4D, 'si': 0x4E, 'di': 0x4F}
        if reg in reg_map:
            self.code.append(reg_map[reg])
            self.current_addr += 1
        else:
            raise Exception(f"Unsupported DEC: {reg}")


# ----------------------------------------------------------------------
# Flask web server
# ----------------------------------------------------------------------
app = Flask(__name__)
cpu = CPU8086(memory_size=1024 * 1024)
emulation_thread = None
assembler = Assembler()

HTML_TEMPLATE = '''
<!DOCTYPE html>
<html>
<head>
    <title>Intel 8086 Emulator</title>
    <style>
        body { font-family: monospace; background: #000; color: #0f0; margin: 20px; }
        .container { max-width: 1200px; margin: auto; }
        .panel { background: #111; border: 1px solid #0f0; padding: 10px; margin-bottom: 20px; }
        .registers { display: grid; grid-template-columns: repeat(4, 1fr); gap: 5px; }
        .flags { display: inline-block; margin-left: 20px; }
        .video { font-family: monospace; background: #000; border: 1px solid #0f0; padding: 5px; white-space: pre; overflow-x: auto; }
        .output { background: #111; border: 1px solid #0f0; padding: 5px; height: 100px; overflow-y: auto; }
        button, input, select, textarea { background: #222; color: #0f0; border: 1px solid #0f0; padding: 5px; margin: 2px; cursor: pointer; font-family: monospace; }
        button:hover { background: #0f0; color: #000; }
        textarea { width: 100%; height: 200px; background: #111; }
        .status { font-weight: bold; }
    </style>
</head>
<body>
<div class="container">
    <h1>Intel 8086 Emulator</h1>
    <div class="panel">
        <h3>Assembler Code</h3>
        <form id="assembleForm">
            <textarea name="source" id="source" rows="10" cols="80">
; Example: Hello, World!
ORG 0x0100

start:
    mov ah, 0x0E
    mov al, 'H'
    int 0x10
    mov al, 'e'
    int 0x10
    mov al, 'l'
    int 0x10
    mov al, 'l'
    int 0x10
    mov al, 'o'
    int 0x10
    mov al, ','
    int 0x10
    mov al, ' '
    int 0x10
    mov al, 'W'
    int 0x10
    mov al, 'o'
    int 0x10
    mov al, 'r'
    int 0x10
    mov al, 'l'
    int 0x10
    mov al, 'd'
    int 0x10
    mov al, '!'
    int 0x10
    int 0x20   ; terminate
            </textarea>
            <br>
            <label>Delay (µs/instruction): <input type="number" name="delay_us" value="0" min="0" max="1000000"></label>
            <button type="submit">Assemble & Run</button>
        </form>
        <div>
            <button id="startBtn">Start</button>
            <button id="stopBtn">Stop</button>
            <button id="stepBtn">Step</button>
            <button id="resetBtn">Reset</button>
        </div>
        <div id="status" class="status">Status: ready</div>
    </div>
    <div class="panel">
        <h3>Registers</h3>
        <div class="registers">
            <div>AX: <span id="ax">0000</span></div>
            <div>BX: <span id="bx">0000</span></div>
            <div>CX: <span id="cx">0000</span></div>
            <div>DX: <span id="dx">0000</span></div>
            <div>SI: <span id="si">0000</span></div>
            <div>DI: <span id="di">0000</span></div>
            <div>BP: <span id="bp">0000</span></div>
            <div>SP: <span id="sp">0000</span></div>
            <div>CS: <span id="cs">0000</span></div>
            <div>DS: <span id="ds">0000</span></div>
            <div>SS: <span id="ss">0000</span></div>
            <div>ES: <span id="es">0000</span></div>
            <div>IP: <span id="ip">0000</span></div>
        </div>
        <div class="flags">
            CF: <span id="cf">0</span> PF: <span id="pf">0</span> AF: <span id="af">0</span>
            ZF: <span id="zf">0</span> SF: <span id="sf">0</span> OF: <span id="of">0</span>
        </div>
        <div>Instructions: <span id="instr_count">0</span></div>
    </div>
    <div class="panel">
        <h3>Video Memory (80x25)</h3>
        <div class="video" id="video"></div>
    </div>
    <div class="panel">
        <h3>Output (INT 0x10/0x0E)</h3>
        <div class="output" id="output"></div>
    </div>
</div>
<script>
    let updateInterval = null;

    function fetchState() {
        fetch('/state')
            .then(res => res.json())
            .then(data => {
                for (let reg of ['ax','bx','cx','dx','si','di','bp','sp','cs','ds','ss','es','ip']) {
                    document.getElementById(reg).innerText = data[reg].toString(16).toUpperCase().padStart(4,'0');
                }
                for (let flag of ['cf','pf','af','zf','sf','of']) {
                    document.getElementById(flag).innerText = data[flag];
                }
                document.getElementById('instr_count').innerText = data.instructions;
                if (data.halted) {
                    document.getElementById('status').innerHTML = 'Status: HALTED (HLT or interrupt)';
                } else {
                    document.getElementById('status').innerHTML = 'Status: running';
                }
                let videoHtml = '';
                for (let row of data.video) {
                    videoHtml += row.replace(/ /g, '&nbsp;') + '<br>';
                }
                document.getElementById('video').innerHTML = videoHtml;
                document.getElementById('output').innerHTML = data.output.replace(/\\n/g, '<br>');
            });
    }

    function startAutoRefresh() {
        if (updateInterval) clearInterval(updateInterval);
        updateInterval = setInterval(fetchState, 200);
    }

    function control(action) {
        fetch('/control', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({action: action})
        }).then(() => fetchState());
    }

    document.getElementById('assembleForm').onsubmit = async (e) => {
        e.preventDefault();
        let formData = new FormData(e.target);
        let res = await fetch('/assemble', {method: 'POST', body: formData});
        let data = await res.json();
        if (data.error) {
            alert('Error: ' + data.error);
        } else {
            alert('Assembly successful, started');
            fetchState();
        }
    };
    document.getElementById('startBtn').onclick = () => control('start');
    document.getElementById('stopBtn').onclick = () => control('stop');
    document.getElementById('stepBtn').onclick = () => control('step');
    document.getElementById('resetBtn').onclick = () => control('reset');

    startAutoRefresh();
</script>
</body>
</html>
'''


@app.route('/')
def index():
    return render_template_string(HTML_TEMPLATE)


@app.route('/assemble', methods=['POST'])
def assemble():
    global cpu, emulation_thread, assembler
    source = request.form.get('source', '')
    delay_us = int(request.form.get('delay_us', 0))

    if emulation_thread and emulation_thread.is_alive():
        cpu.running = False
        emulation_thread.join(timeout=0.5)

    cpu.reset()
    cpu.delay_us = delay_us

    org = 0x0100
    for line in source.splitlines():
        line = line.split(';')[0].strip()
        if line.upper().startswith('ORG'):
            parts = line.split()
            if len(parts) > 1:
                org = int(parts[1], 0)
                break
    assembler.org = org
    try:
        binary, load_addr = assembler.assemble(source)
    except Exception as e:
        return jsonify({'error': str(e)})

    seg = load_addr >> 4
    off = load_addr & 0xF
    cpu.load_binary(binary, seg, off)
    cpu.cs = seg
    cpu.ip = off
    cpu.ds = seg
    cpu.ss = seg
    cpu.es = seg

    cpu.running = True
    cpu.halted = False
    emulation_thread = threading.Thread(target=cpu.run)
    emulation_thread.start()
    return jsonify({'status': 'ok'})


@app.route('/control', methods=['POST'])
def control():
    global cpu, emulation_thread
    action = request.json.get('action')
    if action == 'start':
        if not cpu.running and not cpu.halted:
            cpu.running = True
            cpu.step_mode = False
            emulation_thread = threading.Thread(target=cpu.run)
            emulation_thread.start()
    elif action == 'stop':
        cpu.running = False
    elif action == 'step':
        if cpu.halted:
            return jsonify({'error': 'CPU halted'})
        cpu.running = False
        if emulation_thread and emulation_thread.is_alive():
            emulation_thread.join(timeout=0.1)
        cpu.step_mode = True
        cpu.running = True
        emulation_thread = threading.Thread(target=cpu.run)
        emulation_thread.start()
    elif action == 'reset':
        if emulation_thread and emulation_thread.is_alive():
            cpu.running = False
            emulation_thread.join(timeout=0.5)
        cpu.reset()
        cpu.running = False
        cpu.step_mode = False
    return jsonify({'status': 'ok'})


@app.route('/state')
def state():
    return jsonify(cpu.get_state())


if __name__ == '__main__':
    app.run(host='0.0.0.0', port=8087, debug=False, threaded=True)