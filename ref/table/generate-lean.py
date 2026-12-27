#!/usr/bin/env python3
from __future__ import annotations
from typing import *

import sys
import csv
import os
import re
from dataclasses import dataclass



NEWLINE = "\n"
SEPARATOR = "\t"

def ansi_esc(sequence:str) -> str:
	return f"\x1B[{sequence}m"

ANSI_RESET   = ansi_esc("0")
ANSI_RED     = ansi_esc("31")
ANSI_GREEN   = ansi_esc("32")
ANSI_YELLOW  = ansi_esc("33")
ANSI_BLUE    = ansi_esc("34")
ANSI_MAGENTA = ansi_esc("35")
ANSI_CYAN    = ansi_esc("36")

CONVERT_OPERATOR:dict[str,str] = {

	# LATIN UPPERCASE

	"𝐴"	: "A",	"𝑨"	: "A",
	"𝐵"	: "B",	"𝑩"	: "B",
	"𝐶"	: "C",	"𝑪"	: "C",
	"𝐷"	: "D",	"𝑫"	: "D",
	"𝐸"	: "E",	"𝑬"	: "E",
	"𝐹"	: "F",	"𝑭"	: "F",
	"𝐺"	: "G",	"𝑮"	: "G",
	"𝐻"	: "H",	"𝑯"	: "H",
	"𝐼"	: "I",	"𝑰"	: "I",
	"𝐽"	: "J",	"𝑱"	: "J",
	"𝐾"	: "K",	"𝑲"	: "K",
	"𝐿"	: "L",	"𝑳"	: "L",
	"𝑀"	: "M",	"𝑴"	: "M",
	"𝑁"	: "N",	"𝑵"	: "N",
	"𝑂"	: "O",	"𝑶"	: "O",
	"𝑃"	: "P",	"𝑷"	: "P",
	"𝑄"	: "Q",	"𝑸"	: "Q",
	"𝑅"	: "R",	"𝑹"	: "R",
	"𝑆"	: "S",	"𝑺"	: "S",
	"𝑇"	: "T",	"𝑻"	: "T",
	"𝑈"	: "U",	"𝑼"	: "U",
	"𝑉"	: "V",	"𝑽"	: "V",
	"𝑊"	: "W",	"𝑾"	: "W",
	"𝑋"	: "X",	"𝑿"	: "X",
	"𝑌"	: "Y",	"𝒀"	: "Y",
	"𝑍"	: "Z",	"𝒁"	: "Z",

	# LATIN LOWERCASE

	"𝑎"	: "a",	"𝒂"	: "a",
	"𝑏"	: "b",	"𝒃"	: "b",
	"𝑐"	: "c",	"𝒄"	: "c",
	"𝑑"	: "d",	"𝒅"	: "d",
	"𝑒"	: "e",	"𝒆"	: "e",
	"𝑓"	: "f",	"𝒇"	: "f",
	"𝑔"	: "g",	"𝒈"	: "g",
	"ℎ"	: "h",	"𝒉"	: "h",
	"𝑖"	: "i",	"𝒊"	: "i",
	"𝑗"	: "j",	"𝒋"	: "j",
	"𝑘"	: "k",	"𝒌"	: "k",
	"𝑙"	: "l",	"𝒍"	: "l",
	"𝑚"	: "m",	"𝒎"	: "m",
	"𝑛"	: "n",	"𝒏"	: "n",
	"𝑜"	: "o",	"𝒐"	: "o",
	"𝑝"	: "p",	"𝒑"	: "p",
	"𝑞"	: "q",	"𝒒"	: "q",
	"𝑟"	: "r",	"𝒓"	: "r",
	"𝑠"	: "s",	"𝒔"	: "s",
	"𝑡"	: "t",	"𝒕"	: "t",
	"𝑢"	: "u",	"𝒖"	: "u",
	"𝑣"	: "v",	"𝒗"	: "v",
	"𝑤"	: "w",	"𝒘"	: "w",
	"𝑥"	: "x",	"𝒙"	: "x",
	"𝑦"	: "y",	"𝒚"	: "y",
	"𝑧"	: "z",	"𝒛"	: "z",

	# GREEK UPPERCASE

	"𝛢"	: "Α",	"𝜜"	: "Α",	# ALPHA
	"𝛣"	: "Β",	"𝜝"	: "Β",	# BETA
	"𝛤"	: "Γ",	"𝜞"	: "Γ",	# GAMMA
	"𝛥"	: "Δ",	"𝜟"	: "Δ",	# DELTA
	"𝛦"	: "Ε",	"𝜠"	: "Ε",	# EPSILON
	"𝛧"	: "Ζ",	"𝜡"	: "Ζ",	# ZETA
	"𝛨"	: "Η",	"𝜢"	: "Η",	# ETA
	"𝛩"	: "Θ",	"𝜣"	: "Θ",	# THETA
	"𝛪"	: "Ι",	"𝜤"	: "Ι",	# IOTA
	"𝛫"	: "Κ",	"𝜥"	: "Κ",	# KAPPA
	"𝛬"	: "Λ",	"𝜦"	: "Λ",	# LAMDA
	"𝛭"	: "Μ",	"𝜧"	: "Μ",	# MU
	"𝛮"	: "Ν",	"𝜨"	: "Ν",	# NU
	"𝛯"	: "Ξ",	"𝜩"	: "Ξ",	# XI
	"𝛰"	: "Ο",	"𝜪"	: "Ο",	# OMICRON
	"𝛱"	: "Π",	"𝜫"	: "Π",	# PI
	"𝛲"	: "Ρ",	"𝜬"	: "Ρ",	# RHO
	"𝛴"	: "Σ",	"𝜮"	: "Σ",	# SIGMA
	"𝛵"	: "Τ",	"𝜯"	: "Τ",	# TAU
	"𝛶"	: "Υ",	"𝜰"	: "Υ",	# UPSILON
	"𝛷"	: "Φ",	"𝜱"	: "Φ",	# PHI
	"𝛸"	: "Χ",	"𝜲"	: "Χ",	# CHI
	"𝛹"	: "Ψ",	"𝜳"	: "Ψ",	# PSI
	"𝛺"	: "Ω",	"𝜴"	: "Ω",	# OMEGA
	"𝛳"	: "ϴ",	"𝜭"	: "ϴ",	# THETA (ALT)
	"𝛻"	: "∇",	"𝜵"	: "∇",	# NABLA

	# GREEK LOWERCASE

	"𝛼"	: "α",	"𝜶"	: "α",	# ALPHA
	"𝛽"	: "β",	"𝜷"	: "β",	# BETA
	"𝛾"	: "γ",	"𝜸"	: "γ",	# GAMMA
	"𝛿"	: "δ",	"𝜹"	: "δ",	# DELTA
	"𝜀"	: "ε",	"𝜺"	: "ε",	# EPSILON
	"𝜁"	: "ζ",	"𝜻"	: "ζ",	# ZETA
	"𝜂"	: "η",	"𝜼"	: "η",	# ETA
	"𝜃"	: "θ",	"𝜽"	: "θ",	# THETA
	"𝜄"	: "ι",	"𝜾"	: "ι",	# IOTA
	"𝜅"	: "κ",	"𝜿"	: "κ",	# KAPPA
	"𝜆"	: "λ",	"𝝀"	: "λ",	# LAMDA
	"𝜇"	: "μ",	"𝝁"	: "μ",	# MU
	"𝜈"	: "ν",	"𝝂"	: "ν",	# NU
	"𝜉"	: "ξ",	"𝝃"	: "ξ",	# XI
	"𝜊"	: "ο",	"𝝄"	: "ο",	# OMICRON
	"𝜋"	: "π",	"𝝅"	: "π",	# PI
	"𝜌"	: "ρ",	"𝝆"	: "ρ",	# RHO
	"𝜎"	: "σ",	"𝝈"	: "σ",	# SIGMA
	"𝜏"	: "τ",	"𝝉"	: "τ",	# TAU
	"𝜐"	: "υ",	"𝝊"	: "υ",	# UPSILON
	"𝜑"	: "φ",	"𝝋"	: "φ",	# PHI
	"𝜒"	: "χ",	"𝝌"	: "χ",	# CHI
	"𝜓"	: "ψ",	"𝝍"	: "ψ",	# PSI
	"𝜔"	: "ω",	"𝝎"	: "ω",	# OMEGA
	"𝜍"	: "ς",	"𝝇"	: "ς",	# SIGMA (FINAL)
	"𝜕"	: "∂",	"𝝏"	: "∂",	# DELTA (ALT)
	"𝜖"	: "ϵ",	"𝝐"	: "ϵ",	# EPSILON (ALT)
	"𝜗"	: "ϑ",	"𝝑"	: "ϑ",	# THETA (ALT)
	"𝜘"	: "ϰ",	"𝝒"	: "ϰ",	# KAPPA (ALT)
	"𝜙"	: "ϕ",	"𝝓"	: "ϕ",	# PHI (ALT)
	"𝜚"	: "ϱ",	"𝝔"	: "ϱ",	# RHO (ALT)
	"𝜛"	: "ϖ",	"𝝕"	: "ϖ",	# PI (ALT)

}



@dataclass
class Structure:
	set_name:str
	operator:str

	def __str__(self) -> str:
		return f"{self.set_name}{{{self.operator}}}"

@dataclass
class Property:
	name:str
	formula:str

@dataclass
class DefineSet:
	imports:list[str]
	defines:list[str]

@dataclass
class DefineStructure:
	imports:list[str]
	defines:list[str]



definitions:dict[str,DefineSet] = {
	"∅": DefineSet(
		imports = [],
		defines = [],
	),
	"{∗}": DefineSet(
		imports = [],
		defines = [],
	),
	"𝔻": DefineSet(
		imports = ["Mathlib.Data.Set", "Mathlib.SetTheory"],
		defines = [f"alias 𝔻 := Set"],
	),
	"𝔹": DefineSet(
		imports = ["Mathlib.Data.Bool"],
		defines = [f"alias 𝔹 := Bool"],
	),
	"𝔽ₙ": DefineSet(
		imports = ["Mathlib.Data.Nat", "Mathlib.Data.ZMod", "Mathlib.Data.Finset", "Mathlib.Algebra.Field", "Mathlib.FieldTheory.Finite"],
		defines = [f"def 𝔽ₙ {{ n }} : Type := zmod n"],
	),
	"𝔽ₚ": DefineSet(
		imports = ["Mathlib.Data.Nat", "Mathlib.Data.ZMod", "Mathlib.Data.Finset", "Mathlib.Algebra.Field", "Mathlib.FieldTheory.Finite"],
		defines = [f"def 𝔽ₚ {{p n}} : Type := ℤ/((p+1)*n)%ℤ"],
	),
	"ℕ": DefineSet(
		imports = ["Mathlib.Data.Nat"],
		defines = [],
	),
	"ℤ": DefineSet(
		imports = ["Mathlib.Data.Int"],
		defines = [],
	),
	"ℚ": DefineSet(
		imports = ["Mathlib.Data.Rat"],
		defines = [],
	),
	"ℝ": DefineSet(
		imports = ["Mathlib.Data.Real"],
		defines = [],
	),
	"ℂ": DefineSet(
		imports = ["Mathlib.Data.Complex", "Mathlib.Analysis.Complex"],
		defines = [],
	),
	"ℍ": DefineSet(
		imports = ["Mathlib.Algebra.Quaternion", "Mathlib.Analysis.Quaternion", "Mathlib.GroupTheory.SpecificGroups.Quaternion"],
		defines = ["""
structure Quaternion where
  re : ℝ -- real part
  i  : ℝ -- imaginary part i
  j  : ℝ -- imaginary part j
  k  : ℝ -- imaginary part k
"""],
	),
	"𝕆": DefineSet(
		imports = [],
		defines = ["""
structure Octonion where
  e0 : ℝ -- real part
  e1 : ℝ -- imaginary part 1
  e2 : ℝ -- imaginary part 2
  e3 : ℝ -- imaginary part 3
  e4 : ℝ -- imaginary part 4
  e5 : ℝ -- imaginary part 5
  e6 : ℝ -- imaginary part 6
  e7 : ℝ -- imaginary part 7
"""],
	),
	"𝕊": DefineSet(
		imports = [],
		defines = ["""
structure Sedenion where
  e0  : ℝ -- real part
  e1  : ℝ -- imaginary part 1
  e2  : ℝ -- imaginary part 2
  e3  : ℝ -- imaginary part 3
  e4  : ℝ -- imaginary part 4
  e5  : ℝ -- imaginary part 5
  e6  : ℝ -- imaginary part 6
  e7  : ℝ -- imaginary part 7
  e8  : ℝ -- imaginary part 8
  e9  : ℝ -- imaginary part 9
  e10 : ℝ -- imaginary part 10
  e11 : ℝ -- imaginary part 11
  e12 : ℝ -- imaginary part 12
  e13 : ℝ -- imaginary part 13
  e14 : ℝ -- imaginary part 14
  e15 : ℝ -- imaginary part 15
"""],
	),
	"ℤₚ": DefineSet(
		imports = ["Mathlib.NumberTheory.Padics"],
		defines = [],
	),
	"ℚₚ": DefineSet(
		imports = ["Mathlib.NumberTheory.Padics"],
		defines = [],
	),
	"ℝ²": DefineSet(
		imports = [],
		defines = [],
	),
	"Oℝ²": DefineSet(
		imports = [],
		defines = [],
	),
	"Hℝ²": DefineSet(
		imports = [],
		defines = [],
	),
	"R": DefineSet(
		imports = [],
		defines = [],
	),
}



def get_lean_header(structure:Structure) -> str:
	result:str = ""
	# import statements
	for i in definitions[structure.set_name].imports:
		result += "import " + i + NEWLINE
	result += NEWLINE
	# initial definitions
	result += "-- Define the algebraic structure in question" + NEWLINE
	for i in definitions[structure.set_name].defines:
		result += i + NEWLINE
	result += NEWLINE
	# add in variables that are always supposed to be defined
	result += "-- Define the variables used to express the property" + NEWLINE
	result += f"variables (a b c d : {structure.set_name})"
	result += NEWLINE
	result += "-- Define the infix operator in question" + NEWLINE
	result += f"local notation `○` := ({structure.operator})"
	return result

def get_lean_content(structure:Structure, property:Property) -> str:
	regexp = re.compile(r"\b([a-z])\b")
	variables:list[str] = []
	for match in regexp.finditer(property.formula):
		if (match is not None) and (match.group(1) not in variables):
			variables.append(match.group(1))
	variables.sort()
	return f"""

-- Define the proposition
theorem {{{' '.join(variables)} : {structure.set_name}}} : {property.formula.replace('S', structure.set_name)} :=
begin
  -- TODO:proof
end
"""



def main(
	filepath_input:str,
	filter_structures:Pattern[str],
	filter_properties:Pattern[str],
):
	output_folder:str = filepath_input.replace("PropertyTable_", "proofs_").removesuffix(".tsv")
	set_names:list[str] = []
	structures:list[Structure] = []
	properties:list[Property] = []
	# parse input tsv file
	with open(filepath_input, "r") as file_input:
		lineno:int = 0
		temp:dict[int,Structure] = {}
		while True:
			line:str = file_input.readline()
			if (not line):	break # if line is empty, end of file is reached
			row:list[str] = line.removesuffix(NEWLINE).split(SEPARATOR)
			if (lineno == 0):
				temp = { i: Structure(set_name = "", operator = "") for i in range(len(row)) }
			for i in range(len(row)):
				if (lineno == 0) and (i >= 2) and (row[i] != ""):	temp[i].set_name = row[i]
				if (lineno == 1) and (i >= 2) and (row[i] != ""):	temp[i].operator = "".join([ (CONVERT_OPERATOR[c] if (c in CONVERT_OPERATOR) else c) for c in row[i] ])
				if (lineno >= 2):
					break
			if (lineno >= 2):
				property_name:str = row[0].split(" | ")[0]
				property_formula:str = row[1].replace('∈', ':').replace(',', '')
				if (property_name.startswith( "left-")):	property_name = property_name.replace( "left-", "") + "-L"
				if (property_name.startswith("right-")):	property_name = property_name.replace("right-", "") + "-R"
				properties.append(Property(property_name, property_formula))
			lineno += 1
		structures = [ structure for structure in temp.values() if (structure.set_name != "") ]
		for structure in structures:
			if (structure.set_name):
				set_names.append(structure.set_name)
	#print(f"structures={NEWLINE}{NEWLINE.join([ str(s) for s in structures ])}{NEWLINE}")
	#print(f"properties={NEWLINE}{NEWLINE.join([ str(p) for p in properties ])}{NEWLINE}")
	# create files according to filters
	for structure in structures:
		if (filter_structures.match(str(structure))):
			for property in properties:
				if (filter_properties.match(property.name)):
					#print(f"matched {structure} {property}")
					filepath_output:str = os.path.join(output_folder, structure.set_name, str(structure))
					os.makedirs(filepath_output, exist_ok=True)
					filepath_output = os.path.join(filepath_output, f"{property.name}.lean")
					if (os.path.isfile(filepath_output)):
						print(f"skipping file because it already exists: {filepath_output}")
					else:
						content:str = get_lean_header(structure) + get_lean_content(structure, property)
						with open(filepath_output, "w") as file_output:
							file_output.write(content)
							print(f"successfully generated file: {filepath_output}")



if (__name__ == "__main__"):
	if (len(sys.argv) < 2):
		raise Exception("This script is used to generate lean code skeleton files for proofs. It expects several input arguments:"
			"\n- an input tab-separated data file (.tsv) containing algebraic structures as column headers, and algebraic properties as row headers"
			"\n- [optional] a regexp filter to only generate code for certain structures"
			"\n- [optional] a regexp filter to only generate code for certain properties")
	filepath_input:str = sys.argv[1]
	filter_structures:Optional[Pattern[str]] = None
	filter_properties:Optional[Pattern[str]] = None
	if (len(sys.argv) >= 3):	filter_structures = re.compile(sys.argv[2])
	if (len(sys.argv) >= 4):	filter_properties = re.compile(sys.argv[3])
	main(filepath_input,
		filter_structures or re.compile(r".+"),
		filter_properties or re.compile(r".+"))
