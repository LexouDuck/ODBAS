



// represents an algebraic structure, such as a certain set or proper class
type Structure = {
// generic database fields
	id: id; // unique database identifier
	created: timestamp; // date of creation
	updated: timestamp; // date of creation
// basic math fields
	name: string; // main display name of this structure
	names: list[string]; // list of names this structure has in math
	notations: list[string]; // list of common math notation symbols for this structure
	description: string; // brief description/explanation of this structure
	link_wikipedia: string; // wikipedia (english) url
	link_mathworld: string; // wolfram mathworld url
	definition: list[Definition]; // list of definitions for this structure
// specific math fields
	kind: "set"|"class"; // most structures are sets, but some are proper classes
	cardinality: null|integer|"countably inf"|"uncountably inf"|"ordinal inf"|"projective inf"; // the cardinality of the structure (unsure how to best encode the various types of infinity)
};

// represents an algebraic operation, which is usually applied to a certain structure's elements
type Operation = {
// generic database fields
	id: id; // unique database identifier
	created: timestamp; // date of creation
	updated: timestamp; // date of creation
// basic math fields
	name: string; // main display name of this operation
	names: list[string]; // list of names this operation has in math
	notations: list[string]; // list of common math notation symbols for this operation
	description: string; // brief description/explanation of this operation
	see_also: list[string];
	link_wikipedia: string; // wikipedia (english) url
	link_mathworld: string; // wolfram mathworld url
	definition: list[Definition]; // list of definitions for this operation
// specific math fields
	operation_kind: "endorelation"|"relation"|"unary"|"binary"|"n-ary"; // type of structure operation
};

// represents an algebraic property, which can either apply or not apply to a certain structure+operation pair
type Property = {
// generic database fields
	id: id; // unique database identifier
	created: timestamp; // date of creation
	updated: timestamp; // date of creation
// basic math fields
	name: string; // main display name of this structure
	names: list[string]; // list of names this structure has in math
	notations: list[string]; // list of common math notation expressions for this property
	description: string; // brief description/explanation of this property
	link_wikipedia: string; // wikipedia (english) url
	link_mathworld: string; // wolfram mathworld url
	definition: list[Definition]; // list of definitions for this property
// specific math fields
	operation_kind: "endorelation"|"relation"|"unary"|"binary"|"n-ary"; // type of structure operation that this property applies to
};



type Definition = {
// generic database fields
	id: id; // unique database identifier
	created: timestamp; // date of creation
	updated: timestamp; // date of creation
// basic math fields
	name: string; // main display name of this definition
	names: list[string]; // list of names this definition has in math
	description: string; // brief description/explanation of this definition
// specific math fields
	language: "math"|"lean"|"rocq"|"agda"; // the language that this definition is written in
	definition: string; // the actual text of the definition
}

type Proof = {
// generic database fields
	id: id; // unique database identifier
	created: timestamp; // date of creation
	updated: timestamp; // date of creation
// basic math fields
	name: string; // main display name of this proof
	names: list[string]; // list of names this proof has in math
	description: string; // brief description/explanation of this proof
	link_wikipedia: string; // wikipedia (english) url
	link_mathworld: string; // wolfram mathworld url
// specific math fields
	language: "math"|"lean"|"rocq"|"agda"; // the language that this proof is written in
	proof: string; // the actual text of the proof
	depends: list[Proof]; // the other proofs that this proof relies on
}



// represents the crossing of a structure+operation pair with a property, and stores the proofs and results
type StructureProperty = {
// generic database fields
	id: id; // unique database identifier
	created: timestamp; // date of creation
	updated: timestamp; // date of creation
// basic math fields
	structure: Structure; // algebraic structure (perhaps should be id instead?)
	operation: Operation; // algebraic operation (perhaps should be id instead?)
	property: Property; // algebraic property in question (perhaps should be id instead?)
	proofs: list[Proof]; // list of proofs for this property
	value: boolean; // the result of this property (does it apply or not to this structure+operation pair)
	notes: string; // hand-written notes concerning this property, proofs, whatnot
};
