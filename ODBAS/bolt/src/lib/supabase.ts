import { createClient } from '@supabase/supabase-js';

const supabaseUrl = import.meta.env.VITE_SUPABASE_URL;
const supabaseAnonKey = import.meta.env.VITE_SUPABASE_ANON_KEY;

if (!supabaseUrl || !supabaseAnonKey) {
  throw new Error('Missing Supabase environment variables');
}

export const supabase = createClient(supabaseUrl, supabaseAnonKey);



export type Structure = {
  id: string;
  created: timestamp;
  updated: timestamp;
  lean: string;
  name: string;
  names: list[string];
  notation: list[string];
  description: string;
  cardinality: number | null;
  link_wikipedia: string;
  link_mathworld: string;
};

export type Operation = {
  id: string;
  created: timestamp;
  updated: timestamp;
  lean: string;
  name: string;
  names: list[string];
  notation: list[string];
  description: string;
  category: "unary"|"binary"|"relation";
  link_wikipedia: string;
  link_mathworld: string;
};

export type Property = {
  id: string;
  created: timestamp;
  updated: timestamp;
  notation: string;
  lean: string;
  name: string;
  names: list[string];
  notation: list[string];
  description: string;
  category: "unary"|"binary"|"relation";
  link_wikipedia: string;
  link_mathworld: string;
};

export type StructureProperty = {
  id: string;
  created: timestamp;
  updated: timestamp;
  structure_id: string;
  operation_id: string;
  property_id: string;
  value: boolean;
  notes: string;
  proof_math: string;
  proof_lean: string;
  proof_agda: string;
};



export type Example = {
  id: string;
  structure_id: string;
  name: string;
  description: string;
  notation: string;
  created_at: string;
};
