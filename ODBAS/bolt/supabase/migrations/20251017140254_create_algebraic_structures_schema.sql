/*
  # Create Algebraic Structures Database Schema

  ## Overview
  This migration creates a comprehensive database schema for storing and querying
  mathematical algebraic structures and their properties.

  ## New Tables

  ### 1. `structures`
  Main table storing algebraic structures (groups, rings, fields, etc.)
  - `id` (uuid, primary key) - Unique identifier
  - `name` (text) - Name of the structure
  - `type` (text) - Type: group, ring, field, module, algebra, etc.
  - `structure_order` (integer) - Order/cardinality of the structure (null for infinite)
  - `description` (text) - Detailed description
  - `notation` (text) - Mathematical notation
  - `created_at` (timestamptz) - Creation timestamp

  ### 2. `properties`
  Table storing property definitions
  - `id` (uuid, primary key) - Unique identifier
  - `name` (text) - Property name (e.g., "abelian", "commutative")
  - `category` (text) - Property category (e.g., "commutativity", "finiteness")
  - `description` (text) - Description of the property
  - `created_at` (timestamptz) - Creation timestamp

  ### 3. `structure_properties`
  Junction table linking structures to their properties
  - `id` (uuid, primary key) - Unique identifier
  - `structure_id` (uuid, foreign key) - Reference to structure
  - `property_id` (uuid, foreign key) - Reference to property
  - `value` (boolean) - Whether structure has this property
  - `notes` (text) - Additional notes or proof references
  - `created_at` (timestamptz) - Creation timestamp

  ### 4. `examples`
  Table storing concrete examples of structures
  - `id` (uuid, primary key) - Unique identifier
  - `structure_id` (uuid, foreign key) - Reference to structure
  - `name` (text) - Example name
  - `description` (text) - Detailed description
  - `notation` (text) - Mathematical notation for the example
  - `created_at` (timestamptz) - Creation timestamp

  ## Security
  - Enable RLS on all tables
  - Public read access for authenticated and anonymous users (this is a public database)
  - No write access through policies (data managed separately)

  ## Indexes
  - Index on structure type and order for efficient filtering
  - Index on property name and category
  - Composite index on structure_properties for fast lookups
*/

-- Create structures table
CREATE TABLE IF NOT EXISTS structures (
  id uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  name text NOT NULL,
  type text NOT NULL,
  structure_order integer,
  description text DEFAULT '',
  notation text DEFAULT '',
  created_at timestamptz DEFAULT now()
);

-- Create properties table
CREATE TABLE IF NOT EXISTS properties (
  id uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  name text NOT NULL UNIQUE,
  category text NOT NULL,
  description text DEFAULT '',
  created_at timestamptz DEFAULT now()
);

-- Create structure_properties junction table
CREATE TABLE IF NOT EXISTS structure_properties (
  id uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  structure_id uuid NOT NULL REFERENCES structures(id) ON DELETE CASCADE,
  property_id uuid NOT NULL REFERENCES properties(id) ON DELETE CASCADE,
  value boolean NOT NULL DEFAULT true,
  notes text DEFAULT '',
  created_at timestamptz DEFAULT now(),
  UNIQUE(structure_id, property_id)
);

-- Create examples table
CREATE TABLE IF NOT EXISTS examples (
  id uuid PRIMARY KEY DEFAULT gen_random_uuid(),
  structure_id uuid NOT NULL REFERENCES structures(id) ON DELETE CASCADE,
  name text NOT NULL,
  description text DEFAULT '',
  notation text DEFAULT '',
  created_at timestamptz DEFAULT now()
);

-- Create indexes for performance
CREATE INDEX IF NOT EXISTS idx_structures_type ON structures(type);
CREATE INDEX IF NOT EXISTS idx_structures_order ON structures(structure_order);
CREATE INDEX IF NOT EXISTS idx_properties_name ON properties(name);
CREATE INDEX IF NOT EXISTS idx_properties_category ON properties(category);
CREATE INDEX IF NOT EXISTS idx_structure_properties_structure ON structure_properties(structure_id);
CREATE INDEX IF NOT EXISTS idx_structure_properties_property ON structure_properties(property_id);
CREATE INDEX IF NOT EXISTS idx_examples_structure ON examples(structure_id);

-- Enable Row Level Security
ALTER TABLE structures ENABLE ROW LEVEL SECURITY;
ALTER TABLE properties ENABLE ROW LEVEL SECURITY;
ALTER TABLE structure_properties ENABLE ROW LEVEL SECURITY;
ALTER TABLE examples ENABLE ROW LEVEL SECURITY;

-- Create policies for public read access
CREATE POLICY "Public read access for structures"
  ON structures FOR SELECT
  TO public
  USING (true);

CREATE POLICY "Public read access for properties"
  ON properties FOR SELECT
  TO public
  USING (true);

CREATE POLICY "Public read access for structure_properties"
  ON structure_properties FOR SELECT
  TO public
  USING (true);

CREATE POLICY "Public read access for examples"
  ON examples FOR SELECT
  TO public
  USING (true);