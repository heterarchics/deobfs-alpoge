import Mathlib

namespace ring_automorphism_lifting.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def pure_shimura_bounds_composite_structure (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def cast_to_complex (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def affine_transform (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ cast_to_complex a.1 + cast_to_complex a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def energy_vector (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = energy_vector l

def smooth_decay_condition (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)) * f (affine_transform Ω a)

noncomputable def transpose_2 (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def scaled_length (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def section_retraction_structure (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a) * scaled_length Ω (affine_transform Ω a)

abbrev separating_model_data (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def scaled_y0 {m : ℕ} (b : separating_model_data n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def fin_enum_to_poly_ring (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : separating_model_data n m) : ℂ :=
  transpose_2 1 (scaled_y0 b) (section_retraction_structure Ω) ((m : ℝ) • a)

noncomputable def discrete_gaussian_lattice (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : separating_model_data n m) : ℂ :=
  ex (cast_to_complex (scaled_y0 b).1 ⬝ᵥ (affine_transform Ω (scaled_y0 b) + (2 * m : ℂ) • z)) * scaled_length Ω ((m : ℂ) • z + affine_transform Ω (scaled_y0 b))

def algebraic_valued_on_rationals (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end ring_automorphism_lifting.K
