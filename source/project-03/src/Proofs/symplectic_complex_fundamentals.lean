import Mathlib

namespace ring_automorphism_lifting.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def symmetric_positive_definite_imaginary (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def embed_real_to_complex_complex_exponential_fundamentals (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def affine_transform (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a.1 + embed_real_to_complex_complex_exponential_fundamentals a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def energy_vector (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = energy_vector l

def structure_differentiable_at_zero (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) * f (affine_transform Ω a)

noncomputable def alg_ev_map (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def scaled_width_nnreal (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def gaussian_lattice_product (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a) * scaled_width_nnreal Ω (affine_transform Ω a)

abbrev connected_decomposition_group_action (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def scaled_base_point {m : ℕ} (b : connected_decomposition_group_action n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def one_point_coords (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : connected_decomposition_group_action n m) : ℂ :=
  alg_ev_map 1 (scaled_base_point b) (gaussian_lattice_product Ω) ((m : ℝ) • a)

noncomputable def discrete_gaussian_lattice (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : connected_decomposition_group_action n m) : ℂ :=
  ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).1 ⬝ᵥ (affine_transform Ω (scaled_base_point b) + (2 * m : ℂ) • z)) * scaled_width_nnreal Ω ((m : ℂ) • z + affine_transform Ω (scaled_base_point b))

def algebraic_valued_on_rationals (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end ring_automorphism_lifting.K
