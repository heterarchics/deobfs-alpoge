import Mathlib

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

structure step_function_structure_matrix_step_filtration_foundations (R : Type) [CommRing R] (g : ℕ) where
  cardinality_delta_norm_bounds : Finset ℕ
  f : ℕ → R⸨X⸩

namespace step_function_structure_matrix_step_filtration_foundations
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g)

def c (j : ℕ) (w : ℤ) : R := (C.f j).coeff (w - j)

def ring : Subalgebra R R⸨X⸩ := Algebra.adjoin R (Set.range C.f)

structure valid_basis_conditions : Prop where
  card : C.cardinality_delta_norm_bounds.card = g
  range : ∀ i ∈ C.cardinality_delta_norm_bounds, 1 ≤ i ∧ i < 2 * g
  one : C.f 0 = 1
  zero : ∀ j ∈ C.cardinality_delta_norm_bounds, C.f j = 0
  valuation_subring_span_decomposition_2 : ∀ j ∉ C.cardinality_delta_norm_bounds, ∀ i ∉ C.cardinality_delta_norm_bounds, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0
  mul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)

def map (ρ : R →+* R') : step_function_structure_matrix_step_filtration_foundations R' g := ⟨C.cardinality_delta_norm_bounds, fun j => (C.f j).map ρ⟩

def scale_constraints (μ : Rˣ) (C' : step_function_structure_matrix_step_filtration_foundations R g) : Prop := C'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds ∧ ∀ j w, C'.c j w = (μ ^ w : Rˣ) * C.c j w

def global_zeta_properties : Prop := ∀ j, ∀ w < 0, C.c j w = 0

def top : ℕ := C.cardinality_delta_norm_bounds.sup id

def sub_equiv_mapped_inductive : Prop := C.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ h < 2 * g, h ∉ C.cardinality_delta_norm_bounds → (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ)) = 0

def swap_properties (i : ℕ) (y : R⸨X⸩) : R := y.coeff (-(i : ℤ)) - ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))

def wronskian_bracket : R := (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardinality_delta_norm_bounds} => C.swap_properties C.top (HahnSeries.single
  (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1)))).det

end step_function_structure_matrix_step_filtration_foundations

variable {R : Type} [CommRing R] {g : ℕ}

def leading_term_at_k (k : ℕ) (y : R⸨X⸩) : Prop := y.coeff (-(k : ℤ)) = 1 ∧ ∀ n < -(k : ℤ), y.coeff n = 0

def graded_automorphism (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop := ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
  (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n

def step_function_structure_matrix_step_filtration_foundations.structure_sigma_decomposition_and_lattice (C C' : step_function_structure_matrix_step_filtration_foundations R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  graded_automorphism μ Φ ∧ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring

def step_function_structure_matrix_step_filtration_foundations.submodule_bound_def (C : step_function_structure_matrix_step_filtration_foundations R g) : Prop := ∃ T : R⸨X⸩, leading_term_at_k 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ C.ring

def full_index_range (g : ℕ) : Finset (ℕ × ℤ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(2 * g : ℤ)) ((4 * g + 2) ^ 2)

def tail_index_range (g : ℕ) : Finset (ℕ × ℤ) := Finset.Icc (2 * g) (4 * g + 1) ×ˢ Finset.Icc (1 : ℤ) ((4 * g + 2) ^ 2)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
