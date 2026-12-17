import Proofs.lattice_theta_classification

namespace matrix_quadratic_forms_2

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def integer_centralizer_subring (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure valid_polarization_structure (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  det_is_unit_5 : IsUnit E.det

noncomputable def twisted_trace_form (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def equivalence_under_conjugation_matrix_quadratic_forms (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, valid_polarization_structure j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ integer_centralizer_subring j, Uᵀ * F a * U = F b

def bounded_integral_multiples (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ integer_centralizer_subring j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ integer_centralizer_subring j ∧ twisted_trace_form E S ≤ t}

def divisibility_condition_matrix_quadratic_forms (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def auxiliary_structure_algebraic_number_theory_minkowski : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → valid_polarization_structure j E → equivalence_under_conjugation_matrix_quadratic_forms (blockDiagonal fun _ : Fin 4 => j) N → bounded_integral_multiples j E (H N)

def bounded_lu_decomposition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → valid_polarization_structure j E → bounded_integral_multiples j E t → ∀ e ∈ integer_centralizer_subring j, e * e = e →
    divisibility_condition_matrix_quadratic_forms j e (H t).factorial

abbrev extend_omega (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def star_analytic_gauge_data (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def lattice_approximation_property_matrix_quadratic_forms (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) ∧ ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, k • N *ᵥ z ∈ Λ

open galois_stabilizer_spec NumberField in
def bounded_dim_predicate (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ valuation_ring_structure A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : rule_entry K) (E : padic_data w), n < E.p → ramification_condition_ramification_uniformization A w) →
    schematization_data (U := U) t u → P u.ker

def is_polarizable_by {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω

def computable_lattice_reduction : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_dim_predicate n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, is_polarizable_by Λ Ω ∧
    ∀ j, star_analytic_gauge_data (extend_omega Ω) j → equivalence_under_conjugation_matrix_quadratic_forms (blockDiagonal fun _ : Fin 4 => j) (H n)

def computable_factorial_bound_matrix_quadratic_forms_2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_dim_predicate n (lattice_approximation_property_matrix_quadratic_forms · (H n).factorial)

def computable_finite_classification : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ bounded_dim_predicate n fun {g} Λ => ∃ Λ' ∈ S g, isomorphic_lattices Λ Λ'

end matrix_quadratic_forms_2
