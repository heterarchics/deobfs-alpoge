import Mathlib

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open MvPolynomial

def T_structure {σ : Type} (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t f‖ ≤ B * ρ ^ D
def Indep {σ F : Type} [Field F] (t : σ → F) (Z : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℤ, T_structure f Z (2 ^ Z) → aeval t f = 0 → f = 0

variable {σ L : Type} [Field L]

def IC (s : Set L) : Subring L := (integralClosure (Subring.closure s) L).toSubring
def over_element_in_subring (T : σ → L) : Subring L := IC (Set.range T)
def integral_closure_with_rationals (T : σ → L) : Subring L := IC (Set.range T ∪ Set.range (Rat.cast : ℚ → L))
def eval_ring_hom_transcendence_valuation_bounds_3 (T : σ → L) : MvPolynomial σ ℤ →+* L := (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] L).toRingHom
open Classical in
def val {F : Type} [Field F] {A : Subring L} (φ : A →+* F) (a : L) : F := if h : a ∈ A then φ ⟨a, h⟩ else 0
def graded_submodule_family (A : Subring L) (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : A →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖val φ (T i)‖ ≤ ρ) → ‖val φ a‖ ≤ B * ρ ^ D
def lattice_reindexing_linear_maps (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop := a ∈ over_element_in_subring T ∧ graded_submodule_family (integral_closure_with_rationals T) T a D B
def Over {R : Type} [CommRing R] (j : R →+* L) (π : R) (O : ValuationSubring L) : Prop :=
  ∀ x : R, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ π ∣ x)
def prod_linear_derivation_polynomial (δ : Derivation ℤ L L) (Λ : Finset (ℕ × ℕ)) : Module.End ℤ L :=
  Polynomial.aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (∏ p ∈ Λ, (Polynomial.C (p.1 : ℤ) * Polynomial.X - Polynomial.C (p.2 : ℤ)))

variable [CharZero L]

abbrev kernel_sub (T : σ → L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range T)
def degree_2 (T : σ → L) (a : L) : ℕ := (minpoly (kernel_sub T) a).natDegree
def triple_span_set (T : σ → L) (a : L) : L := Polynomial.aeval a (Polynomial.derivative (minpoly (kernel_sub T) a))
structure cone_data_transcendence_cone_existence {F : Type} [Field F] {m : ℕ} (S : Fin m → F) (X Z : ℕ) (T : σ → L) (ξ : Fin m → L)
    (ev : integral_closure_with_rationals T →+* F) (N : ℕ) : Prop where
  basis : IsTranscendenceBasis ℚ T
  pos : 0 < N
  le : N ≤ 2 ^ X
  hs : ∀ i, lattice_reindexing_linear_maps T (N * ξ i) X (2 ^ X)
  ev_eq_z : ∀ i, val ev (ξ i) = S i
  poly : ∀ j, ∃ G : MvPolynomial (Fin m) ℤ, T_structure G X (2 ^ X) ∧ aeval ξ G = T j
  rank : Module.finrank (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range ξ)) ≤ X
  indep : Indep (fun j => val ev (T j)) Z
def separates_points_by_algebra_maps (T : σ → L) (sup_intermediate_field : IntermediateField (kernel_sub T) L) (w : L) : Prop :=
  ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → O.valuation w = 1 →
    ∀ ι ι' : sup_intermediate_field →ₐ[kernel_sub T] L, ι ≠ ι' → ∃ b : sup_intermediate_field, (b : L) ∈ integral_closure_with_rationals T ∧ O.valuation (ι b - ι' b) = 1
def truncation_cone_approximation {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] (O : ValuationSubring L)
    (B : Finset (E →ₐ[K] L)) : Prop :=
  ∀ ι ∈ B, ∀ ι' : E →ₐ[K] L, (∀ a : E, ι a ∈ O ↔ ι' a ∈ O) → ι' ∈ B

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
