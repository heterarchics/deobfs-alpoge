import Mathlib

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open MvPolynomial

def integer_matrix_properties {σ : Type} (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t f‖ ≤ B * ρ ^ D
def Indep {σ F : Type} [Field F] (t : σ → F) (Z : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℤ, integer_matrix_properties f Z (2 ^ Z) → aeval t f = 0 → f = 0

variable {σ L : Type} [Field L]

def IC (s : Set L) : Subring L := (integralClosure (Subring.closure s) L).toSubring
def over_element_in_subring (T : σ → L) : Subring L := IC (Set.range T)
def integral_closure_with_rationals (T : σ → L) : Subring L := IC (Set.range T ∪ Set.range (Rat.cast : ℚ → L))
def eval_ring_hom_transcendence_valuation_bounds_3 (T : σ → L) : MvPolynomial σ ℤ →+* L := (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] L).toRingHom
open Classical in
def val {F : Type} [Field F] {A : Subring L} (φ : A →+* F) (a : L) : F := if h : a ∈ A then φ ⟨a, h⟩ else 0
def fast_growing_structure (A : Subring L) (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : A →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖val φ (T i)‖ ≤ ρ) → ‖val φ a‖ ≤ B * ρ ^ D
def lattice_reindexing_linear_maps (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop := a ∈ over_element_in_subring T ∧ fast_growing_structure (integral_closure_with_rationals T) T a D B
def Over {R : Type} [CommRing R] (j : R →+* L) (π : R) (O : ValuationSubring L) : Prop :=
  ∀ x : R, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ π ∣ x)
def avg_det (δ : Derivation ℤ L L) (Λ : Finset (ℕ × ℕ)) : Module.End ℤ L :=
  Polynomial.aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (∏ p ∈ Λ, (Polynomial.C (p.1 : ℤ) * Polynomial.X - Polynomial.C (p.2 : ℤ)))

variable [CharZero L]

abbrev kernel_sub (T : σ → L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range T)
def degree_2 (T : σ → L) (a : L) : ℕ := (minpoly (kernel_sub T) a).natDegree
def tau_difference_formula (T : σ → L) (a : L) : L := Polynomial.aeval a (Polynomial.derivative (minpoly (kernel_sub T) a))
structure presentation_data_descent_data_frobenius_lifting {F : Type} [Field F] {m : ℕ} (S : Fin m → F) (X Z : ℕ) (T : σ → L) (ξ : Fin m → L)
    (ev : integral_closure_with_rationals T →+* F) (N : ℕ) : Prop where
  basis : IsTranscendenceBasis ℚ T
  pos : 0 < N
  le : N ≤ 2 ^ X
  hs : ∀ i, lattice_reindexing_linear_maps T (N * ξ i) X (2 ^ X)
  eval_linear_map_equals_eval : ∀ i, val ev (ξ i) = S i
  poly : ∀ j, ∃ G : MvPolynomial (Fin m) ℤ, integer_matrix_properties G X (2 ^ X) ∧ aeval ξ G = T j
  rank : Module.finrank (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range ξ)) ≤ X
  indep : Indep (fun j => val ev (T j)) Z
def good_element_structure_valuation_integral_closure_convergence (T : σ → L) (units_subgroup : IntermediateField (kernel_sub T) L) (w : L) : Prop :=
  ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → O.valuation w = 1 →
    ∀ ι ι' : units_subgroup →ₐ[kernel_sub T] L, ι ≠ ι' → ∃ b : units_subgroup, (b : L) ∈ integral_closure_with_rationals T ∧ O.valuation (ι b - ι' b) = 1
def truncation_cone_approximation {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] (O : ValuationSubring L)
    (B : Finset (E →ₐ[K] L)) : Prop :=
  ∀ ι ∈ B, ∀ ι' : E →ₐ[K] L, (∀ a : E, ι a ∈ O ↔ ι' a ∈ O) → ι' ∈ B

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
