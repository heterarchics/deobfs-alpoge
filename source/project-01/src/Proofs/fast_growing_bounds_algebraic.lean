import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open MvPolynomial

def growth_param_conditions (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure graded_submodule_family (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def iterate_99 (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def iterate_F_R (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def vanishing_ideal_cone_geometry {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def monomial_product_eval_multilinear_expansion_and_weighted_bounds {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, vanishing_ideal_cone_geometry R (P.coeff m)

class FiniteDimAlgebraicClosure (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] FiniteDimAlgebraicClosure.fin
instance (K : Type) : FiniteDimAlgebraicClosure K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : FiniteDimAlgebraicClosure ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : FiniteDimAlgebraicClosure K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : FiniteDimAlgebraicClosure K α] [b : FiniteDimAlgebraicClosure K β] : FiniteDimAlgebraicClosure K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : FiniteDimAlgebraicClosure K α] : FiniteDimAlgebraicClosure K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [FiniteDimAlgebraicClosure K α] : FiniteDimAlgebraicClosure K (Matrix σ τ α) := inferInstanceAs (FiniteDimAlgebraicClosure K (σ → τ → α))
def card_ge_three_bound (K α : Type) [FiniteDimAlgebraicClosure K α] : ℕ := Fintype.card (FiniteDimAlgebraicClosure.ι K α)

structure relation_data_fast_growing_bounds_algebraic (K : Type) where
  W : Type
  r : W → K → K → Prop
def base_scale_factor : relation_data_fast_growing_bounds_algebraic ℂ := ⟨Unit, fun _ x y => x = y⟩
def theta_series_sum_theta_series_lie_algebra : relation_data_fast_growing_bounds_algebraic ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def valuation_subring_relation : relation_data_fast_growing_bounds_algebraic ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : relation_data_fast_growing_bounds_algebraic K) {α β : Type} [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (FiniteDimAlgebraicClosure.ι K α) K) : K := eval (FiniteDimAlgebraicClosure.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P → monomial_product_eval_multilinear_expansion_and_weighted_bounds R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def invariant_under_equivalence (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def hermitian_complex_structure (f : α → β) : Prop := ∀ j, ∃ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P ∧ ∀ a, FiniteDimAlgebraicClosure.e (K := K) (f a) j = ev a P
def coordinate_integrality (b : β) : Prop := ∀ j, vanishing_ideal_cone_geometry R (FiniteDimAlgebraicClosure.e (K := K) b j)
def poly_roots_set (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (FiniteDimAlgebraicClosure.ι K (α × K)) K, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P ∧
  ev (a, FiniteDimAlgebraicClosure.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev complex_invariance {α : Type} [FiniteDimAlgebraicClosure ℂ α] (R : ℕ) (S : α → Prop) : Prop := invariant_under_equivalence base_scale_factor R fun _ => S
abbrev structure_compatibility_and_submodule_decomposition {α : Type} [FiniteDimAlgebraicClosure ℝ α] (R : ℕ) (S : α → Prop) : Prop := invariant_under_equivalence theta_series_sum_theta_series_lie_algebra R fun _ => S
abbrev valuation_invariance {α : Type} [FiniteDimAlgebraicClosure ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := invariant_under_equivalence valuation_subring_relation R fun O => S O.1
def Ab (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def lattice_reindexing_linear_maps {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end fast_growing_bounds_algebraic
