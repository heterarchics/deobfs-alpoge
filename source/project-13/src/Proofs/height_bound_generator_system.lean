import Proofs.diophantine_approximation_data
import Mathlib

section

noncomputable section
namespace bounded_height_framework.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

structure pair_nonvanishing_indexed_family (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  nonzero_charzero : ∀ β, P.pair_matrix_determinant (u β) ≠ 0

attribute [instance] pair_nonvanishing_indexed_family.fintype

def loc_scale (P : Pair) {F : Type} [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def satisfies_ideal_with_nonvanishing {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ))
    (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def no_algebraic_independence_from_ideal {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), satisfies_ideal_with_nonvanishing I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def ideal_ker_condition {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace pair_nonvanishing_indexed_family
variable {P : Pair} (𝒰 : pair_nonvanishing_indexed_family P)

abbrev witt_eval2_map_commute : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.witt_eval2_map_commute → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β =>
    P.pair_matrix_determinant (𝒰.u β))

end pair_nonvanishing_indexed_family

end bounded_height_framework.V.height_bound_algebraic_independence

end

end

section

noncomputable section
namespace bounded_height_framework.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem product_formula_log_matrix_determinant_and_linear_system (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have boolean_component_weight : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have H_product_rule := NumberField.prod_abs_eq_one hψ
  rw [hfin] at H_product_rule
  have h := congrArg Real.log H_product_rule
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (boolean_component_weight v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (boolean_component_weight v) _).ne'

end bounded_height_framework.V.height_bound_algebraic_independence

end

end
