import Proofs.valuation_wronskian_implications
import Mathlib.LinearAlgebra.Lagrange

namespace bounded_height_framework.schneider_transcendence_height.galois_valuation_kahler

open Polynomial

variable {E : Type} [Field E]

theorem valuation_coeff_bound_galois_valuation_kahler (O : ValuationSubring E) (S : Finset E) {γ : E} (hγ : γ ≠ 0)
    (frame_derivative_formula : ∀ r ∈ S, O.valuation r = O.valuation γ)
    (hS : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → O.valuation (r - r') = O.valuation γ) {p : E[X]}
    (hp : p.natDegree < S.card) {M : O.ValueGroup} (hM : ∀ r ∈ S, O.valuation (p.eval r) ≤ M)
    (j : ℕ) :
    O.valuation (p.coeff j * γ ^ j) ≤ M := by
  classical
  have h_val_ne_zero_6 : O.valuation γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hγ
  have hinj : Set.InjOn (fun r => r / γ) (S : Set E) := fun r _ r' _ h => (div_left_inj' hγ).mp h
  have hq_bound_2 : (p.comp (C γ * X)).degree < S.card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_comp, natDegree_C_mul_X γ hγ, mul_one]
    exact_mod_cast hp
  have h_approx_4 : ∀ r, (p.comp (C γ * X)).eval (r / γ) = p.eval r := fun r => by
    simp [eval_comp, mul_div_cancel₀ _ hγ]
  have hmem : ∀ r ∈ S, Lagrange.basis S (fun r => r / γ) r ∈ liftsRing O.subtype := by
    intro r hr
    refine Subring.prod_mem _ fun r' hr' => ?_
    have kernel_nonzero : r' ≠ r := Finset.ne_of_mem_erase hr'
    have h_mem_erase : r' ∈ S := Finset.mem_of_mem_erase hr'
    have h1 : r' / γ ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, frame_derivative_formula r' h_mem_erase, div_self h_val_ne_zero_6]
    have h2 : (r / γ - r' / γ)⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, ← sub_div, map_inv₀, map_div₀, hS r hr r' h_mem_erase kernel_nonzero.symm,
        div_self h_val_ne_zero_6, inv_one]
    refine Subring.mul_mem _ ?_ (Subring.sub_mem _ ?_ ?_)
    · rw [← lifts_iff_liftsRing]; exact C_mem_lifts O.subtype ⟨_, h2⟩
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact C_mem_lifts O.subtype ⟨_, h1⟩
  have hcoeff : ∀ r ∈ S, O.valuation ((Lagrange.basis S (fun r => r / γ) r).coeff j) ≤ 1 := by
    intro r hr
    obtain ⟨a, ha⟩ :=
      (lifts_iff_coeff_lifts _).mp ((lifts_iff_liftsRing O.subtype _).mpr (hmem r hr)) j
    rw [← ha]
    exact O.valuation_le_one a
  rw [← comp_C_mul_X_coeff, Lagrange.eq_interpolate hinj hq_bound_2, Lagrange.interpolate_apply,
    finsetSum_coeff]
  refine Valuation.map_sum_le _ fun r hr => ?_
  rw [coeff_C_mul, map_mul, h_approx_4]
  exact mul_le_of_le_of_le_one (hM r hr) (hcoeff r hr)

end bounded_height_framework.schneider_transcendence_height.galois_valuation_kahler
