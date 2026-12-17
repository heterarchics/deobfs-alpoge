import Proofs.integral_via_valuation_subrings
import Proofs.valuation_adjoin_membership
import Proofs.algebraic_independence_factorization

namespace bounded_height_framework.schneider_transcendence_height

open bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties integral_element_derivations

theorem evaluation_implication_holds : flat_prop_bounded_approx_implies_main_existence := by
  intro h_val_bound_23 h_eval_eq_15 k K _ _ _ _ Y Δ p m τ f hF
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : omega_tprod k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, omega_tprod k m τ (f i.succ) = g i • omega_tprod k m τ (f 0) := hgf
  set W : tensor_exterior_power k K p m := PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k p τ with hW
  have house_pow_le_pow_house : ∀ y, omega_tprod k m τ y = y • W := fun _ => rfl
  have h_w_nonneg : W ≠ 0 := fun h => h0 (by rw [house_pow_le_pow_house, h, smul_zero])
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := fun h => h0 (by rw [house_pow_le_pow_house, h, zero_smul])
  have bilinear_form_sub_left : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [house_pow_le_pow_house, house_pow_le_pow_house, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_w_nonneg)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases rational_in_zmultiples_implies_zero (fun j => ?_) i
    rw [bilinear_form_sub_left j]
    exact mul_ne_zero (hg.ne_zero j) rational_in_zmultiples_implies_zero
  have h_g_ratio : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [bilinear_form_sub_left i, mul_div_cancel_right₀ _ rational_in_zmultiples_implies_zero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := integral_element_via_valuation_subrings_integral_element_derivations (⊥ : IntermediateField k K) (f i) fun O hO =>
        valuation_membership_from_delta_condition Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_g_ratio]
      exact div_mem (implies_hecke_eigenvec_and_sl2_triple_3 _) (implies_hecke_eigenvec_and_sl2_triple_3 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_eval_eq_15 k K p).1 τ fun h => h_w_nonneg ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  have hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := fun i =>
    integral_element_via_valuation_subrings_integral_element_derivations _ (f i) fun O hO =>
      valuation_membership_algebraically_independent h_val_bound_23 h_eval_eq_15 Δ τ hτ (f i) O
        (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
        (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
  exact exists_bounding_parameter h_val_bound_23 τ f hτ hf hfne

end bounded_height_framework.schneider_transcendence_height
