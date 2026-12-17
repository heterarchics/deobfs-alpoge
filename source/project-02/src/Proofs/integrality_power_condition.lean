module
public import Proofs.gluing_data_height_bound
public import Proofs.det_row_cofactor
public import Proofs.integral_element_adjoin
public import Proofs.uniform_integrality_exponent
public import Proofs.valuation_subring_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

theorem integrality_power_condition_holds : integrality_power_condition := by
  classical
  intro K _ _ n g D A hA hK w s f hw _ _ _ det_bound_divisibility bilinear_sum_eq
  refine uniform_integrality_exponent A _ det_bound_divisibility s fun I => ?_
  set y := (Matrix.of fun i => w (I i)).det / f
  by_cases hy0 : y = 0
  · exact ⟨1, one_pos, by rw [hy0, zero_pow one_ne_zero, zero_div]; exact isIntegral_zero⟩
  refine integral_element_y_power_over_s A (det_bound_divisibility I) s (by_contra fun hs => ?_)
  have hAB : A ≤ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) :=
    fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
  have h_fg : (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))).FG := by
    obtain ⟨S, hS⟩ := hA
    refine ⟨insert y⁻¹ S, ?_⟩
    rw [Finset.coe_insert, ← Algebra.adjoin_insert_adjoin, hS]
  obtain ⟨O, δ, hO, hδ, h_remainder_11⟩ := existence_valuation_subring_derivation _ h_fg
    (fun x => by obtain ⟨p, hp, q, hq, rfl⟩ := hK x; exact ⟨p, hAB hp, q, hAB hq, rfl⟩) hs
  exact h_remainder_11 (derivation_quotient_integrality_derivations_and_power_series_independence D A w s f hw bilinear_sum_eq O (fun a ha => hO a (hAB ha)) δ
    (fun a ha => hδ a (hAB ha)) I hy0 (hO _ (Algebra.subset_adjoin (Set.mem_insert _ _))))

end valuation_height_bounds_3.derivations_and_power_series_independence
