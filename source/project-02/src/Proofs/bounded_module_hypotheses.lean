import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem bounded_module_from_hypotheses : bounded_module_from_four_hypotheses := by
  intro hC hP hG h_extra_79 L Ω F _ _ _ _ _ _ b S V hb hV
  have cl : ∀ i (l : L), V.v i (card_le_pow_self Ω l : F) ≤ 1 := fun i l => by rw [hV.ext]; exact hb.sum_log_terms_bounded l
  have val_ev_dominated_by_const : ∀ i f, valuation_subring_condition_Frame b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l := fun i f => by
    rw [(hG L Ω F b hb _ f).1 (hV.ext i)]
    refine and_congr_right fun hf => forall_congr' fun l => not_congr ?_
    rw [← hV.extend_valuation_zero _ _ (hV.v_sub_le_one hf (cl i l)), hV.red_sub hf (cl i l), hV.extend_valuation_algebra_map, sub_eq_zero]
  have degree_shifted_map : ∀ i, valuation_subring_condition_Frame b (V.v i) (V.z i) := fun i => (val_ev_dominated_by_const i _).2 ⟨(hV.frame i).1, fun l h => by
    have := (S.X i).hD
    rw [← (hV.frame i).2, h] at this
    simp at this⟩
  have ex : ∀ i, derivation_extension_property_derivation_valuation_extension b (V.v i) := fun i => by
    have := (hC.derivation_negativity_degree Ω F _ ((hG L Ω F b hb _ _).2 (degree_shifted_map i)).2.2.1).1
    exact (h_extra_79 L Ω F b hb _ _ (degree_shifted_map i)).2.2 inferInstance
  have scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1 := fun i a ha => by
    obtain ⟨c, hc⟩ := (ex i).2 a
    exact ⟨c⁻¹, by rw [hV.val_smul_valuation_order_reduction, map_inv₀, ← hc, inv_mul_cancel₀ (by simpa using ha)]⟩
  have const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 →
      V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l := fun i c l h => hV.red_algebraMap_omega (hb.sum_log_terms_bounded l) h
  have int_to_zmod_reduction : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a :=
    fun i c l a h ha => by
      rw [Algebra.smul_def, hV.cast_zmod_mul _ _ _ (by rw [hV.ext]; exact hb.le_of_tendsto_const h) ha, const i c l h,
        Algebra.smul_def]
  have sl : ∀ (β : S.dependent_pair_type) a (c : Ω), V.v β.1 (c • a) = 1 → V.lift_to_pair_construction Ω β a = β.2.to_fin_conversion (V.red β.1 (c • a)) := fun β a c h => by
    have h' := Classical.epsilon_spec (p := fun c : Ω => V.v β.1 (c • a) = 1) ⟨c, h⟩
    unfold valuation_reduction_data_reduced_basis_valuation.lift_to_pair_construction
    generalize Classical.epsilon (α := Ω) _ = e at h' ⊢
    have c0 : c ≠ 0 := by rintro rfl; simp at h
    have e1 : e • a = (e / c) • c • a := by rw [smul_smul, div_mul_cancel₀ _ c0]
    have h1 : b (e / c) = 1 := by rwa [e1, hV.val_smul_valuation_order_reduction, h, mul_one] at h'
    obtain ⟨l, hl⟩ := hb.residue _ h1.le
    rw [e1, int_to_zmod_reduction _ _ l _ hl h.le, Algebra.smul_def, β.2.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base ((hb.valuation_eq_one_iff_nonzero hl).1 h1)]
  refine ⟨ex, hV.val_smul_valuation_order_reduction, scale, hV.red_zero_eq_zero, hV.red_one_eq_one, fun i a => hV.red_neg, fun i a a' => hV.red_sub,
    fun i a n h => hV.red_pow_nat h n, fun i a => hV.red_inv_val_eq_one, fun i J s a h => (hV.red_sum_integral s a h).1,
    fun i J s a h => (hV.red_prod_integral s a h).1, const, int_to_zmod_reduction, fun i f p p' hf h => ?_, val_ev_dominated_by_const, degree_shifted_map, sl, fun β a a' ha ha' => ?_,
    fun β c hc => ?_⟩
  · have hp : ∀ n : ℕ, V.v i (f ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hf
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)),
      aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree)), (hV.red_sum_integral _ _ fun n _ => by
        rw [hV.val_smul_valuation_order_reduction]; exact mul_le_one' (hb.le_of_tendsto_const   (h n)) (hp n)).1]
    exact Finset.sum_congr rfl fun n _ => by rw [int_to_zmod_reduction _ _ _ _ (h n) (hp n), hV.red_pow_nat hf]
  · obtain ⟨c, h⟩ := scale β.1 a ha
    obtain ⟨c', h'⟩ := scale β.1 a' ha'
    have e : (c * c') • (a * a') = c • a * c' • a' := (smul_mul_smul_comm c a c' a').symm
    rw [sl β _ (c * c') (by rw [e, map_mul, h, h', one_mul]), e, sl β a c h, sl β a' c' h', hV.cast_zmod_mul _ _ _ h.le h'.le,
      hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ ((hV.red_ne_zero_iff_val_eq_one h.le).1 h) ((hV.red_ne_zero_iff_val_eq_one h'.le).1 h')]
  · have e : c⁻¹ • algebraMap Ω F c = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [sl β _ c⁻¹ (by simp [e]), e, hV.red_one_eq_one, β.2.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
