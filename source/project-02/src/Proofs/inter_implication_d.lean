import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem inter_implication_d_holds : inter_implication_d := by
  intro k l hF hG hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 b
  have hC := k.def_X
  obtain ⟨X⟩ := k.nonempty_frame (Ω := Ω) (F := F)
  obtain ⟨Φ, hs⟩ := exists_finset_satisfying hs0
  obtain ⟨S, M, hM', hΦ, -⟩ := l.finite_chart_decomposition L Ω F t ht X b Φ
  have hM := hM'.pre
  obtain ⟨f1, -, parametric_hypotheses_imply_cardinality_bound, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨g1, -, -, analytic_zeta_polynomial_dependence_result, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
  refine ⟨fun c => ?_, fun n => ⟨?_, fun φ hφ => ⟨(n1 n φ hφ).2, fun x => ?_, fun Φ σ hs hσ => ?_⟩⟩⟩
  · rw [(n1 1 _ (by simpa using parametric_hypotheses_imply_cardinality_bound c)).1]
    refine Finset.sup_le fun i _ => div_le_one_of_le₀ ?_ zero_le'
    simp only [Nat.cast_one, zpow_one, (analytic_zeta_polynomial_dependence_result i).2]
    refine (M.v i).map_sum_le fun e _ => ?_
    rw [map_mul, hM.ext]
    exact (mul_le_of_le_one_left' (b.b_algebraMap_le_one _)).trans
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e))
  · exact ((l.one L Ω F t ht X b S M hM _ (((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).1).2.2.2.2.2 _
      (hC.h_finite_dim_7 Ω F _)).congr fun φ hφ => (n1 n φ hφ).1.symm
  · rcases eq_or_ne φ 0 with rfl | h0
    · have := x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0
      rw [map_zero] at this
      simp [this]
    obtain ⟨c, -, c2, matrix_divisibility_implies_subspace_preservation⟩ := (n1 n φ hφ).2 h0
    obtain ⟨r1, r2, -⟩ := (l.rings L Ω F t ht X b S M hM).1 x
    obtain ⟨i, a, ha, e⟩ := matrix_divisibility_implies_subspace_preservation _ r2
    obtain ⟨a1, a2⟩ := (r1 a).1 ha
    have hp := x.valuation_uniformizer_is_nonzero hC.h_val_surjective
    have a3 : x.upper_tail_sup 0 (s i / x.frame_K_of_other_place ^ low s x) := by
      have := x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((f1 x).2.1 i) (b := x.frame_K_of_other_place ^ (-low s x)) (m := -low s x) (Or.inr (by
        rw [x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hp, x.valuation_uniformizer_val hC.h_val_surjective, mul_one]))
      rwa [add_neg_cancel, zpow_neg, ← div_eq_mul_inv] at this
    have a_le_t_minus_invR_times_J_with_Q := x.place_vanishes_at_power hC a3 n
    rw [← c2, show φ / x.frame_K_of_other_place ^ (n * low s x) = c • (a * (s i / x.frame_K_of_other_place ^ low s x) ^ n) by
      rw [e, mul_comm (n : ℤ), zpow_mul, zpow_natCast, div_pow, smul_div_assoc, mul_div_assoc],
      x.smul_fst_commutes hC c (by simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio a1 a_le_t_minus_invR_times_J_with_Q),
      x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx a1 a_le_t_minus_invR_times_J_with_Q, x.ring_hom_preserves_pow_discriminant_height_main hC a3, map_mul, map_mul, map_pow]
    exact mul_le_mul_right ((mul_le_of_le_one_left' a2).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => b.1 (x.val (s e / x.frame_K_of_other_place ^ low s x))) (Finset.mem_univ i)) n)) _
  · obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
    obtain ⟨g1, -, -, analytic_zeta_polynomial_dependence_result, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
    have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
    have p := fun n i => ((((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).2.2 i).2.2
    have one_le_Co_choice_cardinality_bounds_2 := (l.one L Ω F t ht X b S M hM _ g1).2.2.1
    have hr' : ∀ i, M.v i σ / gauss_valuation_supremum M (epsilon_select_normalizing_element M s) i = r := fun i => by
      rw [hr i, ← (analytic_zeta_polynomial_dependence_result i).2, mul_div_cancel_right₀ _ (one_le_Co_choice_cardinality_bounds_2 i)]
    have := S.pos
    have hm : σ * φ ∈ bounded_element_submodule Ω ((n + 1) • neg_low_s Ω s) := (hC.valuation_ring_membership Ω F _ _).2 fun x => by
      have := x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hC.valuation_ring_membership Ω F _ _).1 hσ.2.1 x) ((hC.valuation_ring_membership Ω F _ _).1 hφ x)
      rwa [succ_nsmul', Finsupp.add_apply, neg_add]
    rw [(n1 _ _ hm).1, (n1 1 σ (by simpa using hσ.2.1)).1, (n1 n φ hφ).1]
    simp only [max_normalized_valuation_ratio, p]
    simp only [zpow_natCast, pow_one, hr', Finset.sup_const Finset.univ_nonempty, NNReal.mul_finset_sup,
      map_mul, pow_succ' _ n, mul_div_mul_comm]

end bounded_height_framework.scheme_height_bounds.Inter
