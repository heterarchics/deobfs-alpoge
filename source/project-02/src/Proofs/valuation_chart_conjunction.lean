import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem lattice_reduction_axioms_imply_adjoin_top_point_exists : arith_definability_transfer := by
  intro hC L K _ _ _ hK T hT
  have implies_E : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ → ∀ c, f ≠ algebraMap L K c := by
    rintro _ h c rfl
    obtain ⟨x, hx, -⟩ := hK.finite_type_integral_finitely_generated
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)] at h
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_top (x := x))
    exact hx (isAlgebraic_algebraMap d)
  have one : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ →
      ∃ P : valuation_subring_data_reduced_basis_valuation L K, P.to_fin_conversion f = -1 ∧ ∀ Q, Q ≠ P → 0 ≤ Q.to_fin_conversion f := by
    intro f hf
    have pair_zero_eq_encode_decode_state : f ≠ 0 := fun h => implies_E f hf 0 (by rw [h, map_zero])
    have h := (hC.derivation_negativity_degree L K f (implies_E f hf)).2
    rw [hf, IntermediateField.finrank_top, divisor_data.derivation_negativity_degree, Finsupp.sum, Nat.cast_one] at h
    simp only [valuation_agrees_with hC.valuation_finite_support_3 pair_zero_eq_encode_decode_state] at h
    obtain ⟨P, hP, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hP] at h
    have h2 := Finset.sum_nonneg (s := (property_closed_under_division L f).support.erase P) fun Q _ => le_max_left 0 (-Q.to_fin_conversion f)
    refine ⟨P, by omega, fun Q hQ => not_lt.mp fun h3 => ?_⟩
    have h4 := Finset.single_le_sum (s := (property_closed_under_division L f).support.erase P) (fun Q _ => le_max_left 0 (-Q.to_fin_conversion f))
      (Finset.mem_erase.mpr ⟨hQ, Finsupp.mem_support_iff.mpr (valuation_agrees_with hC.valuation_finite_support_3 pair_zero_eq_encode_decode_state Q ▸ h3.ne)⟩)
    omega
  have z : ∀ c, T - algebraMap L K c ≠ 0 := fun c => sub_ne_zero.mpr (implies_E T hT c)
  have valuation_subring_integral : T ≠ 0 := by simpa using z 0
  obtain ⟨I, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := one T hT
  choose P p1 p2 using fun c => one (T - algebraMap L K c)⁻¹ (by
    rw [eq_top_iff, ← hT, IntermediateField.adjoin_simple_le_iff]
    simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self L (T - algebraMap L K c)⁻¹))
      (IntermediateField.algebraMap_mem _ c))
  simp only [valuation_subring_data_reduced_basis_valuation.valuation_inv_negates _ hC.valuation_log_index_multiplicative_height_valuation_decompositio (z _), neg_inj, neg_nonneg] at p1 p2
  have inf : ∀ c, I.to_fin_conversion (T - algebraMap L K c) = -1 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using choice_I2_lower_bound
    · rw [sub_eq_add_neg, I.valuation_of_sum_dominated hC valuation_subring_integral, choice_I2_lower_bound]
      rw [I.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio, hC.trivial_on_base _ _ I c hc, choice_I2_lower_bound]
      norm_num
  have fin : ∀ l c, (P l).to_fin_conversion (T - algebraMap L K c) = if l = c then 1 else 0 := fun l c => by
    split_ifs with h
    · exact h ▸ p1 l
    · have h1 := hC.trivial_on_base _ _ (P l) _ (sub_ne_zero.mpr h)
      rw [show T - algebraMap L K c = algebraMap L K (l - c) + (T - algebraMap L K l) by rw [map_sub]; ring,
        (P l).valuation_of_sum_dominated hC ((map_ne_zero _).mpr (sub_ne_zero.mpr h)) (by rw [h1, p1]; norm_num), h1]
  have all : ∀ Q, Q ≠ I → ∃ l, Q = P l := fun Q hQ => ⟨Q.val T, not_not.mp fun h => by
    have h1 := (Q.val_reduction_step hC (.inr (choice_alpha_exponential_bound Q hQ))).resolve_left (z _)
    have h2 := p2 _ Q h
    omega⟩
  refine ⟨fun o => o.elim I P, ⟨?_, fun Q => ?_⟩, inf, fin, ?_⟩
  · rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd ((inf l').symm.trans ((congrArg (valuation_subring_data_reduced_basis_valuation.to_fin_conversion · _) h).trans (p1 l'))) (by norm_num)
    · exact absurd ((inf l).symm.trans ((congrArg (valuation_subring_data_reduced_basis_valuation.to_fin_conversion · _) h.symm).trans (p1 l))) (by norm_num)
    · simpa using (fin l l').symm.trans ((congrArg (valuation_subring_data_reduced_basis_valuation.to_fin_conversion · _) h).trans (p1 l'))
  · rcases eq_or_ne Q I with rfl | h
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := all Q h
      exact ⟨some l, rfl⟩
  · obtain ⟨D, hD⟩ := hC.exists_derivation_unit L K T (implies_E T hT)
    have h := hC.rank_formula_3 L K ⟨T, D, hD⟩
    rw [show Frame.K ⟨T, D, hD⟩ = Finsupp.single I (-2) from Finsupp.ext fun Q => ?_, divisor_data.degree_2,
      Finsupp.sum_single_index rfl] at h
    · omega
    rcases eq_or_ne Q I with rfl | h
    · rw [hC.frame_k_formula _ _ _ Q T⁻¹ (by rw [Q.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio valuation_subring_integral, choice_I2_lower_bound, neg_neg]), Finsupp.single_eq_same]
      simp [D.leibniz_inv, hD, Q.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio, Q.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio (pow_ne_zero 2 valuation_subring_integral), Q.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio valuation_subring_integral, choice_I2_lower_bound]
    · obtain ⟨l, rfl⟩ := all Q h
      rw [hC.frame_k_formula _ _ _ _ _ (p1 l), Finsupp.single_eq_of_ne h]
      simp [hD, valuation_subring_data_reduced_basis_valuation.height_one_valuation_one _ hC.valuation_log_index_multiplicative_height_valuation_decompositio]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
