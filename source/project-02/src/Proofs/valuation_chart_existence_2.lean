import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem implication_chain_main_result_valuation_chart_existence : setup_skeleton_separation_implies_valuation_separation_bound := by
  intro G K hS L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  have hM' := K.fill L Ω F t hB X b S M hM
  have size : ∀ β c m, c ≠ 0 → M.par_valuation_condition b.1 β c m → m (M.par β) = b.1 c ∧
      (β ∈ S.count_in_N → m (M.par (S.H_dominates_image β)) = M.v (S.H_dominates_image β).1 (M.par β) * (b.1 c)⁻¹) := by
    intro β c m hc hm
    have h1 := hm.1.val_quotient_sub_eq_max hc 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h1
    refine ⟨h1, fun hβ => ?_⟩
    obtain ⟨c0, -, -, hxy⟩ := (hM.par β).2.2 hβ
    rw [eq_mul_inv_iff_mul_eq₀ ((map_ne_zero _).mpr hc), ← h1, mul_comm, ← map_mul, hxy, hm.1.val_eq_b_on_algebra_map,
      ← hV.ext (S.H_dominates_image β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have of_target : ∀ β c m, c ≠ 0 → M.approx_condition_D b.1 β c → M.par_valuation_condition b.1 β c m → ∀ a ∈ M.computable_with_exp_bound β,
      m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1 := by
    intro β c m hc h hm a ha
    obtain ⟨s1, s2⟩ := size β c m hc hm
    have m1 := s1.trans_lt h.1
    have double_poly_map : m (M.par (S.H_dominates_image β)) < 1 := by
      by_cases hβ : β ∈ S.count_in_N
      · rw [s2 hβ, mul_inv_lt_iff₀ (zero_le.trans_lt (h.2 hβ)), one_mul]
        exact h.2 hβ
      · rwa [S.not_mem_ramification_iff_fixed.mp hβ]
    obtain ⟨e, -, a', h1, a'', h2, he⟩ := (K.split L Ω F t hB X b S M hM β).2 a ha
    obtain ⟨x, hx⟩ := hM'.is_match_at β
    have hx' := M.over_iff_conjugation_over.mpr hx
    have small : ∀ γ, M.Over x γ → ∀ f ∈ M.computable_with_exp_bound β, x.upper_tail_sup 0 (M.par γ * f) ∧ b.1 (x.val (M.par γ * f)) < 1 := by
      intro γ hγ f hf
      have r := (hM.par γ).1.1 x hγ
      have f1 := b.1.map_add_le ((hM'.value β f hf).2 x hx).le (b.b_algebraMap_le_one (β.2.val (M.red β.1 f)))
      rw [sub_add_cancel] at f1
      refine ⟨x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio r (hf.1 x hx), ?_⟩
      rw [x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx r (hf.1 x hx), map_mul]
      exact mul_lt_one_of_lt_of_le ((K.coord L Ω F t hB X b S M hM γ).1 x hγ).1.1 f1
    obtain ⟨p1, p2⟩ := small β hx a' h1
    obtain ⟨q_bracket_bound, pm_identity⟩ := small _ hx' a'' h2
    have v := (hM'.value β a ha).2 x hx
    generalize algebraMap L Ω (β.2.val (M.red β.1 a)) = l at v ⊢
    have r := x.zero_algebraMap hC.trivial_on_base e
    rw [he, x.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hC.multiplicative_to_additive_valuation _ _ _ _ _ _ r p1) q_bracket_bound,
      x.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx r p1,
      x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at v
    have w := b.1.map_sub_lt (b.1.map_sub_lt v p2) pm_identity
    rw [show a - algebraMap Ω F l = algebraMap Ω F (e - l) + M.par β * a' + M.par (S.H_dominates_image β) * a'' by
      rw [he, map_sub]
      ring]
    refine m.map_add_lt (m.map_add_lt ?_ ?_) ?_
    · rw [hm.1.val_eq_b_on_algebra_map]
      convert w using 2
      ring
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le m1 (hm.2 _ h1)
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le double_poly_map (hm.2 _ h2)
  intro β c m hc h hm
  have sep : ∀ γ, γ ≠ β → γ ≠ S.H_dominates_image β → ∃ a ∈ M.computable_with_exp_bound γ, m a < 1 ∧ γ.2.val (M.red γ.1 a) = 1 := fun γ h1 h2 => by
    obtain ⟨a, -, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hS L Ω F t hB X b S M hM β γ ∅ h1 h2
    have := of_target β c m hc h hm a (a2 β (by simp))
    rw [a3, map_zero, map_zero, sub_zero] at this
    exact ⟨a, a2 γ (by simp), this, a_le_t_minus_invR_times_J_with_Q⟩
  refine ⟨of_target β c m hc h hm, ?_, fun γ c' hc' h' hm' => ?_, fun hβ => ?_⟩
  · rintro i rfl
    have := hC.infinitely_many_valuations_2 L (S.K i)
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (Set.infinite_range_of_injective
      (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) (i := i))).exists_notMem_finset {β, S.H_dominates_image β}
    obtain ⟨a, a1, a2, a3⟩ := sep ⟨i, P⟩ (fun h => hP (by simp [h])) fun h => hP (by simp [h])
    rw [(hV.extend_valuation_zero _ _ a2.le).mpr a2, (P.val_eq_zero_iff_nonunit hC (.inl rfl)).mpr (.inl rfl)] at a3
    exact zero_ne_one a3
  · by_contra hn
    obtain ⟨a, a1, a2, a3⟩ := sep γ (not_or.mp hn).1 (not_or.mp hn).2
    have := of_target γ c' m hc' h' hm' a a1
    rw [a3, map_one, map_one] at this
    exact a2.ne (valuation_one_near_one.valuation_one_near_one_implies_val_one m this)
  · have x0 : M.par β ≠ 0 := fun h => hm.1.map_ne_zero_2 (by rw [h, zero_div])
    rw [(size β c m hc hm).2 hβ, log_mul_nonneg ((map_ne_zero _).mpr x0) (inv_ne_zero ((map_ne_zero _).mpr hc)), valuation_inv_reduced_basis_valuation]
    rfl

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
