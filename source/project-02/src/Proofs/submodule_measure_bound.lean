import Proofs.reduced_basis_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.submodule_measure_approximation

open bounded_height_framework.reduced_basis_valuation IntermediateField Module
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem basis_element_in_submodule (W : Submodule Ω V) (i : Fin (finrank Ω W)) : lift_to_extended_index W i ∈ W := by
  unfold lift_to_extended_index
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem valuation_cong_on_submodule {ν ν' : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V}
    (h : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : volume_of_submodule ν W = volume_of_submodule ν' W := by
  unfold volume_of_submodule
  refine congrArg _ (funext fun b => congrArg neg_log ?_)
  unfold atom_2
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => h b _ ?_
  exact W.sum_mem fun j _ => W.smul_mem _ (basis_element_in_submodule W j)

theorem finrank_quotient_complement {H U : Submodule Ω V} (h_sub_map_le_sub : H ≤ U) [FiniteDimensional Ω U] :
    finrank Ω (U.map H.mkQ) + finrank Ω H = finrank Ω U := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.mkQ.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe h_sub_map_le_sub).finrank_eq]

theorem exists_submodule_of_rank_succ (W : Submodule Ω V) {m : ℕ} (hW : finrank Ω W = m + 1) :
    ∃ H ≤ W, finrank Ω H = m := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hW
  let e := finBasisOfFinrankEq Ω W hW
  refine ⟨Submodule.span Ω (Set.range fun i : Fin m => (e i.castSucc : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (e _).2
  · rw [finrank_span_eq_card, Fintype.card_fin]
    exact (e.linearIndependent.comp _ (Fin.castSucc_injective m)).map' W.subtype W.ker_subtype

theorem up_succ_decomposition_operator_norm_indicator_properties (hB : transcendental_extension_setup L t) (hSub : norm_downward_closed) (h_theta_diff_2 : norm_on_cyclic_submodule) (h_extra_param_2 : norm_under_linear_map) (aux_combined : density_dim_two)
    {ν : ring_hom_data L t → V → ℝ≥0} {H W : Submodule Ω V} (hW : admissible_norm ν W) (le_of_kernel : H ≤ W) {m : ℕ}
    (hH : finrank Ω H = m) (hWr : finrank Ω W = m + 2) {η : ℝ} (hη : 0 < η) :
    ∃ G, H ≤ G ∧ G ≤ W ∧ finrank Ω G = m + 1 ∧ (volume_of_submodule ν H + volume_of_submodule ν W) / 2 - η ≤ volume_of_submodule ν G := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
  let f := H.mkQ
  have hkf : LinearMap.ker f = H := Submodule.ker_mkQ H
  obtain ⟨hQa, hQe⟩ := h_extra_param_2 L Ω t hB V (V ⧸ H) V ν f W hW
  have l_maps_to_zero : W ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr le_of_kernel
  rw [l_maps_to_zero] at hQe
  have h2 : finrank Ω (W.map f) = 2 := by
    have h := finrank_quotient_complement le_of_kernel
    change finrank Ω (W.map f) + finrank Ω H = finrank Ω W at h
    omega
  obtain ⟨y, hy, hy0, h_directed⟩ :=
    aux_combined L Ω t hB (V ⧸ H) V V (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) η hQa h2 hη
  obtain ⟨-, opaque_theorem_in_namespace_Y⟩ := h_theta_diff_2 L Ω t hB (V ⧸ H) V V (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) y hQa hy hy0
  let G := W ⊓ (Ω ∙ y).comap f
  have h_dim_bound_4 : G ≤ W := inf_le_left
  have hHG : H ≤ G := le_inf le_of_kernel fun x hx => by
    show f x ∈ Ω ∙ y
    rw [LinearMap.mem_ker.mp (hkf.symm ▸ hx : x ∈ LinearMap.ker f)]
    exact Submodule.zero_mem _
  have w_analytic_at : admissible_norm ν G := hSub L Ω t hB V V V ν W G hW h_dim_bound_4
  have h_map_eq_meet : G.map f = Ω ∙ y := by
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ⟨hx, show f x ∈ Ω ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self y⟩, hxy⟩
  have h_g_le_k : G ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHG
  obtain ⟨-, const_fn_bound⟩ := h_extra_param_2 L Ω t hB V (V ⧸ H) V ν f G w_analytic_at
  rw [h_g_le_k, h_map_eq_meet] at const_fn_bound
  have hcong : volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f G) (Ω ∙ y) = volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (Ω ∙ y) := by
    refine valuation_cong_on_submodule fun b z hz => ?_
    unfold derivation_quotient_rule_derivation_quotient_extension
    congr 1
    ext s
    constructor
    · rintro ⟨v, frame_derivative_formula, hfv, hs⟩
      exact ⟨v, h_dim_bound_4 frame_derivative_formula, hfv, hs⟩
    · rintro ⟨v, frame_derivative_formula, hfv, hs⟩
      exact ⟨v, ⟨frame_derivative_formula, show f v ∈ Ω ∙ y by rw [hfv]; exact hz⟩, hfv, hs⟩
  have : FiniteDimensional Ω G := Submodule.finiteDimensional_of_le h_dim_bound_4
  have h_extra_79 := finrank_quotient_complement hHG
  change finrank Ω (G.map f) + finrank Ω H = finrank Ω G at h_extra_79
  rw [h_map_eq_meet, finrank_span_singleton hy0] at h_extra_79
  refine ⟨G, hHG, h_dim_bound_4, by omega, ?_⟩
  linarith

theorem rank_m_plus_one_measure_approximation (hB : transcendental_extension_setup L t) (hSub : norm_downward_closed) (h_theta_diff_2 : norm_on_cyclic_submodule) (h_extra_param_2 : norm_under_linear_map)
    (h_l1_norm_height : height_attainment_via_admissible_norm) (aux_combined : density_dim_two) (ν : ring_hom_data L t → V → ℝ≥0) (m : ℕ) :
    ∀ W : Submodule Ω V, admissible_norm ν W → finrank Ω W = m + 2 → ∀ ε : ℝ, 0 < ε →
      ∃ H ≤ W, finrank Ω H = m + 1 ∧ ((m : ℝ) + 1) * volume_of_submodule ν W ≤ ((m : ℝ) + 2) * volume_of_submodule ν H + ε := by
  induction m with
  | zero =>
    intro W hW hWr ε hε
    obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs, h_val_lt_one_12⟩ := aux_combined L Ω t hB V V V ν W (ε / 2) hW hWr (half_pos hε)
    obtain ⟨-, v_eval_ratio_eq⟩ := h_theta_diff_2 L Ω t hB V V V ν W v hW frame_derivative_formula cons_le_sum_pairs
    refine ⟨Ω ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr frame_derivative_formula, finrank_span_singleton cons_le_sum_pairs, ?_⟩
    rw [v_eval_ratio_eq]
    push_cast
    linarith
  | succ m ih =>
    intro W hW hWr ε hε
    obtain ⟨a, ha⟩ := h_l1_norm_height L Ω t hB V V V ν W hW
    let S : Set ℝ := {x | ∃ U ≤ W, finrank Ω U = m + 2 ∧ volume_of_submodule ν U = x}
    have nonempty_set : S.Nonempty := by
      obtain ⟨U, hU, u_r_nonneg⟩ := exists_submodule_of_rank_succ W (m := m + 2) (by rw [hWr])
      exact ⟨_, U, hU, u_r_nonneg, rfl⟩
    have h_bdd_above_2 : BddAbove S := by
      refine ⟨volume_of_submodule ν W + a, ?_⟩
      rintro _ ⟨U, hU, u_r_nonneg, rfl⟩
      have h1 := ha U hU
      have h2 : ((finrank Ω W : ℝ) - finrank Ω U) = 1 := by rw [u_r_nonneg, hWr]; push_cast; ring
      rw [h2, mul_one] at h1
      linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    let δ : ℝ := ε / (8 * ((m : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    have h_k_delta_bound : ((m : ℝ) + 2) * δ = ε / 8 := by
      simp only [δ]
      field_simp
    obtain ⟨_, ⟨F, h_remaining_4, h_extra_hypothesis_7, rfl⟩, hF⟩ := exists_lt_of_lt_csSup nonempty_set (sub_lt_self (sSup S) hδ)
    obtain ⟨H, h_log_norm_identity, h_h_bound, h_diff_on_ball_5⟩ :=
      ih F (hSub L Ω t hB V V V ν W F hW h_remaining_4) h_extra_hypothesis_7 (ε / 2) (half_pos hε)
    obtain ⟨G, -, h_dim_bound_4, h_extra_79, h_log_height_bound_15⟩ :=
      up_succ_decomposition_operator_norm_indicator_properties hB hSub h_theta_diff_2 h_extra_param_2 aux_combined hW (h_log_norm_identity.trans h_remaining_4) h_h_bound hWr hδ
    have h_log_height_8 : volume_of_submodule ν G ≤ sSup S := le_csSup h_bdd_above_2 ⟨G, h_dim_bound_4, h_extra_79, rfl⟩
    refine ⟨F, h_remaining_4, h_extra_hypothesis_7, ?_⟩
    have h1 : volume_of_submodule ν W ≤ 2 * volume_of_submodule ν F + 4 * δ - volume_of_submodule ν H := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    push_cast
    linarith

theorem exists_vector_near_average_measure (hB : transcendental_extension_setup L t) (hSub : norm_downward_closed) (h_theta_diff_2 : norm_on_cyclic_submodule) (h_extra_param_2 : norm_under_linear_map)
    (h_l1_norm_height : height_attainment_via_admissible_norm) (aux_combined : density_dim_two) (ν : ring_hom_data L t → V → ℝ≥0) (n : ℕ) :
    ∀ W : Submodule Ω V, admissible_norm ν W → finrank Ω W = n + 1 → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ W, v ≠ 0 ∧ volume_of_submodule ν W / ((n : ℝ) + 1) - ε ≤ norm_of_vector ν v := by
  induction n with
  | zero =>
    intro W hW hWr ε hε
    have kernel_nonzero : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hWr
      omega
    obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
    have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
    have h_t_sub : Ω ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr frame_derivative_formula) (by rw [finrank_span_singleton cons_le_sum_pairs, hWr])
    obtain ⟨-, v_eval_ratio_eq⟩ := h_theta_diff_2 L Ω t hB V V V ν W v hW frame_derivative_formula cons_le_sum_pairs
    refine ⟨v, frame_derivative_formula, cons_le_sum_pairs, ?_⟩
    rw [← v_eval_ratio_eq, h_t_sub]
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  | succ n ih =>
    intro W hW hWr ε hε
    obtain ⟨H, le_of_kernel, h_h_bound, h_diff_on_ball_5⟩ :=
      rank_m_plus_one_measure_approximation hB hSub h_theta_diff_2 h_extra_param_2 h_l1_norm_height aux_combined ν n W hW hWr (ε / 2) (half_pos hε)
    obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs, h_val_lt_one_12⟩ :=
      ih H (hSub L Ω t hB V V V ν W H hW le_of_kernel) h_h_bound (ε / 2) (half_pos hε)
    refine ⟨v, le_of_kernel frame_derivative_formula, cons_le_sum_pairs, ?_⟩
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hpq : 1 ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) := by nlinarith
    have key : volume_of_submodule ν W / ((n : ℝ) + 1 + 1) - volume_of_submodule ν H / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_sub_div _ _ hq.ne' hp.ne', div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith

end bounded_height_framework.reduced_basis_valuation.submodule_measure_approximation

namespace bounded_height_framework.reduced_basis_valuation

open Module

theorem ten_hypothesis_implication_chain_reduced_basis_valuation : ten_hypotheses_imply_height_attainment := by
  intro _ _ hSub _ h_theta_diff_2 h_extra_param_2 h_l1_norm_height _ aux_combined L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ ν W ε hW h_w_nonneg hε
  have hW' := hW
  obtain ⟨-, N, r, e, he, -⟩ := hW'
  have : FiniteDimensional Ω W := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hpos : 0 < finrank Ω W := by
    rw [pos_iff_ne_zero]
    intro h
    exact h_w_nonneg (Submodule.finrank_eq_zero.mp h)
  obtain ⟨n, hn⟩ : ∃ n, finrank Ω W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs, h_val_lt_one_12⟩ :=
    submodule_measure_approximation.exists_vector_near_average_measure hB hSub h_theta_diff_2 h_extra_param_2 h_l1_norm_height aux_combined ν n W hW hn ε hε
  refine ⟨v, frame_derivative_formula, cons_le_sum_pairs, ?_⟩
  rw [hn]
  push_cast
  exact h_val_lt_one_12

end bounded_height_framework.reduced_basis_valuation
