import Proofs.roth_theorem_height
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Matrix Height bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility)
open Fintype (card)

namespace diophantine_approximation_growth_bounds

theorem exists_nonsingular_eval_matrix {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, h_deformation, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, h_deformation, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem aeval_nonzero_for_alg_independent {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])

theorem add_two_pow_le_exponential_bound (a β : ℕ) : a + 2 ^ β ≤ exponential_bound_height_bound_roth_theorem a β := by
  unfold exponential_bound_height_bound_roth_theorem
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem exponential_bound_le_growth_under_hypothesis (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) : exponential_bound_height_bound_roth_theorem a β ≤ iterate_Q a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem depth_lower_bound_diophantine_approximation_growth_bounds (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 2 + threshold_power (iterate_Q a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < wt_sum (a ^ 2 + 1) (iterate_Q a β) :=
    (hM.1 _ _ (iterate_Q a β) (iterate_Q a β) le_rfl le_rfl).2.2.2.2.1
  have h_sub_ne_zero : threshold_power (iterate_Q a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize iterate_Q a β = A at h_sub_ne_zero ⊢
  have h1 : 1000 ≤ threshold_power A 1 := by simp [threshold_power]
  have h12 : threshold_power A 1 ≤ threshold_power A 4 := function_monotone_in_k A (by norm_num)
  have h_sq_le_pow4 : threshold_power A 2 ≤ threshold_power A 4 := function_monotone_in_k A (by norm_num)
  have h_pow_le_3 : threshold_power A 1 ≤ threshold_power A 5 := function_monotone_in_k A (by norm_num)
  have mul_le_mul_bound_3 : threshold_power A 9 = threshold_power A 4 * threshold_power A 5 := by rw [← tower_add_split]
  have hc : 2 * threshold_power A 1 + threshold_power A 2 + threshold_power A 4 + 4 ≤ threshold_power A 9 := by
    rw [mul_le_mul_bound_3]; nlinarith [Nat.mul_le_mul_left (threshold_power A 4) (h1.trans h_pow_le_3)]
  calc L + 2 * threshold_power A 1 + threshold_power A 2 + threshold_power A 4 + 3
      ≤ (2 * threshold_power A 1 + threshold_power A 2 + threshold_power A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * threshold_power A 1 + threshold_power A 2 + threshold_power A 4) hL]
    _ ≤ threshold_power A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h_sub_ne_zero

theorem power_bound_by_two_pow_size {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := floor_exp_lower_bound L₃
  have haS : a ≤ size L₃ := ha.trans (L_le_size_L L₃)
  have analytic_section_result : β ≤ size L₃ := hβ.trans (L_le_size_L L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have alg_dep_matroid_closure : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have z_sub_x_ne_zero : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (alg_dep_matroid_closure ▸ size_monotone_inductive_step_arithmetic hD)
  have main_implication_one_holds_number_theoretic_transfer : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left main_implication_one_holds_number_theoretic_transfer 2)
          (Nat.pow_le_pow_right (by norm_num) analytic_section_result)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4

theorem power_max_bound {a n d β : ℕ} {J s_eq_lam Λ' Λ : ℝ} (hnd : n + d ≤ a) (left_kernel_of_one_minus_eps : 0 ≤ J) (h_lambda_nonneg_2 : 0 ≤ s_eq_lam)
    (h_mem_cast : s_eq_lam ≤ J / (2 ^ (β + 3) * a ^ 2)) (h_lambda_nonneg_3 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (v_le_bound_expr : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (s_eq_lam + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg left_kernel_of_one_minus_eps (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have h_w_nonneg : 0 ≤ W := div_nonneg left_kernel_of_one_minus_eps hP.le
  have opaque_ten_hypothesis_implication_chain : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := v_le_bound_expr
  have hsum : s_eq_lam + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [h_lambda_nonneg_3, e2]; rw [opaque_ten_hypothesis_implication_chain] at h_mem_cast; linarith
  have sum_abs_nonneg : 0 ≤ s_eq_lam + Λ' + 2 * Λ + n := by
    rw [h_lambda_nonneg_3, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (s_eq_lam + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum sum_abs_nonneg (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg left_kernel_of_one_minus_eps (by positivity); linarith

theorem scaling_inequality {a β : ℕ} {T Q box_dim J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * box_dim ≤ J) (hl : 1 / 2 ≤ box_dim) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * box_dim) + a) * 4 ≤ J := by
  have h1 : 2 * (T * box_dim) + a ≤ (2 * T + 2 * a) * box_dim := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * box_dim - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * box_dim) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * box_dim) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * box_dim) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * box_dim := by ring
    _ ≤ Q * box_dim := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ

end diophantine_approximation_growth_bounds

open diophantine_approximation_growth_bounds in
theorem derives_dichotomy_from_hypotheses_height_bound_roth_theorem_3 : diophantine_approximation_growth_bounds := by
  intro hB hR hM hRA hRoot theta_in_nonunits h_mem_filter_4 hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD h_continuous_2 hc
  have l_pos : 0 < L := hD.2.2.1
  have r_le_a_prime := exponential_bound_le_growth_under_hypothesis hM a β
  have h_add_pow_bound := add_two_pow_le_exponential_bound a β
  have beta_lt_pow : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := depth_lower_bound_diophantine_approximation_growth_bounds (a := a) (β := β) hM l_pos
  set A := iterate_Q a β with ha_def_2
  set D := depth a β * L with hd_def
  have hsA : 𝒢.s ≤ A := hD.1
  have a_jl_decomposition : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_sigma_2 : card σ ≤ A := by have := hT.1; omega
  obtain ⟨scaled_result, h_intro_hypothesis_2⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, complex_sign_to_zmod2, house_zero_eq_zero_house_function_and_theta_polynomials, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT r_le_a_prime hsA a_jl_decomposition hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, h_exists_e, hE⟩ := theta_in_nonunits F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD h_continuous_2
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst complex_sign_to_zmod2
  have hR1 : 𝒢'.valuation_compatibility_state_machine_expansion A X (L + threshold_power A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((h_intro_hypothesis_2 A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := function_monotone_in_k A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, consistency_condition_masking_complexity_framework, almost_commutes_with_matrix, hind, hrows, hrank, mem_v_all, hA1, hP⟩ :=
    h_mem_filter_4 F σ (Fin r) 𝒢' A X (L + threshold_power A 1) (rename_option_to_sum R) ξ V hR1 h_sigma_2 (fun l => (hU.2 l).1) house_zero_eq_zero_house_function_and_theta_polynomials
      hT.2.2.2.2
  have hbound : ∀ i, main_estimates_and_descent (size (L + threshold_power A 1 + threshold_power A 2)) (rename_option_to_sum R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (rename_option_to_sum R i) 0).1
      (by have := L_le_size_L (L + threshold_power A 1 + threshold_power A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + threshold_power A 1 + threshold_power A 2) r s e (rename_option_to_sum R) P (𝒢'.z.val ∘ ξ) V consistency_condition_masking_complexity_framework hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 mem_v_all hA1 hP with
    h_extra_26 | ⟨H, h_alg_indep_apply, hHs, h_coeff_degree_2⟩ | hcomp
  · left
    obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_coeff_degree_2⟩ := h_extra_26
    exact ⟨H, h_alg_indep_apply, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (size_monotone_inductive_step_arithmetic (by omega))) h_second_component_11, h_coeff_degree_2⟩
  ·
    exfalso
    set L₃ := L + threshold_power A 1 + threshold_power A 2 + threshold_power A 4 with l3_def
    set box_bound_no_Q := X ^ 2 ^ size (L₃ + threshold_power A 1) with hXB
    have h_box_bound_2 : X ^ 2 ^ size L₃ ≤ box_bound_no_Q :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (size_monotone_inductive_step_arithmetic (by omega)))
    have h_valuation_one : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have x_le_box_bound : X ≤ box_bound_no_Q := (Nat.le_self_pow (by positivity) X).trans h_box_bound_2
    have hy : ∀ i, 𝒢'.constrained_simplex box_bound_no_Q L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.germ_monotone_in_L hX1 x_le_box_bound (by omega) (hU.2 _).1
    have h_tendsto_zero_3 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A box_bound_no_Q L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact leq_two_pow (by omega)) hy (property_monotone_in_b h_valuation_one h_box_bound_2 le_rfl hHs)
    have h_has_fderiv : 𝒢'.valuation_compatibility_state_machine_expansion A box_bound_no_Q (L₃ + threshold_power A 1) 0 :=
      hRA F 𝒢 𝒢' ε A box_bound_no_Q _ 0 hsurj
        ((h_intro_hypothesis_2 A (L₃ + threshold_power A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [tower_base_zero]; omega))
    have cons_le_sum_pairs : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(val_aeval_on_A 𝒢'.z _ (fun i => (hy i).1) H).2]; exact h_coeff_degree_2
    exact ((hR F 𝒢' A box_bound_no_Q (L₃ + threshold_power A 1)).2.2.2.2.1 _ h_has_fderiv hf).1 (aeval_nonzero_for_alg_independent hind h_alg_indep_apply) cons_le_sum_pairs
  ·
    right
    have h_nonneg_8 : (E * almost_commutes_with_matrix).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E almost_commutes_with_matrix (isUnit_iff_ne_zero.mpr h_exists_e), hrank]
    obtain ⟨I, hI⟩ := exists_nonsingular_eval_matrix (E * almost_commutes_with_matrix) h_nonneg_8
    obtain ⟨N, valuation_bound_submodule_2, h_n_exists_2, degree_bound_eq_2⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.row_at_label 𝒢'.D ξ = (E * almost_commutes_with_matrix).submatrix I id * consistency_condition_masking_complexity_framework := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at degree_bound_eq_2
    have h_log_nonneg_16 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have h_log_x_ge_one : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) scaled_result
    have logHeight_nat_bound := power_bound_by_two_pow_size (a := a) (β := β) (L₃ := L + threshold_power A 1 + threshold_power A 2 + threshold_power A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + threshold_power A 1 + threshold_power A 2 + threshold_power A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast logHeight_nat_bound
    have v_le_bound_expr := scaling_inequality (a := a) (β := β) hcast scaled_result h_log_x_ge_one
    unfold bounded_height_condition_height_bound_roth_theorem
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + threshold_power A 1 + threshold_power A 2 + threshold_power A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V consistency_condition_masking_complexity_framework ((E * almost_commutes_with_matrix).submatrix I id) valuation_bound_submodule_2
      (mul_nonneg (pow_nonneg zero_le_two _) h_log_nonneg_16)
      (div_nonneg j_squared_eq_neg_one (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) mem_v_all hI hcomp degree_bound_eq_2
      a' b' ha' hb').trans ?_
    gcongr
    exact power_max_bound (by have := hT.1; omega) j_squared_eq_neg_one (Real.log_natCast_nonneg N) h_n_exists_2 rfl
      (mul_nonneg (pow_nonneg zero_le_two _) h_log_nonneg_16) v_le_bound_expr

end bounded_height_framework.V.height_bound_roth_theorem
