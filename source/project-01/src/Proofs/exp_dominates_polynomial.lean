import Proofs.analytic_periodic_action
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem exists_dominating_exponent (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem exp_dominates_polynomial (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem main_theorem_conjunction_fifteen_hypotheses : conjunction_of_fifteen_hypotheses := by
  classical
  intro j_cusp_form_discriminant_decay _ fiber_nonempty_under_nonvanishing construct_submodule_family zeta_eval_triple short aeval_valuation_one_preserved ch c_maps_full_monomial_to_one single_element of_target ind bp h_flat_case_3 fg_implies_finite_span g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := exists_dominating_exponent c₁ C c₀
  obtain ⟨_, -, weighted_finsupp_sum_def⟩ := aeval_valuation_one_preserved g
  obtain ⟨_, -, E2⟩ := aeval_valuation_one_preserved (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX log_height_upper_bound_height_bounds_and_monotonicity hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, real_combined_power_bound⟩ := hc X hX
  have hF := fg_implies_finite_span g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, kernel_nonzero, hD, ho, hfin, hnon, hcard, hsep, log_height_rational_bound⟩ :=
    bp d h X hX log_height_upper_bound_height_bounds_and_monotonicity (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := kernel_nonzero a (mem_ball_self hε) I imaginary_unit_in_upper_half_plane
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_r_bound_le_qy : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_theta_param, hc0, hR, hk, has_deriv_at_smul_single, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_r_bound_le_qy))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (fiber_nonempty_under_nonvanishing _ _ e _ S Γ hS hcon.nonempty _ hb)
    (zeta_eval_triple _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_pow_le_pow_three : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have valuation_bound_4 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_k_upper : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have poly_inequality : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have poly_degree_bound : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_k_upper poly_inequality poly_degree_bound n1
  generalize X ^ c = W at n1 real_combined_power_bound ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have exp_product_bound_2 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have two_pow_k_bound : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have k_at_least_three := (exp_dominates_polynomial k 0 V h_k_upper (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, ratio_le_sum_cross⟩ := h_flat_case_3 g
  have han : ∀ j (D : Set (upper_triangle_function (g + g))), AnalyticOnNhd ℂ (extract_bool_block j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = symmetric_block_matrix fun j => extract_bool_block j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (ratio_le_sum_cross v).1]
  have hm : ∀ p ∈ S, ∀ j, extract_bool_block j p.2.1 ∈ transcendence_flatness_framework g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, extract_bool_block j (extend_action γ.1 p.2.1) = extend_action (ρ j γ) (extract_bool_block j p.2.1) := fun p hp γ j => by
    have := ((ratio_le_sum_cross _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (ratio_le_sum_cross _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (extract_bool_block j p.2.1)) (sym (extract_bool_block j q.2.1)) := fun p hp q hq κ hκ =>
    ((ratio_le_sum_cross _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨poly_family, h₀⟩ := has_deriv_at_smul_single 0 (mem_ball_self h_theta_param.1)
  obtain ⟨ε', hε', box_extension_bound⟩ := of_target _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have kernel_nonzero_y := kernel_nonzero y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : upper_set r y I ∈ ball (upper_set r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_height_error_eq, commutator_in_r⟩ := single_element _ d e _ S Γ X r y hS hH hO kernel_nonzero_y
  obtain ⟨T₀, hT₀, hTS, h_open_cover_3⟩ := hO (upper_set r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, analytic_section_into_set S r y β ∧ β I = fiber_action_on_point γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', phi_preserves_sum_condition⟩ := box_extension_bound _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_height_error_eq I imaginary_unit_in_upper_half_plane _ (hS.E_element_sum_zero γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_theta_param).1 a' hst).2.1
    rw [hc0, e0] at e2
    have bounded_rational_projection_from_linear_map := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) phi_preserves_sum_condition).2.2.2.1 γ
    rw [← sym_commutes_with_projection j_cusp_form_discriminant_decay γ _ (hH _ hq'), ← sym_commutes_with_projection j_cusp_form_discriminant_decay γ _ (hH _ hq)] at bounded_rational_projection_from_linear_map
    have bounded_height_and_index_main_implication := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.E_element_sum_zero γ hγ _ hq'))).2 _ two_pow_k_bound e2).2.2.1 3 _ zero_le_three bounded_rational_projection_from_linear_map
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.E_element_sum_zero γ hγ _ hq))).2 _ (by linarith) bounded_height_and_index_main_implication).2.1 _ k_at_least_three
  choose β γ hγ hβ h_mem_dual h_beta_prop using h1
  have h2 := fun i => (commutator_in_r _ (hβ i)).2
  choose affine_transform T hT hp0 hpX hper using h2
  have hM := fun i j => c_maps_full_monomial_to_one g (affine_transform i) (fun u => extract_bool_block j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analytic_fst_projection (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (extract_bool_block j (a₀.β 0)) ∈ symm_implies g := hm _ h₀
  have hsa : ∀ v ∈ transcendence_flatness_framework g, ∀ δ : multiplicative_submultiplicative g, H_det_one δ.1 (sym v) ∈ symm_implies g := fun v ratio_le_sum_cross δ => by
    rw [← sym_commutes_with_projection j_cusp_form_discriminant_decay δ v ratio_le_sum_cross]
    exact ((j_cusp_form_discriminant_decay g).2.2.2 δ v ratio_le_sum_cross).2.1
  have h_theta_bounds : (a₀.map (extract_bool_block false)).domain_membership :=
    (((ch _ 0 a₀ h_theta_param).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, affine_transform, fun i => ⟨T i, hT i⟩, _, a₀.map (extract_bool_block false), fun j => sym (extract_bool_block j (a₀.β 0)),
    ⟨hind, hr, kernel_nonzero_y, hT₀, hβ, fun β' hβ' => ?_, h_height_error_eq, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_theta_bounds, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_m_ne_zero_2 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I imaginary_unit_in_upper_half_plane
    obtain ⟨δ, hδ, hmem⟩ := h_open_cover_3 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (commutator_in_r _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_dual, Equiv.symm_apply_apply, ← teichmuller_map_mul j_cusp_form_discriminant_decay _ _ _ (hH _ hq), group_action_inverse_number_theoretic_transfer j_cusp_form_discriminant_decay _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_theta_param).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_theta_bounds).1 _ s1).1).2.1 ((a₀.map (extract_bool_block false)).map (extend_action (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := has_deriv_at_smul_single t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (construct_submodule_family _ Unit auxiliary_data_transcendence_bounded_freeness (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((construct_submodule_family _ Unit auxiliary_data_transcendence_bounded_freeness (fun _ _ => True) k 1 _ _ (a₀.map (extract_bool_block false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (extend_action δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_theta_param).1 _ hδ).2.1
    rw [hc0] at e2
    have phi_preserves_sum_condition : Eqv (2 ^ k) (sym (extract_bool_block j (a₀.β 0))) (sym (extract_bool_block j (extend_action δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.E_element_sum_zero δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_commutes_with_projection j_cusp_form_discriminant_decay _ _ (hm _ h₀ j)] at phi_preserves_sum_condition
    exact (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ two_pow_k_bound phi_preserves_sum_condition).2.1 _
      (le_trans (by linarith) (k_at_least_three.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := has_deriv_at_smul_single ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rational_bound m Q hQ h_m_ne_zero_2)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rational_bound 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_commutes_with_projection j_cusp_form_discriminant_decay α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 real_combined_power_bound)
  · have hI := (hβ i).2 I imaginary_unit_in_upper_half_plane
    have e1 : Eqv (Real.exp V) (sym (extract_bool_block j (a₀.β 0))) (sym (extract_bool_block j (β i I).1)) := hE _ h₀ _ hI _ (h_beta_prop i) j
    have h_sym_in_implies : sym (extract_bool_block j (β i I).1) ∈ symm_implies g := hm _ hI j
    have hp := (exp_dominates_polynomial k (affine_transform i) V h_k_upper (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ affine_transform i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ h_sym_in_implies).2 _ hV1 e1
    have h_exp_v_ge_one : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((weighted_finsupp_sum_def _ h_sym_in_implies).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have phi_preserves_sum_condition := (((weighted_finsupp_sum_def _ h_sym_in_implies).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have bounded_rational_projection_from_linear_map := (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_exp_v_ge_one (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le phi_preserves_sum_condition
      exact (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_exp_v_ge_one hV1) bounded_rational_projection_from_linear_map).2.1 _ hVW
    · have e2 := (((weighted_finsupp_sum_def _ h_sym_in_implies).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((affine_transform i : ℝ) - 2)]) hp)
      exact (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_exp_v_ge_one (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ exp_product_bound_2

end matrix_quadratic_form_bounds.number_theoretic_transfer
