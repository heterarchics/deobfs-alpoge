import Proofs.bilinear_form_matrix
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem le_exp_lie_algebra_norm_bounds (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem two_pow_n_le_exp_n_algebraic_number_theory_minkowski (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k

theorem exp_dominates_polynomial_times_exp (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ, ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_w_nonneg : 0 ≤ W := by positivity
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power (W + 2 * M + 1) 1
  refine ⟨c, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ one_point_weighted_sum_probabilistic_independence_bounds (Nat.succ_ne_zero _)
  have reduction_coordinate_height_dichotomy : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (reduction_coordinate_height_dichotomy.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]

theorem evaluation_represents_element : lie_implies_decomposition := by
  intro delta_eq_difference choice_cp_log_q_bound lie_algebra_decomp equiv_preserves_unit_coordinate ch sum_bounded_by_next_growth prop paired_weight_bracket_h_e_op_o main_hypothesis_set_3_holds main_hypothesis_set_four_conjunction g c₀
  obtain ⟨C, hC, hE⟩ := equiv_preserves_unit_coordinate g
  obtain ⟨C₃, -, hT⟩ := sum_bounded_by_next_growth g
  obtain ⟨cF, hF⟩ := paired_weight_bracket_h_e_op_o g
  obtain ⟨c₁, h₁⟩ := main_hypothesis_set_3_holds g c₀
  obtain ⟨c₂, h₂⟩ := main_hypothesis_set_four_conjunction g
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exp_dominates_polynomial_times_exp ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, ?_⟩
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨map_eq_target, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, boolean_component_weight, cubic_diophantine_bound_for_helper_fn⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb map_eq_target
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, obtain_result, 𝔥, N, h_intro_96, hpr, hN⟩ := cubic_diophantine_bound_for_helper_fn t₁ ht₁
  have F := D.height_bind_le
  obtain ⟨h_theta_param, hc0, -, h_tau0_nonneg, h0⟩ := D.base
  rw [← hc0] at h0
  have h_regulator_bound := F.mem τ₀ h_tau0_nonneg false
  have hS := F.mem τ hτ false
  have top_divides_y0 : ∀ (t : triplet_structure g) (𝔩 : Lie g), unimodular_closure_property 𝔩 t → compatible_tau_lie 𝔩 t := fun t 𝔩 h => ((lie_algebra_decomp g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_intro_96, ⟨hpr.1, fun X => ⟨primrec_fst_of_tuple v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_commutator_mem : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have two_pow_k_bound : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (two_pow_n_le_exp_n_algebraic_number_theory_minkowski k').trans (Real.exp_le_exp.2 h_commutator_mem)
  have h_bound_ratio_2 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_z_nonneg : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have extension_defect : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have etale_lifting_3 : 2 ≤ B := extension_defect.trans (le_exp_lie_algebra_norm_bounds U)
  have teichmuller_lift_one_teichmuller_lift_aggregation : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have bound_iterated : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact le_exp_lie_algebra_norm_bounds C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have k_leq_R_bound : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact le_exp_lie_algebra_norm_bounds 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have card_le_two_pow_T : shift_le_out B v := bound_mono_real boolean_component_weight (Real.exp_le_exp.2 (by nlinarith))
  have left_kernel_of_one_minus_eps : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ symm_implies g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → shift_le_out B (cast_to_complex t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine bound_mono_real ((((hE _ h_regulator_bound).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ k_leq_R_bound)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 two_pow_k_bound (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, field_element_property_2⟩ := hF (int_to_real_matrix v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen etale_lifting_3 (fun γ hγ => by
      have h := (((hE _ h_regulator_bound).2.2.2 _ (F.mem _ (F.lift_matrix_invariance γ τ₀ h_tau0_nonneg) false)).2 _ teichmuller_lift_one_teichmuller_lift_aggregation (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨bound_mono_real h.1 bound_iterated, bound_mono_real h.2 bound_iterated⟩) card_le_two_pow_T τ hτ
    (left_kernel_of_one_minus_eps 0 (Nat.zero_le _) _ hS (by
      rw [obtain_result]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_theta_param (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (top_divides_y0 _ _ h_intro_96) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_theta_param).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : multiplicative_action_instance (ρ false γ).1 (τ false) ∈ symm_implies g := F.mem _ (F.lift_matrix_invariance γ τ hτ) false
      have hw : sym (extend_action (ρ false γ) (a.β t₁)) = multiplicative_action_instance (ρ false γ).1 (τ false) := by
        rw [extend_action, ← obtain_result, (delta_eq_difference g).1 _ hS']
      have hw' : extend_action (ρ false γ) (a.β t₁) ∈ transcendence_flatness_framework g := by
        change sym _ ∈ symm_implies g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_theta_param (hΦ p q) hst
        (fun w hw he => ((field_element_property_2 w hw).2 B B etale_lifting_3 (left_kernel_of_one_minus_eps k' le_rfl _ hw he)).1 (entrywise_bound_int_cast_iff.2 card_le_two_pow_T) p q)
        (fun z hz => by
          obtain ⟨integer_matrix_one, t, ht, total_scale, 𝔩, N', power_p_minus_one_in_closure, four_vector_interleave, -⟩ := cubic_diophantine_bound_for_helper_fn z hz
          have h1 := (hT 𝔩 _ N' v (top_divides_y0 _ _ power_p_minus_one_in_closure) four_vector_interleave).1
          have h2 := F.mem t ht false
          rw [total_scale] at h1 h2
          exact ⟨integer_matrix_one, by rw [(field_element_property_2 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((field_element_property_2 _ hw').2 B _ etale_lifting_3 (left_kernel_of_one_minus_eps k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_intro_96.1.2.1,
    ((choice_cp_log_q_bound g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (top_divides_y0 _ _ h_intro_96) hpr).2.2.2.1 _ (key τ' hτ'))⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
