import Proofs.rational_height_bound_2
import Proofs.growth_bound_inequalities

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.row_height_bound_property

open diophantine_approximation_height_bounds Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (var_selector)
open Fintype (card)

theorem h_vanishes_on_U {G G' : ℕ → ℕ} (hS : matrix_det_block_formula) (hP : adelic_transcendence_setup.modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (hL : Lift G G') (h_intro_107 : has_nat_size.entropy_admissibility G)
    (hV : evaluation_at_maximal_ideal G) (hC : field_derivative_bound G) (X : reduction_problem_data) (A : derivation_structure_height_conjecture_bundle X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.valuation_compatibility_state_machine_expansion g (G' g) J) (hΦ : X.fiber_data_structure g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      weighted_norm_adelic_transcendence_setup w (t * X.row A.shift_deriv f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have log_height_upper_bound_height_bounds_and_monotonicity : field_extension_data g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := log_height_upper_bound_height_bounds_and_monotonicity.indep
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := log_height_upper_bound_height_bounds_and_monotonicity.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have h_extra_48 := h_intro_107.1
  have h_intro_var_49 := h_intro_107.2.1
  have h_theta_transform := h_intro_107.2.2.2.2.2.2.2.1
  have h_etale_chart_2 : X.D = fun a => A.shift_deriv (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, bounded_dependence_with_constant (g + 2) X.y f := fun f hf => valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, bounded_dependence_with_constant (g + 2) X.y (X.c (X.j i)) := fun i =>
    valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (weighted_family.integral_dependence_transfer.singleton_element X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, bounded_dependence_with_constant (g + 2) X.y (build_frame X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => bounded_dependence_with_constant (g + 2) X.y (build_frame X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, extend_matroid_at_updated_position]
        exact hΦs f hf
      · rw [extend_matroid_at_other_position h]
        exact hcs i
    · rw [extend_matroid_at_appended_position]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have card_bound_10 : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have reduction_coordinate_height_dichotomy : g₁ ≤ G^[6] g := by
    rw [hg₁, card_bound_10]
    exact growth_bound_arithmetic_inequality hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.le_iterate_self 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.iterate_bound_apply_g reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : G (G g₁) ≤ G^[8] g := hG.iterate_bound_apply_g h7
  have h_iterate_bound_27 : g₁ < G g₁ := hG.lower_tail_sup g₁
  have h_iso : G g₁ < G (G g₁) := hG.lower_tail_sup (G g₁)
  have h_sum_bound_25 : X.valuation_compatibility_state_machine_expansion (G g₁) (G (G g₁)) J :=
    valuation_algebraic_properties_and_monotonicity.reduction_problem_data.mono_exponent_x X hR (by omega) (hL.le z_sub_x_ne_zero (by norm_num))
  have h_apply_23 := (hV X (G g₁) J).2 h_sum_bound_25
  have hmem : ∀ x, bounded_dependence_with_constant (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    h_sum_bound_25.2.2.2 x (valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone hx h_iso.le)
  have bound_monotone_exponent : ∀ x, bounded_dependence_with_constant (G (G (G (g + 2)))) X.y x → bounded_dependence_with_constant (G g₁) X.y x := fun x hx =>
    valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone hx (by omega)
  have h_two_pow_bound : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.lower_tail_sup _).le
  have h_p_divides : ∀ r {x : X.K}, bounded_dependence_with_constant (g + 2) X.y x → A.shift_deriv r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (bound_monotone_exponent _ (valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (single_element_growth_bound A h_extra_48 h_theta_transform hy hms r hx) h_two_pow_bound))
  have ratio_in_set : ∀ a {x : X.K}, bounded_dependence_with_constant (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact h_p_divides _ hx
  let B := {p : (Fin X.s → Φ) × Φ // wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => build_frame X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, bounded_dependence_with_constant g₁ X.y (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (u p)) := fun p =>
    valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (multi_element_growth_bound A hG h_extra_48 h_theta_transform h_intro_var_49 hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, h_card_avoidance, h_subset, h_cover_19, hz⟩ := hC g₁ X.totranscendence_data_diophantine_approximation_framework_2 (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (valuation_algebraic_properties_and_monotonicity.reduction_problem_data.size_monotone_inductive_step_arithmetic X hR.1 (by omega)) X.K A.top_fg (RingHom.id X.K) (X.m + X.s) A.shift_deriv X.T rfl B u
    (by omega) (fun p i => valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hz ℚ X.z fun f hf => hmem f (h_card_avoidance.2 f hf)
  have complex_sign_to_zmod2 : ∀ x, bounded_dependence_with_constant (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (h_apply_23 x hx).1 h0
  have norm_inv_two_complex_le_one : ∀ i, bounded_dependence_with_constant (G g₁) X.y (X.c (X.j i)) := fun i => bound_monotone_exponent _ (valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (hcs i) h3g)
  have h_s_c_ne_zero : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => complex_sign_to_zmod2 _ (norm_inv_two_complex_le_one i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(valuation_algebraic_properties_and_monotonicity.val_inverse X.z X.isLocal (hmem _ (norm_inv_two_complex_le_one i)) (h_s_c_ne_zero i)).2]
    exact inv_ne_zero (h_s_c_ne_zero i)
  obtain ⟨derivation_sum_orthogonality, h_divides⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨is_clearable_by_scaling, h_clearable_product⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have h_eval_ne_zero_15 : derivation_sum_orthogonality ≠ 0 := by
    rw [h_divides]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have scaling_nonzero : is_clearable_by_scaling ≠ 0 := by
    rw [h_clearable_product]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, t_def⟩ : ∃ x : ℚ, x = X.z.val ψ * derivation_sum_orthogonality * is_clearable_by_scaling := ⟨_, rfl⟩
  have one_le_pow_bound : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.lower_tail_sup g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast one_le_pow_bound
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have quotient_nonneg : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have h_extra_19 : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have height_sum_bound_4 : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => h_extra_19 c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) quotient_nonneg
  have h_encard_le_card : S.card ≤ G g₁ := (Finset.card_le_card h_cover_19).trans h_card_avoidance.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((h_apply_23 a (h_card_avoidance.2 a (h_cover_19 haS))).2.2 (h_subset a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_encard_le_card)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) quotient_nonneg)))
  have iterate_lower_bound_2 : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.iterate_growth_bound_growing_function_iteration_bounds 8 g)
  have h_intro_59 : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have h_weight_4 := hG.up h7 (show 7 ≤ 8 by norm_num)
    have bilinear_vanishing_main_implication := hG.entropy_subadditive h_weight_4 z_sub_x_ne_zero
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := hG.entropy_subadditive bilinear_vanishing_main_implication (hG.up iterate_lower_bound_2 (show 8 ≤ 8 + 1 by norm_num))
    have h_block_one := hG.c_plus_8_le_C (hG.up h_weight_4 (show 8 ≤ 8 + 1 + 1 by norm_num)) frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    have h_off_diag_zero_2 := hG.entropy_subadditive (hG.up iterate_lower_bound_2 (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) h_block_one
    exact hL.le h_off_diag_zero_2 (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast h_intro_59
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    real_power_inequality_bound (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [t_def]; exact mul_ne_zero (mul_ne_zero hψ h_eval_ne_zero_15) scaling_nonzero, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨injective_derivative_criterion, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ injective_derivative_criterion := ⟨_, rfl⟩
  have hIs : ∀ b, bounded_dependence_with_constant (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (injective_derivative_criterion b).2
  have h_index_set_def : X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I) = (d_matrix_from_index X I).det := z_val_of_w_equals_d_matrix_det fun a b => ratio_in_set a (hIs b)
  have valuation_subring_integral_2 : X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T) ≠ 0 := by
    refine complex_sign_to_zmod2 _ ?_ (d_resultant_nonzero_when_T_nonzero fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [h_etale_chart_2]
    exact bound_monotone_exponent _ (multi_element_growth_bound A hG h_extra_48 h_theta_transform h_intro_var_49 hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have j_squared_eq_neg_one : X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I) ≠ 0 := by
    intro h0
    have h1 : weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T)) ≤ weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T)) := by
      rw [← hP.1]
      exact (var_selector w).pos valuation_subring_integral_2
    have h3 : weighted_norm_adelic_transcendence_setup w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have det_bound_divisibility : IsUnit (d_matrix_from_index X I).det := isUnit_iff_ne_zero.2 (by rw [← h_index_set_def]; exact j_squared_eq_neg_one)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.shift_deriv (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, c_zero⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (d_matrix_from_index X I)⁻¹) := ⟨_, rfl⟩
  have frame_derivative_formula : c₀ ᵥ* d_matrix_from_index X I = -rk := by
    rw [c_zero, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ det_bound_divisibility, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.shift_deriv (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun frame_derivative_formula b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, d_matrix_from_index, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨second_order_difference, h_second_order_diff_eq⟩ : ∃ x : ℚ, x = X.row A.shift_deriv f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have exp_nilpotent_intertiner : t * X.row A.shift_deriv f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * second_order_difference := by
    rw [h_second_order_diff_eq, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [exp_nilpotent_intertiner, ← hP.1]
  have h_bounded_dependence_2 : ∀ i, bounded_dependence_with_constant (g + 2) X.y (build_frame X k f I i) := by
    rw [hI]
    exact hfr f hf injective_derivative_criterion
  have h_fderiv_dot : X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f I)) = derivation_sum_orthogonality * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I) * second_order_difference := by
    rw [z_val_of_w_equals_adjacency_matrix_det A fun r i => h_p_divides r (h_bounded_dependence_2 i), det_factorization_with_row_expansion A hS k f I c₀ hc₀, h_index_set_def, ← h_second_order_diff_eq, ← h_divides]
  have hpos : 0 < var_selector w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) := (var_selector w).pos j_squared_eq_neg_one
  by_cases hB0 : wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f I) = 0
  · have h0 : second_order_difference = 0 := by
      rw [hB0, valuation_algebraic_properties_and_monotonicity.valuation_zero_at_zero_valuation_residue_field_approximation] at h_fderiv_dot
      rcases mul_eq_zero.1 h_fderiv_dot.symm with h | h
      · exact absurd h (mul_ne_zero h_eval_ne_zero_15 j_squared_eq_neg_one)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact low_rank_decomp_key_ineq _ w
  have hBI : wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f (Subtype.val ∘ injective_derivative_criterion)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(injective_derivative_criterion, ⟨f, hf⟩), hBI⟩
  obtain ⟨complement_wrt_subalgebra_sup, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val a)) := ⟨_, rfl⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ complement_wrt_subalgebra_sup := by
    rw [hmw]
    exact house_one_le_one_house_function_and_theta_polynomials S
  have ha : ∀ a ∈ S, var_selector w (X.z.val a) ≤ complement_wrt_subalgebra_sup := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (house_one_le_one_house_function_and_theta_polynomials _))
  obtain ⟨e, he0, hinf, hnon⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (var_selector w) complement_wrt_subalgebra_sup hm1 ha p
  have e_prime_pos : X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (build_frame X k f (Subtype.val ∘ injective_derivative_criterion) ∘ e)) ≠ 0 := he0
  have h_main_16 : var_selector w (X.z.val ψ * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f (Subtype.val ∘ injective_derivative_criterion)))) ≤
      G g₁ * complement_wrt_subalgebra_sup * var_selector w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (build_frame X k f (Subtype.val ∘ injective_derivative_criterion) ∘ e))) := hinf
  have h_prod_bounded : IsNonarchimedean (var_selector w) →
      var_selector w (X.z.val ψ * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f (Subtype.val ∘ injective_derivative_criterion)))) ≤
        complement_wrt_subalgebra_sup * var_selector w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (build_frame X k f (Subtype.val ∘ injective_derivative_criterion) ∘ e))) := hnon
  rw [← hI] at e_prime_pos h_main_16 h_prod_bounded
  have hcol : ∀ b, ∃ q : Φ, build_frame X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, build_frame X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨injective_derivative_criterion b', by rw [extend_matroid_at_appended_position, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, extend_matroid_at_updated_position k f I⟩
    · refine (e_prime_pos ?_).elim
      rw [d_resultant_vanishes_on_column_j A (build_frame X k f I ∘ e) b i (by rw [Function.comp_apply, hi, extend_matroid_at_other_position hik]),
        valuation_algebraic_properties_and_monotonicity.valuation_zero_at_zero_valuation_residue_field_approximation]
  choose I' hI' using hcol
  have hcomp : build_frame X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : var_selector w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (build_frame X k f I ∘ e))) ≤ var_selector w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have fiber_product_construction : t * second_order_difference * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I) =
      is_clearable_by_scaling * (X.z.val ψ * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f I))) := by
    rw [h_fderiv_dot, t_def]
    ring
  have hA : var_selector w (t * second_order_difference) * var_selector w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) =
      var_selector w is_clearable_by_scaling * var_selector w (X.z.val ψ * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f I))) := by
    rw [← map_mul, ← map_mul, fiber_product_construction]
  have H_product_rule : var_selector w is_clearable_by_scaling * complement_wrt_subalgebra_sup ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [h_clearable_product, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((var_selector w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact denominator_bound_inequality w (X.z.val a)
  have hm0 : 0 ≤ complement_wrt_subalgebra_sup := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : var_selector none (t * second_order_difference) * var_selector none (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) ≤
        G g₁ * (var_selector none is_clearable_by_scaling * complement_wrt_subalgebra_sup) * var_selector none (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) := by
      rw [hA]
      calc var_selector none is_clearable_by_scaling * var_selector none (X.z.val ψ * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f I)))
          ≤ var_selector none is_clearable_by_scaling * (G g₁ * complement_wrt_subalgebra_sup * var_selector none (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I))) :=
            mul_le_mul_of_nonneg_left (h_main_16.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((var_selector none).nonneg _)
        _ = G g₁ * (var_selector none is_clearable_by_scaling * complement_wrt_subalgebra_sup) * var_selector none (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) := by ring
    calc var_selector none (t * second_order_difference) ≤ G g₁ * (var_selector none is_clearable_by_scaling * complement_wrt_subalgebra_sup) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left H_product_rule (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [bound_product_equals_bound_sum]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : var_selector (some q) (t * second_order_difference) * var_selector (some q) (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) ≤
        var_selector (some q) is_clearable_by_scaling * complement_wrt_subalgebra_sup * var_selector (some q) (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) := by
      rw [hA]
      calc var_selector (some q) is_clearable_by_scaling * var_selector (some q) (X.z.val ψ * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (⇑A.shift_deriv) (build_frame X k f I)))
          ≤ var_selector (some q) is_clearable_by_scaling * (complement_wrt_subalgebra_sup * var_selector (some q) (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I))) :=
            mul_le_mul_of_nonneg_left ((h_prod_bounded (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((var_selector (some q)).nonneg _)
        _ = var_selector (some q) is_clearable_by_scaling * complement_wrt_subalgebra_sup * var_selector (some q) (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D I)) := by ring
    calc var_selector (some q) (t * second_order_difference) ≤ var_selector (some q) is_clearable_by_scaling * complement_wrt_subalgebra_sup := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := H_product_rule
      _ = bound (J / (g + 1)) (some q) := by rw [bound_product_equals_bound_sum]; rfl

end bounded_height_framework.height_conjecture_bundle.row_height_bound_property
