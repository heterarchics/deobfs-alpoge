module
public import Proofs.nonvanishing_height_scheme
public import Proofs.gaussian_theta_height_2
public import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module simultaneous_vanishing_lift

namespace degree_height_monotonicity

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {s s' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent s P) (hs : s ≤ s') :
    main_estimates_and_descent s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem ideal_degree_bound_monotone {σ : Type} {s s' : ℕ} {I : Ideal (MvPolynomial σ ℤ)} (h : bounded_integral_presentation.mv_poly_approximation_relation s I)
    (hs : s ≤ s') : bounded_integral_presentation.mv_poly_approximation_relation s' I := by
  obtain ⟨f, hf, h_deformation⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < s
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, poly_degree_monotone_algebraic_independence_bounding (hf _).2 hs⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [main_estimates_and_descent]⟩
  · obtain ⟨a, ha⟩ := h_deformation F hF
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hs
    have hsub : Ideal.span (Set.range f) ≤
        Ideal.span (Set.range fun j : Fin s' => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le j.2 hs⟩, by simp [j.2]⟩
    refine ⟨a, ?_⟩
    rw [hk, mul_pow, mul_comm, ← smul_smul]
    exact nsmul_mem (hsub ha) _

private theorem monotone_in_L {𝒞 : Cone} {g : ℕ} {𝓗 : cone_polynomial_data 𝒞 g} {s s' : ℕ} (h : 𝓗.conditions s) (hs : s ≤ s') :
    𝓗.conditions s' where
  lattice_bounds_conjunction := h.lattice_bounds_conjunction.trans hs
  triple_from_pair := ⟨fun f => poly_degree_monotone_algebraic_independence_bounding (h.triple_from_pair.1 f) hs, fun E => poly_degree_monotone_algebraic_independence_bounding (h.triple_from_pair.2.1 E) hs,
    fun a e e' c => poly_degree_monotone_algebraic_independence_bounding (h.triple_from_pair.2.2.1 a e e' c) hs, fun α => poly_degree_monotone_algebraic_independence_bounding (h.triple_from_pair.2.2.2 α) hs⟩
  generated := ideal_degree_bound_monotone h.generated hs
  integral y := by
    obtain ⟨q, hq, hb, hI⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hs, fun k => poly_degree_monotone_algebraic_independence_bounding (hb.2 k) hs⟩, hI⟩

private theorem cone_height_param_monotone {𝒞 : Cone} {g : ℕ} {𝓗 : cone_polynomial_data 𝒞 g} {N s s' : ℕ} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {y : 𝒞.θ → L} {x : 𝒞.θ ⊕ 𝒞.η → L'} {a₀ : 𝒞.θ}
    {E₀ : Fin g → 𝓗.E} (h : 𝓗.good_function_structure_probabilistic_independence_bounds N s y x a₀ E₀) (hs : s ≤ s') : 𝓗.good_function_structure_probabilistic_independence_bounds N s' y x a₀ E₀ := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hr : (s : ℝ) * finrank ℚ L' ≤ s' * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
  have hy : 0 ≤ Real.log |(discr L : ℝ)| + logHeight y + 1 := by
    have := log_discriminant_nonneg_height_bound_system L
    have := logHeight_nonneg y
    linarith
  exact ⟨h.degree.trans hs, h.base, h.one, h.isOpen, h.ne_zero, h.injective, h.frames.trans (by linarith),
    h.vanishing_gradient_submodule.trans (by linarith), fun D hD Ψ hΨ hh => le_trans (by linarith) (h.positive D hD Ψ hΨ hh),
    h.elliptic_curve_set.trans (by linarith), h.discriminant.trans (mul_le_mul_of_nonneg_right hs' hy)⟩

private theorem tower_bound_iterated {G : ℕ → ℕ} (hG : V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {g n M d s : ℕ} (hs : s ≤ G (g + M + G (g + M))) :
    G (G (s + aux_bound_g_n g n + d) + G s + n) ≤ G^[11] (g + n + M + d) := by
  have hB : g + n + M + d + 2 ≤ G^[1] (g + n + M + d) := by
    rw [Function.iterate_one]; exact hG.g_lower_bound_linear _
  have h0 : g + M ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hd : d ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hn : n ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hg1 : g + 1 ≤ G^[1] (g + n + M + d) := by omega
  have hn1 : n + 1 ≤ G^[1] (g + n + M + d) := by omega
  have h1 : G (g + M) ≤ G^[1] (g + n + M + d) := hG.apply_G_le_next_iterate h0
  have h2 : g + M + G (g + M) ≤ G^[2] (g + n + M + d) := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h0 (by norm_num)) h1
  have h3 : s ≤ G^[3] (g + n + M + d) := hs.trans (hG.apply_G_le_next_iterate h2)
  have lam_ge_hundred : 100 ≤ G^[3] (g + n + M + d) := hG.up ((by norm_num : 100 ≤ 1000).trans (hG.thousand_le_double_iterate _)) (by norm_num)
  have hsq : (g + 1) ^ 2 ≤ G^[3] (g + n + M + d) := by
    rw [sq]; exact hG.dual_scalar_mul_le (i := 2) (hG.up hg1 (by norm_num)) (hG.up hg1 (by norm_num))
  have h4 : 100 * (g + 1) ^ 2 ≤ G^[4] (g + n + M + d) := hG.dual_scalar_mul_le (i := 3) lam_ge_hundred hsq
  have hN : aux_bound_g_n g n ≤ G^[5] (g + n + M + d) := hG.dual_scalar_mul_le (i := 4) h4 (hG.up hn1 (by norm_num))
  have reduction_coordinate_height_dichotomy : s + aux_bound_g_n g n ≤ G^[6] (g + n + M + d) := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 5) (hG.up h3 (by norm_num)) hN
  have h7 : s + aux_bound_g_n g n + d ≤ G^[7] (g + n + M + d) := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 6) reduction_coordinate_height_dichotomy (hG.up hd (by norm_num))
  have z_sub_x_ne_zero : G (s + aux_bound_g_n g n + d) ≤ G^[8] (g + n + M + d) := hG.apply_G_le_next_iterate h7
  have h_a4_ne_zero : G s ≤ G^[4] (g + n + M + d) := hG.apply_G_le_next_iterate h3
  have h_sub_ne_zero : G (s + aux_bound_g_n g n + d) + G s ≤ G^[9] (g + n + M + d) := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 8) z_sub_x_ne_zero (hG.up h_a4_ne_zero (by norm_num))
  have eval_sum_result : G (s + aux_bound_g_n g n + d) + G s + n ≤ G^[10] (g + n + M + d) :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 9) h_sub_ne_zero (hG.up hn (by norm_num))
  exact hG.apply_G_le_next_iterate eval_sum_result

private theorem prime_at_least_two (hL : commutativity_under_representation_2) {M₁ : ℕ → ℕ} {M₂ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G)
    (hC : modulus_growth_condition_admissible_structure_main_existence G M₁) (hR : existence_of_special_root G) (hS : property_holds_admissible_structure_main_existence_2 G) (bounded_degree : bounded_degree_existence_admissible_structure_main_existence G)
    (hP : number_field_extension_property_admissible_structure_main_existence M₂ G) (hA : diophantine_approximation_main_6 G) {g n M : ℕ} (hg : 2 ≤ g) (hM : 0 < M)
    (hdvd : M₁ g * M₂ g (aux_bound_g_n g n) ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : derivation_rank_kernel_structure g M → L}
    (hy : proportional_to_embedding i (theta_series_zero_linear_term M τ) y) :
    2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
      (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
  have hD := log_discriminant_nonneg_height_bound_system L
  have hK : (0 : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    have : (0 : ℝ) ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  set y₁ : derivation_rank_kernel_structure g M → L := (y c₀)⁻¹ • y with hy₁
  have hh₁ : logHeight y₁ = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hc₀)
  have hp₁ : proportional_to_embedding i (theta_series_zero_linear_term M τ) y₁ := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ * i (y c₀), funext fun c => ?_⟩
    rw [hκ]
    simp only [hy₁, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [mul_assoc, mul_inv_cancel_left₀ ((map_ne_zero i).mpr hc₀)]
  have house_one_le_one_house_function_and_theta_polynomials : y₁ c₀ = 1 := by simp [hy₁, hc₀]
  have hM₁ : M₁ g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hM₂ : M₂ g (aux_bound_g_n g n) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨h_pos_zero_two, hcone⟩ := (hC g hg).2 M hM hM₁
  obtain ⟨s, hs₀, hsle, T, hT⟩ := hcone (G (g + M))
  obtain ⟨R, h_intro_31⟩ := hR g M hM (dvd_trans (by norm_num) h_pos_zero_two.2.2.1)
  have hRs : weighted_homogeneous_identity s R := fun a e e' =>
    ⟨fun c => ⟨poly_degree_monotone_algebraic_independence_bounding ((h_intro_31 a e e').1 c).1 hs₀, ((h_intro_31 a e e').1 c).2⟩, (h_intro_31 a e e').2⟩
  obtain ⟨f, -, -, -, hα⟩ := hT.mk_coordinate_ring_data
  choose height_pair_of_number_field_element U hU using fun α => (hα α).2
  have hUs : ∀ α, main_estimates_and_descent s (U α) ∧ ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • U α := fun α =>
    ⟨(hU α).2.2.1, height_pair_of_number_field_element α, (hU α).1.choose, (hU α).1.choose_spec, (hU α).2.1⟩
  have h_intro_76 : (construct_cone_data T R U).conditions (G s) := hS g M s T R U h_pos_zero_two hT hRs hUs
  have h_l_zero_2 : (construct_cone_data T R U).entropy_admissibility := hL g M s T R U h_pos_zero_two hT hRs hUs
  obtain ⟨b, hb, hcol⟩ := bounded_degree g M s T R U h_pos_zero_two hT hRs hUs
  obtain ⟨L', _, _, _, x, E₀, cone_satisfaction_2⟩ := hP g M s T R U h_pos_zero_two hT hRs hUs (aux_bound_g_n g n) hM₂ τ hτ L i y₁
    (T.theta_equiv.symm c₀) hp₁ (by simpa using house_one_le_one_house_function_and_theta_polynomials)
  have h_cone_matrix : (construct_cone_data T R U).matrix_data_bundle b (G (s + aux_bound_g_n g n + finrank ℚ L) + G s + n) := by
    intro p _ hp
    exact hcol p (by omega)
  have hbelow := hA _ g n b T.cone (construct_cone_data T R U) L L' (y₁ ∘ T.theta_equiv) x (T.theta_equiv.symm c₀) E₀
    (monotone_in_L h_intro_76 (by omega)) h_l_zero_2 (by omega) h_cone_matrix (cone_height_param_monotone cone_satisfaction_2 (by omega))
  beta_reduce at hbelow
  unfold equiv_structure at hbelow
  rw [logHeight_comp_equiv, hh₁] at hbelow
  have hc : (G (G (s + aux_bound_g_n g n + finrank ℚ L) + G s + n) : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
    exact_mod_cast tower_bound_iterated hG hsle
  linarith

end degree_height_monotonicity

open degree_height_monotonicity in
public theorem main_height_bound_public : degree_height_monotonicity := by
  intro hdiag hL M₁ M₂ G G' hGG' hM₂ hC hR hS bounded_degree hP hA g n
  have hG := hGG'.1
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have hpos : 0 < M₁ 2 * M₂ 2 (aux_bound_g_n 2 n) := Nat.mul_pos (hC 2 le_rfl).1 (hM₂ 2 (aux_bound_g_n 2 n) le_rfl)
    interval_cases g
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have hD := log_discriminant_nonneg_height_bound_system L
      have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
      have : (0 : ℝ) ≤ (G' (0 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      linarith
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      change M₁ 2 * M₂ 2 (aux_bound_g_n 2 n) ∣ M at hdvd
      have hD := log_discriminant_nonneg_height_bound_system L
      have he : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by positivity
      have hK0 : (0 : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        push_cast
        linarith
      obtain ⟨hs, H_product_rule⟩ := hdiag M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : derivation_rank_kernel_structure 2 M → L :=
        (fun q : derivation_rank_kernel_structure 1 M × derivation_rank_kernel_structure 1 M => y q.1 * y q.2) ∘ frame_split_equiv M with hY
      have hY' : proportional_to_embedding i (theta_series_zero_linear_term M (embed_1x1_to_2x2 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [H_product_rule c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := prime_at_least_two hL hG hC hR hS bounded_degree hP hA le_rfl hM hdvd hs hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have h1 : 2 + n + M + finrank ℚ L ≤ G^[1] (1 + n + M + finrank ℚ L) := by
        rw [Function.iterate_one]
        have := hG.g_lower_bound_linear (1 + n + M + finrank ℚ L)
        omega
      have hc : (G^[11] (2 + n + M + finrank ℚ L) : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := by
        exact_mod_cast hGG'.le (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 11 h1) (by norm_num)
      have hk : (((2 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      have hk' : (((1 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| / 2 + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      rw [hk] at hb
      rw [hk']
      have h0 := logHeight_nonneg y
      linarith
  · simp only [max_eq_left hg]
    refine ⟨Nat.mul_pos (hC g hg).1 (hM₂ g _ hg), fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
    have hb := prime_at_least_two hL hG hC hR hS bounded_degree hP hA hg hM hdvd hτ hy
    have hc : ((G^[11] (g + n + M + finrank ℚ L) : ℕ) : ℝ) ≤ (G' (g + n + M + finrank ℚ L) : ℕ) := by
      exact_mod_cast hGG'.le le_rfl (by norm_num)
    linarith

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
