import Proofs.shear_variance_parameters

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p)

private theorem bounds_on_structural_quantities_main_result_estimates [K : growth_parameters] {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] (h : valid_params_structure n a s)
    (reduction_coordinate_height_dichotomy : scale_param s ^ 6 ≤ sqrt_expression_nr n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ scale_param s ∧ 0 < sqrt_expression_nr n a s ∧ scale_param s * sqrt_expression_nr n a s ≤ 1 ∧ scale_param s ^ 6 ≤
        sqrt_expression_nr n a s * s.lam ∧
      galois_action_hom n a s * scale_param s = sqrt_expression_nr n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, hbe, -⟩ := h.ok
  unfold growth_parameters.T at hT
  have hm : (n : ℝ) ≤ K.m := schanuel_constants_2.bounded_by_m.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have box_set : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ scale_param s := by nlinarith
  have height_eq_one_when_in_ring : 1 ≤ scale_param s := by nlinarith
  have height_of_finite_family_nonneg : 0 < scale_param s := by linarith
  have hinv : (scale_param s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ height_eq_one_when_in_ring
  have he0 : 0 < sqrt_expression_nr n a s := by unfold sqrt_expression_nr scaled_lambda; positivity
  have he1 : sqrt_expression_nr n a s ≤ (scale_param s)⁻¹ := by
    unfold sqrt_expression_nr scaled_lambda
    simpa using pow_le_pow_of_le_one (by positivity) hinv
        (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : scale_param s * sqrt_expression_nr n a s ≤ 1 := by
    calc scale_param s * sqrt_expression_nr n a s ≤ scale_param s * (scale_param s)⁻¹ := mul_le_mul_of_nonneg_left he1 height_of_finite_family_nonneg.le
      _ = 1 := mul_inv_cancel₀ height_of_finite_family_nonneg.ne'
  have padic_val_bound : sqrt_expression_nr n a s ≤ 1 := he1.trans hinv
  have l_ne_one : 1 ≤ s.lam := (one_le_pow₀ height_eq_one_when_in_ring).trans implies_hecke_eigenvec_and_sl2_triple_3
  have eval_rename_sum_inr_eq_aeval_map : sqrt_expression_nr n a s ^ 3 ≤ sqrt_expression_nr n a s := by
    calc sqrt_expression_nr n a s ^ 3 = sqrt_expression_nr n a s * sqrt_expression_nr n a s ^ 2 := by ring
      _ ≤ sqrt_expression_nr n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le padic_val_bound) he0.le
      _ = sqrt_expression_nr n a s := mul_one _
  refine ⟨ht, he0, hte, reduction_coordinate_height_dichotomy.trans (mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map (by linarith)), ?_, l_ne_one, ?_⟩
  · unfold galois_action_hom; field_simp
  · exact (pow_le_pow_right₀ l_ne_one (by have := K.h_be_lower_bound; omega)).trans hbe

private theorem real_inequality_conjunction {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N)
    (he : 0 < ε)
    (hte : t * ε ≤ 1) (reduction_coordinate_height_dichotomy : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have height_eq_one_when_in_ring : 1 ≤ t := by nlinarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le height_eq_one_when_in_ring) hte
  have relation_implies_algebraicity_lie_lattice_entry_bounds : t ≤ t ^ 6 := le_self_pow₀ height_eq_one_when_in_ring (by norm_num)
  have h_last_bound : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) reduction_coordinate_height_dichotomy)
  have hlt : t ^ 6 ≤ l := reduction_coordinate_height_dichotomy.trans (by nlinarith)
  have l_ne_one : 1 ≤ l := height_eq_one_when_in_ring.trans (relation_implies_algebraicity_lie_lattice_entry_bounds.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact relation_implies_algebraicity_lie_lattice_entry_bounds.trans reduction_coordinate_height_dichotomy) height_of_finite_family_nonneg
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2
      (by nlinarith [mul_pos height_of_finite_family_nonneg he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq h_last_bound.le
  have h_ineq_3 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_t_tau_bound : t * τ ≤ t * (τ * t) := by nlinarith
  have h_rho_tau_bound : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ height_eq_one_when_in_ring
  have h_lower_bound_3 : 2 ≤ l * t ^ 2 := by nlinarith
  have rho_eq_s_on_G2 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
  have h_t_pow_bound_2 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have counting_function_upper_bound_choice_cardinality_bounds : 0 ≤ l ^ 5 := by positivity
  have schwarz_approx : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ counting_function_upper_bound_choice_cardinality_bounds
  have height_plus_one_le_two_pow_bit : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith,
      ?_, l_ne_one⟩
  · nlinarith [pow_le_pow_right₀ l_ne_one (show 5 ≤ 255 by norm_num),
        pow_le_pow_right₀ l_ne_one (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ h_last_bound]
    nlinarith

private theorem ratio_bounded_by_two [growth_parameters] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ scale_param s) :
    ((s.s_eq_lam / epsilon_bound_lo (inv_sq s) s.s_eq_lam : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : inv_sq s ≤ 1 := by unfold inv_sq; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have h_cc_nonzero : 0 ≤ inv_sq s := by unfold inv_sq; positivity
  have h_mem_cast : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((epsilon_bound_lo (inv_sq s) s.s_eq_lam : ℝ≥0) : ℝ) = s.lam * (1 - inv_sq s / 4) := by
    rw [epsilon_bound_lo, h_mem_cast, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, h_mem_cast, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem opaque_main_theorem_lattice_approximation_construction (h_base_point : index_bound_condition_lattice_approximation_construction) (h_param_constraints : base_parameter_bounds)
    (h_initial_approx : base_configuration_exists)
    (renaming_approx_bounds : box_extension_covering) (equivariant_height_hyp : equivariant_height_invariance) (h_error_bounds : truncation_and_sieve_error_bounds)
    (convolution_entropy_bounds : dense_step_one_cover)
    (h_approx_transfer : dense_step_one_cover_refined) (h_ladder_identity : diagonal_identity_lattice_approximation_construction) : base_level_property := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [equivalence_and_rationality_existence, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, reduction_coordinate_height_dichotomy, -, -, -, log_height_upper_bound_height_bounds_and_monotonicity, nonvanishing_log_representation⟩ := h_param_constraints hadm
  obtain ⟨ht, he0, hte, a6_ne_zero, hτ, l_ne_one, lattice_approx_bound⟩ := bounds_on_structural_quantities_main_result_estimates hadm reduction_coordinate_height_dichotomy
  have height_eq_one_when_in_ring : 1 ≤ scale_param s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ l_ne_one).trans lattice_approx_bound
  have hmono : Monotone fun k => (s.S_bound n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := log_height_upper_bound_height_bounds_and_monotonicity k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.S_bound n 10 k) : (0 : ℝ) ≤ _)]
  have h_last_bound : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(scale_param s * sqrt_expression_nr n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) h_last_bound
    refine ⟨fun _ _ => 0, fun _ g _ _ => smul_zero_eq_zero_indexed_family_kernel_2 g, almost_every_def.ramsey_of_always (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.zero_2 hA).mono (by positivity) (by positivity),
          almost_every_def.ramsey_of_always (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [proj_onto_special_set, katet_metric_space.proj_of_mem_eq_self ((special_set_nonempty_closed_probabilistic_independence_bounds_2 (X := (𝒮 p).W.M.F)).1.cone_is_star_convex special_set_nonempty_closed_probabilistic_independence_bounds_2.2)
          (fun g => smul_zero_eq_zero_indexed_family_kernel_2 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.fiber_map_x p.1 0) ((𝒮 p).map_2 ((fun _ => (0 : (𝒮 p).W.M.F)) (subgroup_map p.1 0 ∘ E)))
            = norm_from_origin (A.fiber_map_x p.1 (0 : A.M.F)) := by rw [dense_embedding_data.map_preserves_zero_core_morphism_isometry_2]; rfl
        _ = norm_from_origin (0 : A.M.F) := (map_preserves_lattice_configuration_box_element_3 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := h_initial_approx T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (class_with_size_at_least_two.size (k : pair_index_type_entropy_decomposition_determinant))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.s_eq_lam / epsilon_bound_lo (inv_sq s) s.s_eq_lam
  have hρ : (ρ : ℝ) ≤ 2 := ratio_bounded_by_two l_ne_one height_eq_one_when_in_ring
  obtain ⟨hN2, h_scaled_bound_5, ideal_power_membership_2, n_le_iterate, field_extension_transfer, n_def_eq, hR, hB, hti, -⟩ :=
    real_inequality_conjunction (N := n) ht (Nat.cast_nonneg _) he0 hte a6_ne_zero hτ hρ
  replace hti : s.sc_inv_lam_pow_c 1 ≤ sqrt_expression_nr n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.S_bound n 10 (2 * n + 50)
  have norm_inv_two_rat_le_one : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, local_data_structure_lattice_approximation_construction (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := h_base_point hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨independent_family_measure.reindex_is_local _, hx ▸ modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one i) _,
      (config_range_nonempty_closed _).1.smul ρ _ ((hst.fix p).mono (coordinate_projection_support.depends_on_subset (Finset.subset_insert _ _))),
          ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := log_height_upper_bound_height_bounds_and_monotonicity (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.S_bound n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) :=
          Real.log_nonneg (by exact_mod_cast (norm_inv_two_rat_le_one 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := norm_inv_two_rat_le_one i; exact_mod_cast (show 0 < size n s i by omega))
                (hmono (Nat.sub_le _ _))
        _ ≤ scale_param s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.entropy_entropy_decomposition_determinant.2.2
  choose Y hY using fun p => equivariant_height_hyp s.s_eq_lam (hsrc p)
  have size_pow_bound : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := log_height_upper_bound_height_bounds_and_monotonicity (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.S_bound n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.S_bound n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.S_bound n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have integrality_iff_real_cast : m * s.J ^ 5 ≤ size n s n := by
    have h1 := log_height_upper_bound_height_bounds_and_monotonicity (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.S_bound n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have cone_satisfaction : almost_every_def (2 * sqrt_expression_nr n a s) fun p => dist (A.fiber_map_x p.1 (ρ • u)) ((𝒮 p).map_2 (ρ • uo p)) ≤
      ρ * galois_action_hom n a s ∧
      approx_condition_B (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * galois_action_hom n a s)) ∧
      ge_pow_two (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (ρ • uo p) (fun E => s.s_eq_lam • (T.low p).G j E)
                  (2 * galois_action_hom n a s) :=
    (hst.good.ramsey_and hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, embed_extended_into_augmented, -, -⟩ := h_base_point hadm p
      have disjoint_not_mem : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.entropy_entropy_decomposition_determinant
        nlinarith
      obtain ⟨hP, hL⟩ := renaming_approx_bounds (T.low p) c hnum embed_extended_into_augmented size_pow_bound norm_inv_two_rat_le_one hst.mem hnI
          (hst.fix p) hab hpp integrality_iff_real_cast disjoint_not_mem i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [adelic_structure.proj_smul_x, dense_embedding_data.map_preserves_nnneg_smul, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨lift_exists, hlift⟩ := h_error_bounds (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans lattice_approx_bound)
    hsrc hY (cone_satisfaction.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * sqrt_expression_nr n a s + (2 * sqrt_expression_nr n a s + 3 * s.sc_inv_lam_pow_c 1) ≤ 9 * sqrt_expression_nr n a s := by linarith
  have prime_ideal_div_tools : 2 * sqrt_expression_nr n a s + 2 * s.sc_inv_lam_pow_c 1 ≤ 9 * sqrt_expression_nr n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (cone_satisfaction.ramsey_and lift_exists).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_,
      fun V hV h_decomp_component => ?_⟩
  · obtain ⟨hnum, embed_extended_into_augmented, -, -⟩ := h_base_point hadm p
    have low := h_approx_transfer hnum hj (hsrc p) (hY p) (modular_pair_constructions.equiv_smul_nonneg ((T.low p).good j).Z_equiv _)
      ((((T.low p).good j).G_le_W embed_extended_into_augmented).smul _) hlo
    have up := convolution_entropy_bounds hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans ideal_power_membership_2⟩
    have e := h_ladder_identity (T.high p) E' (independent_family_measure.indep_of_pair_snd h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans h_scaled_bound_5
  · obtain ⟨w, hw, hl⟩ := hlift V hV h_decomp_component
    exact ⟨w, hw.mono field_extension_transfer n_def_eq, hl.mono prime_ideal_div_tools n_le_iterate⟩

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda)

private theorem evaluation_at_zero_equals_G {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}
    {η l : ℝ}
    (L : step_finite_decomposition D η l) (j : ℕ) : zmod_truncate L 0 j = L.G j := by
  cases j <;> rfl

private theorem nonneg_on_zero_three {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ eval_option_pl_u η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem opaque_diagonal_level_construction (h_base_point : index_bound_condition_lattice_approximation_construction) (h_param_constraints : base_parameter_bounds)
    (bounded_antitone_word : dist_squared_norm_bounds) :
    diagonal_level_construction := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V implies_sieve_eventually hV
  have hs : bounded_height_framework.schanuel_constants_2.good_state_structure s := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.eventually_good_regime s adm.ok
  obtain ⟨witness_4, h_unit, -, unit, h_unit_component, obtain_component_4, -, -⟩ := h_param_constraints adm
  obtain ⟨y, eqv, of_target, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have left_kernel_of_one_minus_eps := hs.J
  have h_mem_cast := hs.s_eq_lam
  have hbase : 1 ≤ s.pair_def n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V implies_sieve_eventually fun ω => (hV ω).trans (by
    exact_mod_cast chain_of_boxes.weight_function_monotone_in_k hbase (by unfold ex; omega))
  have h_scaled_var_ge_one_2 : (1 : ℝ) ≤ scaled_variance_param n a s := by exact_mod_cast witness_4
  have hΘ : 1 ≤ power_param a s := by linarith
  have hε0 : 0 < sqrt_expression_nr n a s := hs.w_pos _
  have hinv : (scale_param s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have epsilon_minus_one_mem : sqrt_expression_nr n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : sqrt_expression_nr n a s ≤ √(scale_param s * sqrt_expression_nr n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have defect_pow_le : power_param a s ^ j ≤ power_param a s ^ n := pow_le_pow_right₀ hΘ hj
  have h_log_height_nonneg_3 : 0 ≤ power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s) := by positivity
  have defect_bound : power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s) * power_param a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right defect_pow_le (Real.sqrt_nonneg (scale_param s * sqrt_expression_nr n a s))
    nlinarith
  have h_e_eq_zero : 0 < scaled_lambda s a := hs.w_pos a
  have fourier_parity : scaled_lambda s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have jacobian_nondegenerate : scale_param s ^ a * scaled_lambda s a = 1 := by
    rw [bounded_height_framework.schanuel_constants_2.scaled_lambda, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : power_param a s * scaled_lambda s a ^ 2 = scale_param s ^ 2 := by
    calc power_param a s * scaled_lambda s a ^ 2 = scale_param s ^ 2 * (scale_param s ^ a * scaled_lambda s a) ^ 2 := by rw [power_param]; ring
      _ = scale_param s ^ 2 := by rw [jacobian_nondegenerate]; ring
  have hXE : power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s) * 10000 ≤ scaled_lambda s a ^ 2 := by
    have : power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s) * scale_param s ^ 2 ≤ scaled_lambda s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have epsilon_in_span : power_param a s ^ j * sqrt_expression_nr n a s ≤ power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have implies_hecke_eigenvec_and_sl2_triple_3 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h_applied : 100 ≤ scaled_lambda s a * s.lam := by
    have := adm.ok.power_le_lambda implies_hecke_eigenvec_and_sl2_triple_3
    rw [pow_succ] at this
    nlinarith
  have defect_term_le_lam : power_param a s ^ j ≤ s.lam := by
    rw [power_param, ← pow_mul]
    refine adm.ok.power_le_lambda ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : divisibility_constraints_full 10 s.J, (pairwise_approximate_independence (power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s) * s.lam)
      (fun E => s.s_eq_lam • (T.low p).G j E) (y p) ∧
      (pairwise_approximate_independence (power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s) * s.lam) (y p) fun E =>
          s.s_eq_lam • zmod_truncate (T.high p) (j - j) j E) ∧
      ∀ E, uniform_random_variable E → norm_from_origin (proj_onto_special_set (y p E)) ≤ 2 * (power_param a s ^ j * sqrt_expression_nr n a s * s.lam)) →
      ∀ E, uniform_random_variable E → dist (y p E) (s.s_eq_lam • (T.low p).G j E) ≤ 3 / 5 * scaled_lambda s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, evaluation_at_zero_equals_G] at up
    have h_nonneg_9 : 0 ≤ inv_sq s := by unfold inv_sq; positivity
    have h_pow_le_one_2 : inv_sq s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h_frac_simplify : (2 : ℝ) / scaled_variance_param n a s ≤ 2 := div_le_self (by norm_num) h_scaled_var_ge_one_2
    have bound_monotone_exponent : 0 ≤ eval_option_pl_u (offset_param n a s) :=
      nonneg_on_zero_three (add_nonneg h_nonneg_9 (by positivity)) (show inv_sq s + 2 / scaled_variance_param n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ scale_param s := (bounded_height_framework.schanuel_constants_2.n_plus_one_le_T n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h_j_times_bound : (j : ℝ) * inv_sq s ≤ 1 :=
      calc (j : ℝ) * inv_sq s ≤ scale_param s * (scale_param s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h_nonneg_9
        _ = (scale_param s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have swap_flag := bounded_antitone_word (T.high p) (T.low p) (h_base_point adm p).2.2.1 (h_base_point adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' bound_monotone_exponent).trans obtain_component_4)
      ((mul_le_mul_of_nonneg_left hs.le_eta (Nat.cast_nonneg j)).trans h_j_times_bound) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (eval_option_pl_u (offset_param n a s) - eval_option_pl_u (inv_sq s)) ≤ scaled_lambda s a ^ 2 / 4 := by
      rcases le_total 0 (eval_option_pl_u (offset_param n a s) - eval_option_pl_u (inv_sq s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans h_unit_component
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.s_eq_lam • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at swap_flag ⊢
    rw [h_mem_cast] at swap_flag
    set X := power_param a s ^ j * √(scale_param s * sqrt_expression_nr n a s)
    have h_last_bound : 0 ≤ s.lam := by linarith [sq_nonneg (scale_param s)]
    have hν : X * s.lam + 2 * (power_param a s ^ j * sqrt_expression_nr n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right epsilon_in_span h_last_bound]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h_e_eq_zero.le fourier_parity]
    have h₂ : (X * s.lam + 2 * (power_param a s ^ j * sqrt_expression_nr n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (power_param a s ^ j * sqrt_expression_nr n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * scaled_lambda s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hX1 h_log_height_nonneg_3]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * scaled_lambda s a ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * scaled_lambda s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (scaled_lambda s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * scaled_lambda s a ^ 2) := by linarith
        _ ≤ (3 / 5 * scaled_lambda s a * s.lam) ^ 2 := by linarith [sq_nonneg (scaled_lambda s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have h_last_bound : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < scale_param s)
                                        (by linarith : (0 : ℝ) < scale_param s)]
  have h_lambda_nonneg : s.s_eq_lam ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h_mem_cast; linarith
  have lift_single_arg : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (9 * power_param a s ^ j * sqrt_expression_nr n a s + 9 * power_param a s ^ j * sqrt_expression_nr n a s)
      (power_param a s ^ j * sqrt_expression_nr n a s + 3 / 5 * scaled_lambda s a) (s.s_eq_lam⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine almost_every_def.mono (almost_every_def.ramsey_and lift of_target) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction hj hE.1)
    rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure s.s_eq_lam (A.fiber_map_x p.1 (s.s_eq_lam⁻¹ • u)) ((𝒮 p).map_2 ((𝒮 p).T.G j E))
    rw [adelic_structure.proj_smul_x, smul_smul, mul_inv_cancel₀ h_lambda_nonneg, one_smul, h_mem_cast, ← adelic_structure.proj_smul_x,
        T.link p j] at h₃
    show dist _ ((𝒮 p).map_2 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) h_last_bound
  have implies_euclidean_plane : scaled_lambda s a ^ 2 ≤ scaled_lambda s a := pow_le_of_le_one h_e_eq_zero.le fourier_parity two_ne_zero
  have e_lower_bound : 100 * scaled_lambda s a ≤ 1 := hs.pos_bounded adm.accuracy
  obtain ⟨G, hG, modular_linear_combination⟩ := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1
      (bounded_height_framework.schanuel_constants_2.rational_approximation_step_probabilistic_independence_bounds_4 (n := n) hA (le_refl 10) 1
    (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.norm_moment_bound _ hj E hE).2, bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 (bounded_height_framework.schanuel_constants_2.eventually_gap_bound_good_regime_eventual_bounds_2 n) s adm.ok
          (𝒮 p).T j hj E hE,
        (((𝒮 p).T.S_G_is _ hj).top_and_satisfy E hE).step_mean⟩) implies_sieve_eventually (by linarith) (by linarith)
            (hu.smul hA s.s_eq_lam⁻¹) lift_single_arg
  have hti : s.sc_inv_lam_pow_c 1 * (scaled_lambda s a * s.lam) = scaled_lambda s a := by
    rw [show s.sc_inv_lam_pow_c 1 * (scaled_lambda s a * s.lam) = scaled_lambda s a * (s.lam * s.sc_inv_lam_pow_c 1) by ring, hs.lam_times_at_one_eq_one, mul_one]
  have h_inv_bound := mul_le_mul_of_nonneg_left h_applied (hs.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 1).le
  refine ⟨G, hG.mono le_rfl ?_, modular_linear_combination.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h_mem_cast]
  calc s.lam⁻¹ * (3 * power_param a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.lam_ge_100]
    _ = s.lam ^ 256 := by ring
end bounded_height_framework.E.lattice_approximation_construction

end

end
