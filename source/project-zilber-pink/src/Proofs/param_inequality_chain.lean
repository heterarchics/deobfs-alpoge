import Proofs.matrix_mixing_variance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda sc_bound_coefficient)

private theorem parameter_bounds_from [K : OpSubgroupStructure] {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] (h : valid_params_structure n a s)
    (reduction_coordinate_height_dichotomy : trace_norm_weight s ^ 6 ≤ unit_sum_mod_p n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ trace_norm_weight s ∧ 0 < unit_sum_mod_p n a s ∧ trace_norm_weight s * unit_sum_mod_p n a s ≤ 1 ∧ trace_norm_weight s ^ 6 ≤ unit_sum_mod_p n a s * s.lam ∧
      delta_i n a s * trace_norm_weight s = unit_sum_mod_p n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, hbe, -⟩ := h.ok
  unfold OpSubgroupStructure.T at hT
  have hm : (n : ℝ) ≤ K.m := schanuel_constants_2.shift_le_out.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have uniform_ball : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ trace_norm_weight s := by nlinarith
  have main_hypothesis_bundle_instance : 1 ≤ trace_norm_weight s := by nlinarith
  have height_of_finite_family_nonneg : 0 < trace_norm_weight s := by linarith
  have hinv : (trace_norm_weight s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ main_hypothesis_bundle_instance
  have he0 : 0 < unit_sum_mod_p n a s := by unfold unit_sum_mod_p scaled_lambda; positivity
  have he1 : unit_sum_mod_p n a s ≤ (trace_norm_weight s)⁻¹ := by
    unfold unit_sum_mod_p scaled_lambda
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : trace_norm_weight s * unit_sum_mod_p n a s ≤ 1 := by
    calc trace_norm_weight s * unit_sum_mod_p n a s ≤ trace_norm_weight s * (trace_norm_weight s)⁻¹ := mul_le_mul_of_nonneg_left he1 height_of_finite_family_nonneg.le
      _ = 1 := mul_inv_cancel₀ height_of_finite_family_nonneg.ne'
  have padic_val_bound : unit_sum_mod_p n a s ≤ 1 := he1.trans hinv
  have l_ne_one : 1 ≤ s.lam := (one_le_pow₀ main_hypothesis_bundle_instance).trans implies_hecke_eigenvec_and_sl2_triple_3
  have g_inverse_lipschitz : unit_sum_mod_p n a s ^ 3 ≤ unit_sum_mod_p n a s := by
    calc unit_sum_mod_p n a s ^ 3 = unit_sum_mod_p n a s * unit_sum_mod_p n a s ^ 2 := by ring
      _ ≤ unit_sum_mod_p n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le padic_val_bound) he0.le
      _ = unit_sum_mod_p n a s := mul_one _
  refine ⟨ht, he0, hte, reduction_coordinate_height_dichotomy.trans (mul_le_mul_of_nonneg_right g_inverse_lipschitz (by linarith)), ?_, l_ne_one, ?_⟩
  · unfold delta_i; field_simp
  · exact (pow_le_pow_right₀ l_ne_one (by have := K.h_be_lower_bound; omega)).trans hbe

private theorem large_param_inequality_chain {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
    (hte : t * ε ≤ 1) (reduction_coordinate_height_dichotomy : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have main_hypothesis_bundle_instance : 1 ≤ t := by nlinarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le main_hypothesis_bundle_instance) hte
  have implies_conjunction_of_properties : t ≤ t ^ 6 := le_self_pow₀ main_hypothesis_bundle_instance (by norm_num)
  have h_last_bound_4 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) reduction_coordinate_height_dichotomy)
  have hlt : t ^ 6 ≤ l := reduction_coordinate_height_dichotomy.trans (by nlinarith)
  have l_ne_one : 1 ≤ l := main_hypothesis_bundle_instance.trans (implies_conjunction_of_properties.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact implies_conjunction_of_properties.trans reduction_coordinate_height_dichotomy) height_of_finite_family_nonneg
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos height_of_finite_family_nonneg he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq h_last_bound_4.le
  have h_ineq_6 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_t_tau_bound : t * τ ≤ t * (τ * t) := by nlinarith
  have h_rho_tau_bound : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ main_hypothesis_bundle_instance
  have h_lower_bound_20 : 2 ≤ l * t ^ 2 := by nlinarith
  have rho_eq_s_on_G2 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have h_t_pow_bound_4 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have le_H_plus_one_times_pi : 0 ≤ l ^ 5 := by positivity
  have schwarz_approx : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ le_H_plus_one_times_pi
  have choice_H_plus_one_le_2_b : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, l_ne_one⟩
  · nlinarith [pow_le_pow_right₀ l_ne_one (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ l_ne_one (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ h_last_bound_4]
    nlinarith

private theorem ratio_bounded_by_two [OpSubgroupStructure] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ trace_norm_weight s) :
    ((s.lam_eq / epsilon_bound_lo (inv_sq s) s.lam_eq : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : inv_sq s ≤ 1 := by unfold inv_sq; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have h_cc_nonzero : 0 ≤ inv_sq s := by unfold inv_sq; positivity
  have h_mem_cast : (s.lam_eq : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((epsilon_bound_lo (inv_sq s) s.lam_eq : ℝ≥0) : ℝ) = s.lam * (1 - inv_sq s / 4) := by
    rw [epsilon_bound_lo, h_mem_cast, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, h_mem_cast, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem base_level_approximation_composition (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints_5 : parameter_constraints_lattice_approximation_construction) (h_initial_approx : initial_approximation_exists)
    (renaming_approx_bounds : renaming_approximation_bounds) (equivariant_height_hyp : equivariant_height_invariance) (h_error_bounds : modular_lifting_step) (convolution_entropy_bounds : approximation_covering_bound)
    (h_approx_transfer : refined_approximation_transfer) (h_ladder_identity : ladder_top_level_identity) : base_level_approximation := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [level_k_approximation_exists, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, reduction_coordinate_height_dichotomy, -, -, -, log_height_upper_bound_height_bounds_and_monotonicity, nonvanishing_log_representation⟩ := h_param_constraints_5 hadm
  obtain ⟨ht, he0, hte, a6_ne_zero, hτ, l_ne_one, lattice_approx_bound⟩ := parameter_bounds_from hadm reduction_coordinate_height_dichotomy
  have main_hypothesis_bundle_instance : 1 ≤ trace_norm_weight s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ l_ne_one).trans lattice_approx_bound
  have hmono : Monotone fun k => (s.weight_function_sieve_bilinear_intersection_axioms n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := log_height_upper_bound_height_bounds_and_monotonicity k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) : (0 : ℝ) ≤ _)]
  have h_last_bound_4 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(trace_norm_weight s * unit_sum_mod_p n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) h_last_bound_4
    refine ⟨fun _ _ => 0, fun _ g _ _ => smul_zero_eq_zero_indexed_family_kernel_3 g, weight_exception_sum_bound.ramsey_of_always (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.integrable_zero_2 hA).mono (by positivity) (by positivity), weight_exception_sum_bound.ramsey_of_always (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [proj_onto_set, katet_metric_space.proj_of_mem_eq_self ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := (𝒮 p).W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty special_set_nonempty_closed_probabilistic_independence_bounds_3.2) (fun g => smul_zero_eq_zero_indexed_family_kernel_3 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.field_map p.1 0) ((𝒮 p).core_morphism_map ((fun _ => (0 : (𝒮 p).W.M.F)) (truncated_composition_in_kernel p.1 0 ∘ E)))
            = p_adic_norm_formula (A.field_map p.1 (0 : A.M.F)) := by rw [dense_embedding_data.zero_probabilistic_independence_bounds]; rfl
        _ = p_adic_norm_formula (0 : A.M.F) := (map_preserves_lattice_configuration_box_element_3 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := h_initial_approx T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (class_with_size_at_least_two.size (k : pair_index_type_entropy_decomposition_determinant))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.lam_eq / epsilon_bound_lo (inv_sq s) s.lam_eq
  have hρ : (ρ : ℝ) ≤ 2 := ratio_bounded_by_two l_ne_one main_hypothesis_bundle_instance
  obtain ⟨hN2, h_scaled_bound_9, ideal_power_membership, n_le_iterate, field_extension_transfer, n_def_eq, hR, hB, hti, -⟩ :=
    large_param_inequality_chain (N := n) ht (Nat.cast_nonneg _) he0 hte a6_ne_zero hτ hρ
  replace hti : s.sc_inv_lam_pow_c 1 ≤ unit_sum_mod_p n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50)
  have norm_inv_two_rat_le_one : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, local_data_structure_lattice_approximation_construction (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := h_base_point hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨independent_family_measure.reindex_is_local _, hx ▸ modular_update_probability.eval_is_monic (norm_inv_two_rat_le_one i) _,
      (fixed_set_of_cocycle_nonempty_closed _).1.smul ρ _ ((hst.fix p).mono (coordinate_projection_support.depends_on_implies_membership (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := log_height_upper_bound_height_bounds_and_monotonicity (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (norm_inv_two_rat_le_one 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := norm_inv_two_rat_le_one i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ trace_norm_weight s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.matrix_eq_entrywise.2.2
  choose Y hY using fun p => equivariant_height_hyp s.lam_eq (hsrc p)
  have size_pow_bound : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := log_height_upper_bound_height_bounds_and_monotonicity (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have integrality_iff_real_cast : m * s.J ^ 5 ≤ size n s n := by
    have h1 := log_height_upper_bound_height_bounds_and_monotonicity (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have cone_satisfaction : weight_exception_sum_bound (2 * unit_sum_mod_p n a s) fun p => dist (A.field_map p.1 (ρ • u)) ((𝒮 p).core_morphism_map (ρ • uo p)) ≤ ρ * delta_i n a s ∧
      equivariant_projection (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * delta_i n a s)) ∧
      covering_condition_weight_decomposition_proximity (coordinate_projection_probabilistic_independence_bounds (insert (c.name n) I)) x (ρ • uo p) (fun E => s.lam_eq • (T.low p).G j E) (2 * delta_i n a s) :=
    (hst.good.tower_le_prod hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, embed_extended_into_augmented, -, -⟩ := h_base_point hadm p
      have disjoint_not_mem : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.matrix_eq_entrywise
        nlinarith
      obtain ⟨hP, hL⟩ := renaming_approx_bounds (T.low p) c hnum embed_extended_into_augmented size_pow_bound norm_inv_two_rat_le_one hst.mem hnI (hst.fix p) hab hpp integrality_iff_real_cast disjoint_not_mem i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, dense_embedding_data.nnonneg_smul, normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨lift_exists, hlift⟩ := h_error_bounds (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans lattice_approx_bound)
    hsrc hY (cone_satisfaction.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * unit_sum_mod_p n a s + (2 * unit_sum_mod_p n a s + 3 * s.sc_inv_lam_pow_c 1) ≤ 9 * unit_sum_mod_p n a s := by linarith
  have prime_ideal_div_tools : 2 * unit_sum_mod_p n a s + 2 * s.sc_inv_lam_pow_c 1 ≤ 9 * unit_sum_mod_p n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (cone_satisfaction.tower_le_prod lift_exists).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV h_decomp_component_3 => ?_⟩
  · obtain ⟨hnum, embed_extended_into_augmented, -, -⟩ := h_base_point hadm p
    have low := h_approx_transfer hnum hj (hsrc p) (hY p) (modular_pair_constructions.scalar_mult_preserves_equidistribution ((T.low p).good j).Z_is_equivalence _)
      ((((T.low p).good j).eval_le_constant_bound embed_extended_into_augmented).smul _) hlo
    have up := convolution_entropy_bounds hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans ideal_power_membership⟩
    have e := h_ladder_identity (T.high p) E' (independent_family_measure.pairwise_indep_proj_right h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans h_scaled_bound_9
  · obtain ⟨w, hw, hl⟩ := hlift V hV h_decomp_component_3
    exact ⟨w, hw.mono field_extension_transfer n_def_eq, hl.mono prime_ideal_div_tools n_le_iterate⟩

end bounded_height_framework.E.lattice_approximation_construction
