import Proofs.matrix_mixing_variance
import Proofs.equidistribution_density_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda)

section bracketing_condition
variable {n : ℕ} {q : ℕ → ℕ}

private theorem injective_across_levels {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (kernel_nonzero : q ≠ q') : trace_JAJA q l ≠ trace_JAJA q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [trace_JAJA] at this
  omega

private def sequential_box_construction (hq : ∀ i, 2 ≤ q i) (kernel_nonzero : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) : chain_of_boxes n q where
  idx := idx
  box i := Classical.choose (box_existence_from_inequality (hq i) (hq (i + 1)) (injective_across_levels (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (kernel_nonzero i i.2)))
  two_element_finset i := Classical.choose_spec (box_existence_from_inequality (hq i) (hq (i + 1)) (injective_across_levels (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (kernel_nonzero i i.2)))

private theorem avoid_finite_set_of_names (hq : ∀ i, 2 ≤ q i) (kernel_nonzero : ∀ i < n, q i ≠ q (i + 1)) (c : chain_of_boxes n q) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ c' : chain_of_boxes n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := exists_element_not_in_finset (q n) I
  refine ⟨sequential_box_construction hq kernel_nonzero fun i => if i < n then c.idx i else l, fun i hi => by simp [sequential_box_construction, hi], ?_⟩
  simpa [chain_of_boxes.name, sequential_box_construction] using hl

private theorem names_in_set_implies_dependence {c : chain_of_boxes n q} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ i < n, c.name i ∈ I) :
    measurable_wrt (fun ω (i : Fin n) => c.X i ω) (coordinate_projection_probabilistic_independence_bounds I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [chain_of_boxes.X, submodule_finite_support_basis, chain_of_boxes.name] at this ⊢
  rw [this]
end bracketing_condition

section section_scope_5
variable [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n a : ℕ} {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} {T : truncation_data a 𝒮}
  {c c' : chain_of_boxes n (size n s)} {I : Finset pair_index_type_entropy_decomposition_determinant} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem radius_error_monotonicity (h : galois_descent_data_galois_descent_heights d T c I u uo R B ς e δ) {R' B' h_scaled e' δ' : ℝ} (hR : R ≤ R') (hB : B ≤ B')
    (h_mono_3 : ς ≤ h_scaled) (he : e ≤ e') (hδ : δ ≤ δ') : galois_descent_data_galois_descent_heights d T c I u uo R' B' h_scaled e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono h_mono_3 fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem index_preservation_invariance (h : galois_descent_data_galois_descent_heights d T c I u uo R B ς e δ) (hc : ∀ i < n, c'.idx i = c.idx i) :
    galois_descent_data_galois_descent_heights d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [chain_of_boxes.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + real_span_lie _ (inv_apply_2 (c'.X i)) ω) = fun ω i => E ω i + real_span_lie _ (inv_apply_2 (c.X i)) ω := by
      funext ω i
      simp only [chain_of_boxes.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def existence_of_good_configuration_lattice_approximation_construction (d : entropy_structure A) (T : truncation_data a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c I u uo (s.lam * trace_norm_weight s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.sc_inv_lam_pow_c 3) (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ p_adic_norm_formula u ^ 2 + k * (delta_i n a s ^ 2 / 2) ≤ (s.lam * trace_norm_weight s / 10) ^ 2
end section_scope_5

private theorem main_combined_bound_tower_growth_height_inequalities {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (reduction_coordinate_height_dichotomy : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (transition_matrix_existence : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤ ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h_pow_bound : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos height_of_finite_family_nonneg 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have h_phi_expand : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have l_ne_one : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := reduction_coordinate_height_dichotomy.trans hε2
  have galois_descent_main_group_action_analytic_chart_data : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have h_square_lower_bound : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have exists_compatible_beta : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos height_of_finite_family_nonneg 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have kl_lower_bound : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have log_4_le_3 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos height_of_finite_family_nonneg 4]
  · rw [le_div_iff₀ height_of_finite_family_nonneg]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos height_of_finite_family_nonneg 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos height_of_finite_family_nonneg 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn kl_lower_bound (by linarith) height_of_finite_family_nonneg.le
    have main_hypothesis_bundle_instance : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h_l_ne_one : 1 ≤ l := by nlinarith
    have main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem subset_lemma {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem opaque_main_result_3 (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints_5 : parameter_constraints_lattice_approximation_construction) (interp_bounds : dense_box_approximation_property)
    (h_height_bounds : inductive_step_insertion) : initial_approximation_exists := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, reduction_coordinate_height_dichotomy, -, -, -, log_height_upper_bound_height_bounds_and_monotonicity, nonvanishing_log_representation⟩ := h_param_constraints_5 hadm
  have hT : (10 : ℝ) ^ 6 ≤ trace_norm_weight s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans hadm.ok.1
  have height_of_finite_family_nonneg : 0 < trace_norm_weight s := by linarith
  have hl : trace_norm_weight s ≤ s.lam := by simpa using hadm.ok.t_pow_a_le_lam (a := 1) (by have := K.m_plus_four_le_al; omega)
  have left_kernel_of_one_minus_eps : s.lam ^ 5 ≤ s.J := hadm.ok.lam_pow_a_le_J (by have := K.h_be_lower_bound; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans left_kernel_of_one_minus_eps
  have one_le_j_pow45 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < unit_sum_mod_p n a s := pow_pos (inv_pos.2 height_of_finite_family_nonneg) _
  have epsilon_minus_one_mem : unit_sum_mod_p n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 height_of_finite_family_nonneg.le) (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ trace_norm_weight s := (bounded_height_framework.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ)).trans hadm.ok.1
  have hti : s.sc_inv_lam_pow_c 3 = s.lam⁻¹ ^ 3 := rfl
  have h_measure_bound_3 : delta_i n a s = unit_sum_mod_p n a s * s.lam / trace_norm_weight s := rfl
  have hnum := fun k hk => main_combined_bound_tower_growth_height_inequalities (by linarith) hε0 epsilon_minus_one_mem reduction_coordinate_height_dichotomy hn1 hnt (Nat.cast_nonneg k) hk
  have norm_inv_two_rat_le_one : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.lift_to_extended_index n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := norm_inv_two_rat_le_one i; omega⟩
  have submean_ineq : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - i)
    rw [e]
    exact log_height_upper_bound_height_bounds_and_monotonicity _
  have reduce_polynomial_identity_to_S : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := submean_ineq i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have kernel_nonzero : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := submean_ineq i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast norm_inv_two_rat_le_one (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.weight_function_sieve_bilinear_intersection_axioms n 10) := monotone_nat_of_le_succ fun k => by
      have := log_height_upper_bound_height_bounds_and_monotonicity k
      have : (s.weight_function_sieve_bilinear_intersection_axioms n 10 k : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (k + 1) := by nlinarith [(Nat.cast_nonneg (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := avoid_finite_set_of_names norm_inv_two_rat_le_one kernel_nonzero (sequential_box_construction norm_inv_two_rat_le_one kernel_nonzero fun _ => 0) ∅
  obtain ⟨c₁, hc₁, avoid_names_result⟩ := avoid_finite_set_of_names norm_inv_two_rat_le_one kernel_nonzero c₀ (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [chain_of_boxes.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := (independent_family_measure.reindex_is_local I₁).pair_relation_base (names_in_set_implies_dependence mem₁)
  have hH : H Z ≤ trace_norm_weight s ^ 2 / 400 := by
    refine (measure_minkowski_constructions.equidistribution_zeta_properties.entropy_bound_local one_point_weighted_sum_probabilistic_independence_bounds).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i) (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤ Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ trace_norm_weight s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, homogeneous_form_eval_diophantine_approximation_main_2⟩ := bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_of_loc hd 1 (by have := K.h_be_lower_bound; omega)
  obtain ⟨w, hw, h_aeval_eq_map⟩ := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 homogeneous_form_eval_diophantine_approximation_main_2 s hadm.ok Z one_point_weighted_sum_probabilistic_independence_bounds (by nlinarith)
  set ℓ := epsilon_bound_lo (inv_sq s) s.lam_eq
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ inv_sq s := by unfold inv_sq; positivity
    have h_mem_cast : ((s.lam_eq : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (inv_sq s) s.lam_eq).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, h_mem_cast]
    exact max_le (by nlinarith) (by linarith)
  have hF : p_adic_norm_formula (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ trace_norm_weight s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]; nlinarith) (by positivity)).2
  have start : existence_of_good_configuration_lattice_approximation_construction d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • gamma_condition (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds).mono (names_in_set_implies_dependence mem₁) g hg]
    · refine weight_exception_sum_bound.ramsey_of_always (by simp) fun p => ⟨?_, ?_⟩
      · rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, dense_embedding_data.nnonneg_smul, dense_embedding_data.localized_construction _ one_point_weighted_sum_probabilistic_independence_bounds, ← projection_commutes_with_local_section p.1 one_point_weighted_sum_probabilistic_independence_bounds, normed_smul_metric_space.dist_smul_nnreal]
        have h1 := (map_is_lipschitz_one_lattice_configuration_box_element p.1 w _).trans h_aeval_eq_map
        have h2 : s.lam * s.sc_inv_lam_pow_c 1 = 1 := by
          rw [Sc.sc_inv_lam_pow_c, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.field_map p.1 w) (y := A.field_map p.1 (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z))]
      · have := interp_bounds (T.low p) c₁ (h_base_point hadm p).1 (h_base_point hadm p).2.1 reduce_polynomial_identity_to_S norm_inv_two_rat_le_one mem₁
        convert this using 2
        simp
    · exact avoid_names_result
    · have hw' : p_adic_norm_formula w ≤ trace_norm_weight s / 20 + s.sc_inv_lam_pow_c 1 := by
        have : p_adic_norm_formula w ≤ p_adic_norm_formula (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) + dist w (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) :=
          (dist_triangle w (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.sc_inv_lam_pow_c 1 ≤ trace_norm_weight s / 20 := by simpa [Sc.sc_inv_lam_pow_c] using hinv
      have h3 : p_adic_norm_formula (ℓ • w) ≤ s.lam * trace_norm_weight s / 10 := by
        rw [norm_smul_nnreal]
        nlinarith [ℓ.2, norm_nonneg_normed_cone_structure_3 w]
      have h4 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h3 2
      push_cast
      linarith
  have bound : ∀ k, existence_of_good_configuration_lattice_approximation_construction d T k → 50 * unit_sum_mod_p n a s ^ 2 * k ≤ trace_norm_weight s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (delta_i n a s ^ 2 / 2) * (100 * trace_norm_weight s ^ 2) ≤ (s.lam * trace_norm_weight s / 10) ^ 2 * (100 * trace_norm_weight s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p_adic_norm_formula u)]) (by positivity)
    have h2 : (k : ℝ) * (delta_i n a s ^ 2 / 2) * (100 * trace_norm_weight s ^ 2) = 50 * unit_sum_mod_p n a s ^ 2 * k * s.lam ^ 2 := by
      rw [h_measure_bound_3]; field_simp; ring
    have h3 : (s.lam * trace_norm_weight s / 10) ^ 2 * (100 * trace_norm_weight s ^ 2) = trace_norm_weight s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine subset_lemma ⌊trace_norm_weight s ^ 4 / (50 * unit_sum_mod_p n a s ^ 2)⌋₊ start (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, approximation_bound_2, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, h_mono_3, h_num_bound, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, approximation_bound_2, hN⟩)
  rw [← h_measure_bound_3] at hΨ hτ
  rw [← hti] at h_mono_3 h_num_bound
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_red : p_adic_norm_formula u ≤ 3 / 2 * s.lam * trace_norm_weight s := by
    have h2 : p_adic_norm_formula u ^ 2 ≤ (s.lam * trace_norm_weight s / 10) ^ 2 := by nlinarith [mul_nonneg transition_matrix_existence (sq_nonneg (delta_i n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) height_of_finite_family_nonneg
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' h_witness_11 hst h_frobenius_defect_eq hper using h_height_bounds T hd hadm hS (by linarith) (by linarith) h_red approximation_bound_2
  by_cases h_det_norm_lower_bound : ∃ i, delta_i n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := h_det_norm_lower_bound
    obtain ⟨c', hc', h_avoid_finite⟩ := avoid_finite_set_of_names norm_inv_two_rat_le_one kernel_nonzero c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, h_witness_11 i,
      index_preservation_invariance (radius_error_monotonicity (hst i) ?_ ?_ ?_ ?_ ?_) hc', h_avoid_finite, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [h_frobenius_defect_eq i]
  · left
    have h_j_bound_2 : ∀ i, Ψ i ≤ delta_i n a s ^ 2 := fun i => not_lt.1 fun h => h_det_norm_lower_bound ⟨i, h⟩
    have g_nonzero_tau : 0 ≤ delta_i n a s := by linarith
    refine ⟨c, I, u, uo, radius_error_monotonicity hS (by linarith) (by linarith) h_num_bound (by linarith) (by linarith), approximation_bound_2,
      (weight_exception_sum_bound.dense_finite_intersection_almost_every_prime_density hper).mono h_mono_3 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (h_j_bound_2 i)).trans_eq (Real.sqrt_sq g_nonzero_tau)
    linarith

end bounded_height_framework.E.lattice_approximation_construction
