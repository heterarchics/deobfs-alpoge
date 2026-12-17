import Proofs.independence_tower_height
import Proofs.ackermann_tower_properties
import Proofs.bounded_complex_property
import Proofs.bounded_predicate_tower
import Proofs.integer_rational_matrix

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.diophantine_coboundary_action
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H Matrix
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R R' M M' k : ℕ} {C : D.galois_descent_data_approximation_admissibility} {α : sq_matrix D.n ℚ}

theorem contracted_sum_monotone_in_ring (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨delta_pow_lower_bound h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => elem_pred_monotone (h.2.2 i) l⟩
theorem base_case_zero_index (h : D.matroid_isomorphism D α) : compatible_embedding_structure D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (map_to_real_x α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]
theorem coboundary_transfer_identity : theta_pair_proportional_vectors C M M' α = pair_in_scaled_fiber_product D.X (C.θ M) fun y => C.θ M' (map_to_real_x α *ᵥ y + 0) := by
  simp only [add_zero]
  exact funext fun u => propext ⟨fun ⟨x, m, ⟨s, h, e⟩, s', h', e'⟩ => ⟨x, m, s, s', h, h', Prod.ext e e'⟩,
    fun ⟨x, m, s, s', h, h', e⟩ => ⟨x, m, ⟨s, h, congrArg Prod.fst e⟩, s', h', congrArg Prod.snd e⟩⟩
theorem abs_bound (a b : gl_int D.n) (x : vec_2 D.n ℝ) : multiplicative_action_instance (a * b) x = multiplicative_action_instance a (multiplicative_action_instance b x) := by
  unfold multiplicative_action_instance
  rw [mulVec_mulVec, Units.val_mul]
  exact congrArg (· *ᵥ x) (Matrix.map_mul (f := Int.castRingHom ℝ))
theorem a_le_t_minus_invR_times_J (x : vec_2 D.n ℝ) : multiplicative_action_instance 1 x = x := by
  unfold multiplicative_action_instance
  rw [Units.val_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
theorem coprimality_of_Z_up (f : ∀ i, D.symplectic_change_of_basis M k (C.θ M · i)) {t δ : gl_int D.n} (h : δ ∈ D.tag_of M) {u} (g : theta_pair_proportional_vectors C M M (int_vec_to_rat t) u) : theta_pair_proportional_vectors C M M (int_vec_to_rat (t * δ)) u := by
  obtain ⟨x, m, ⟨s, s0, e⟩, q⟩ := g
  have m' := OpSubgroupStructure.scaled_sum_in_lattice (inv_mem h) m
  have c : multiplicative_action_instance δ (multiplicative_action_instance δ⁻¹ x) = x := by rw [← abs_bound, mul_inv_cancel, a_le_t_minus_invR_times_J]
  have k : ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, ∃ s : ℂ, C.θ M (multiplicative_action_instance γ y) = s • C.θ M y := fun γ a y b => ⟨_, funext fun i => (f i).2 γ a y b⟩
  obtain ⟨a, ha⟩ := k δ h _ m'
  obtain ⟨b, hb⟩ := k _ (inv_mem h) x m
  rw [c] at ha
  refine ⟨_, m', ?_, by rw [OpSubgroupStructure.of_scalar_gamma, abs_bound, c, ← OpSubgroupStructure.of_scalar_gamma]; exact q⟩
  by_cases z : a = 0
  · rw [z, zero_smul] at ha
    exact ⟨1, one_ne_zero, by rw [e, hb, ha]; simp⟩
  · exact ⟨s * a, mul_ne_zero s0 z, by rw [e, mul_smul, ← ha]⟩
theorem y0_in_domain_X (h : bounded_integral_element_bounded_integrality D R) : ‖D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have := (K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R _ (K.dependence_transfer.algebraic_element_preserved_forward Complex.ofRealHom (h.2.2 (i, ())))).1
  exact (Complex.norm_real _).symm.trans_le this

theorem compact_in_large_ball : main_convergence_statement_independence_tower := fun F S g nm red cone chart_data_nonempty mult opaque_theorem_norm_estimates_and_exponential_decay dep main_result_wrapper fin D R sd => by
  have up : ∀ {j} R, j ≤ 99 → F^[j] R ≤ iterate_99 F R := fun R h => iterate_monotone_in_steps g h R
  have le : ∀ R, R ≤ F R := iterate_bound_by_F_independence_tower g (Nat.zero_le 9)
  have wronskian_growth_bound : ∀ {a b}, a ≤ (b + 3) ^ 3 → a ≤ F b := fun h => (trace_nilpotency_bound h).trans (iterate_bound_by_F_independence_tower g (by omega) _)
  have main_result_step_three : ∀ b : ℕ, 4 * b + 1 ≤ (b + 3) ^ 3 := fun b => by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  have m_divisible_by_three : ∀ {R}, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure 3 R := fun h => ⟨by omega, dvd_rfl, le_trans (by norm_num) h.1⟩
  have z0 : ∀ {R}, bounded_integral_element_bounded_integrality D R → coordinate_integrality ℝ R (0 : vec_2 D.n ℝ) := fun h j => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (le_trans (by norm_num) h.1)
  have u1 : F R ≤ iterate_99 F R := up (j := 1) R (by omega)
  have double_submodule_via_product : F (F R) ≤ iterate_99 F R := up (j := 2) R (by omega)
  have h_block_diag_support : 65536 ≤ R := sd.1
  have lR := le R
  obtain ⟨c, hc, -⟩ := (chart_data_nonempty D R _ sd le_rfl).1
  have degree_triple := nm.nm D 3 R sd (m_divisible_by_three sd)
  obtain ⟨k, hk, -, -, theta_specialization, -⟩ := degree_triple.bs
  have my : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  refine ⟨c, ⟨delta_pow_lower_bound sd.1 (lR.trans u1), (wronskian_growth_bound ?_).trans double_submodule_via_product, k, hk.trans u1, theta_specialization⟩, fun y m => ⟨?_, ?_⟩, mult D R _ sd u1, ?_, fun m => ?_, fun q q0 => ?_⟩
  · have := main_result_step_three (F R); have := degree_triple.r; have := sd.2.1.1; omega
  · refine ((cone D R _ sd le_rfl).1 y m).2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h : F R ^ F R ≤ iterate_99 F R := ((nat_poly_bound_growth_bound_predicates (b := F R) (by omega) (by omega)).trans (iterate_bound_by_F_independence_tower g (by omega) _)).trans double_submodule_via_product
    rw [diophantine_approximation_and_covering.filter_add_step, mul_pow]
    exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) u1) (by positivity) (by positivity)
  · obtain ⟨γ, h, l⟩ := opaque_theorem_norm_estimates_and_exponential_decay D R _ sd u1 k theta_specialization y m
    refine ⟨γ, h, le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) l⟩
    have p : 0 ≤ ‖(S.C D).θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k := mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _)
    have p' := norm_nonneg (multiplicative_action_instance γ y)
    exact le_trans (by nlinarith [mul_nonneg p p']) (le_self_pow₀ (by nlinarith [mul_nonneg p p']) (by omega))
  · have b := c.bij.2 _ my
    have p : (0 : ℝ) < iterate_99 F R := Nat.cast_pos.2 (by omega)
    have l : R + 1 ≤ F R := wronskian_growth_bound (by have := main_result_step_three R; omega)
    refine ⟨_, b.1, (1 / iterate_99 F R) ^ iterate_99 F R, by positivity, _, le_rfl, fun t r ht e => ?_⟩
    rw [b.2.1] at e ⊢
    obtain ⟨i₀, I, h⟩ := main_result_wrapper D (F R) _ (contracted_sum_monotone_in_ring sd lR) double_submodule_via_product c hc _ ⟨my, (y0_in_domain_X sd).trans (by exact_mod_cast l)⟩ t r ht
      (by rw [e, ← mul_pow, one_div_mul_eq_div])
    exact ⟨i₀, I, h.1, h.2.1, h.2.2.1, fun v m => (h.2.2.2.1 v m).2.2, h.2.2.2.2⟩
  · obtain ⟨q, l, q0, h⟩ := dep D (iterate_99 F R + m) _ (contracted_sum_monotone_in_ring sd (by omega)) (up (j := 1) _ (by omega))
    have p : (0 : ℝ) < iterate_99 F (iterate_99 F R + m) := Nat.cast_pos.2 (by omega)
    refine ⟨q, l, _, inv_pos.2 p, q0, fun y my => (h m (by omega) y my).imp fun α h => ⟨h.1, (inv_mul_le_iff₀ p).2 h.2⟩⟩
  · have s0 : bounded_integral_element_bounded_integrality D (iterate_99 F R + q) := contracted_sum_monotone_in_ring sd (by omega)
    obtain ⟨M, a, 𝒜, l, o, lv, sq, h⟩ := fin D _ _ s0 le_rfl q (by omega) q0
    generalize iterate_99 F R + q = T at s0 l sq ⊢
    have s1 := contracted_sum_monotone_in_ring s0 (le T)
    have s2 := contracted_sum_monotone_in_ring s1 (le _)
    obtain ⟨q', d, dq⟩ := lv.2.1
    have iterated_schwartz_lemma_alg_closed : OpSubgroupStructure M (F T) := ⟨lv.1, (dvd_mul_right 3 _).trans d, by omega⟩
    have log_m_bound : OpSubgroupStructure M (F (F T)) := ⟨iterated_schwartz_lemma_alg_closed.1, iterated_schwartz_lemma_alg_closed.2.1, iterated_schwartz_lemma_alg_closed.2.2.trans (le _)⟩
    have valuation_of_prime_power_times_element := nm.nm D M _ s1 iterated_schwartz_lemma_alg_closed
    have h_self_of_nhds_3 := nm.nm D 3 _ s1 (m_divisible_by_three s1)
    obtain ⟨k', -, -, -, h_tangent_struct, -⟩ := valuation_of_prime_power_times_element.bs
    refine ⟨M, a, 𝒜, algebraic_independence_data_independence_tower.mono ⟨⟨lv, o⟩, ⟨wronskian_growth_bound ?_, elem_pred_monotone valuation_of_prime_power_times_element.ζ (le _), elem_pred_monotone h_self_of_nhds_3.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
      (show F (F (F T)) ≤ _ from up (j := 3) T (by omega)), h⟩
    · have := main_result_step_three (F (F T)); have := valuation_of_prime_power_times_element.r; have := h_self_of_nhds_3.r; have := s2.2.1.1; have := le (F T); omega
    · rw [coboundary_transfer_identity]
      exact tower_pred_monotone (nm.to_onnf_abbrev D D _ 0 M 3 _ s1 s1 iterated_schwartz_lemma_alg_closed (m_divisible_by_three s1) (sq i) (z0 s1) (base_case_zero_index (dq i).1.1)) (le _)
    · obtain ⟨t, st, t1, hδ⟩ := ((red D _ s1).2.2 M iterated_schwartz_lemma_alg_closed.1 iterated_schwartz_lemma_alg_closed.2.2).2 γ (OpSubgroupStructure.coprime_with_N_implies_in_set hγ fun _ _ => one_dvd _)
      have e : theta_pair_proportional_vectors (S.C D) M M (int_vec_to_rat γ) = theta_pair_proportional_vectors (S.C D) M M (int_vec_to_rat t) := funext fun u => propext
        ⟨fun p => by simpa using coprimality_of_Z_up h_tangent_struct (inv_mem hδ) p, fun p => by simpa using coprimality_of_Z_up h_tangent_struct hδ p⟩
      rw [e, coboundary_transfer_identity]
      exact nm.to_onnf_abbrev D D _ 0 M M _ s2 s2 log_m_bound log_m_bound (fun i j => tower_exp_and_integral_bounds.alpha_k_is_integer (st i j).1 (le_trans (by norm_num) s2.1)) (z0 s2) (base_case_zero_index (OpSubgroupStructure.group_element_gives_hom t1))

theorem iterated_triple_composition_bound : height_growth_transfer := fun sz F S g compact_in_large_ball D R sd y k _ r i submonoid_element_is_nonsingular => by
  obtain ⟨c, h⟩ := compact_in_large_ball D R sd
  obtain ⟨e, l, H⟩ := sz D _ c F _ g h
  have g1 := N.g_implies_g_iterated g
  have g2 := N.g_implies_g g1
  have h_block_diag_support : 65536 ≤ R := sd.1
  have p_adic_prime_nonzero : R ≤ iterate_99 F R := iterate_bound_by_F_independence_tower g1 (Nat.zero_le 9) R
  have l1 : F R ≤ one_le_pow_2 (iterate_99 F) R := (iterate_monotone_in_steps g (j := 1) (k := 99) (by omega) R).trans (iterate_monotone_in_steps g1 (j := 1) (k := iterate_99 F R) (by omega) R)
  have choice_q_H_pi_bound : e ≤ iterate_99 (one_le_pow_2 (iterate_99 F)) R := l.trans ((g2.mono l1).trans (iterate_monotone_in_steps g2 (j := 2) (k := 99) (by omega) R))
  obtain ⟨p, s, s0, q⟩ := H y k r i submonoid_element_is_nonsingular
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o choice_q_H_pi_bound) (nonneg_of_mul_nonneg_right p (by positivity))
  exact ⟨p.trans m, s, s0, fun i => ⟨(q i).1, (q i).2.1, fun σ => ((q i).2.2 σ).trans (Real.exp_le_exp.2 m)⟩⟩
end fast_growing_bounds_algebraic.Z.diophantine_coboundary_action
