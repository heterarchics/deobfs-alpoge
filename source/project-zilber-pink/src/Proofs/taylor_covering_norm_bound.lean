import Proofs.monotone_in_bound
import Proofs.covering_sum_norm_ratio
import Proofs.function_definability
import Proofs.exponential_decay_growth
import Proofs.integer_rational_matrix

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.polynomial_aeval_transfer
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H Matrix K Filter Real
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {α : sq_matrix D.n ℚ} {R r b : ℕ} {y : vec_2 D.n ℝ}

theorem height_data_distance (𝒯 : Finset (Finset (Fin r))) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (B : growth_param_conditions R) (l : r ≤ R) (h : complex_invariance R G) :
    (derivation_eval_structure (A 60 R) fun p : ℝ × ℝ => ∀ u, G u → valuation_structure_valuation_growth_bounds_2 𝒯 p.1 u.2 → valuation_structure_valuation_growth_bounds_2 𝒯 p.2 u.1) ∧ derivation_eval_structure (A 60 R) fun t : ℝ => ∀ u, G u → valuation_structure_valuation_growth_bounds_2 𝒯 t u.2 := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two B
  have : sc_reaches_class (sc_from_ack_two B) r 0 := ⟨l⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) h).construct_H_from_e.comp
  exact ⟨bounded_equivalence_monotone (sc_from_ack_two B) 60, predicate_approximation_truncation (sc_from_ack_two B) 60⟩
theorem base_case_zero_index (h : D.matroid_isomorphism D α) : compatible_embedding_structure D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (map_to_real_x α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]
theorem projection_matrix : map_to_real_x (0 : sq_matrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem compatible_structure_from_base (B : growth_param_conditions R) : OpSubgroupStructure 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) B⟩
theorem exists_compatible_neighborhood {K : ℝ} (o : 0 ≤ K) (h : ∀ i j, |(α i j : ℝ)| ≤ K) : ‖map_submodule_by_linear D α y‖ ≤ D.n * (K * ‖y‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 (ultraproduct_germs_and_hyperfilter.matrix_vector_entry_bound (M := α.map Rat.cast) h y)
variable (C : D.galois_descent_data_approximation_admissibility)
theorem base_three_property_automorphism_valuation_transfer : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 (by decide) dvd_rfl).1
theorem to_nat_primrec (h : y ∈ D.X) : 0 < origin_point (C.𝒯 3) (C.θ 3 y) := by
  obtain ⟨T, m, n⟩ := (base_three_property_automorphism_valuation_transfer C).model.Z_F_family y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 ((base_three_property_automorphism_valuation_transfer C).model.ne y h))⟩
theorem low (weight_div_mul_left : H.trivial_function_construction) (sys : uniform_growth_bound) (analytic_nullstellensatz_bound : exponential_decay_bound_transcendence_main_hypotheses) (h : D.matroid_isomorphism D α) (t : ℝ) :
    ∃ c : ℝ, ∀ y ∈ D.X, 0 ≤ t → exp (-t) ≤ finset_product_norm_ratio C (map_submodule_by_linear D α y) → exp (-c) ≤ finset_product_norm_ratio C y := by
  obtain ⟨c, weight_div_mul_left⟩ := weight_div_mul_left D C
  obtain ⟨c', o, lw⟩ := ultraproduct_germs_and_hyperfilter.exponential_decay_bound_local_invertibility_and_analytic_estimates sys analytic_nullstellensatz_bound (base_three_property_automorphism_valuation_transfer C)
  obtain ⟨a, M, 𝒜, M0, -, lv, fa⟩ := OpSubgroupStructure.eventual_multiplication_by_coordinates_transfer D (∏ p : _ × _, (α⁻¹ p.1 p.2).den) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  obtain ⟨-, ⟨q, -, lv⟩, -⟩ := lv M M0 dvd_rfl
  obtain ⟨K, k⟩ := Finite.exists_le fun p : _ × _ × _ => |(𝒜 p.1 p.2.1 p.2.2 : ℝ)|
  refine ⟨c' * (1 + D.n * (|K| * (c * (1 + t)))), fun y m t0 e => ?_⟩
  obtain ⟨γ, g, n⟩ := weight_div_mul_left _ (OpSubgroupStructure.matvec_mem_S h m) t t0 e
  obtain ⟨i, δ, d, e⟩ := fa _ (ultraproduct_germs_and_hyperfilter.integrality_preserved_under_embedding ⟨OpSubgroupStructure.inv_unit_closed h, fun i j => Finset.dvd_prod_of_mem (fun p : _ × _ => (α⁻¹ p.1 p.2).den) (Finset.mem_univ (i, j))⟩ (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (inv_mem g)))
  have m' := OpSubgroupStructure.matvec_mem_S (lv i).1.1 (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g) (OpSubgroupStructure.matvec_mem_S h m))
  have e' : y = multiplicative_action_instance δ (map_submodule_by_linear D (𝒜 i) (multiplicative_action_instance γ (map_submodule_by_linear D α y))) := by
    rw [← OpSubgroupStructure.of_scalar_gamma δ, ← OpSubgroupStructure.transitivity_of, ← e, ← ultraproduct_germs_and_hyperfilter.of_scalar_gamma, mul_assoc, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (L.gl_int_to_matrix_R_inv (R := ℚ) γ).2, mul_one,
      ← OpSubgroupStructure.transitivity_of, nonsing_inv_mul _ (OpSubgroupStructure.det_unit_of h), OpSubgroupStructure.one_one_id]
  refine (exp_le_exp.2 (neg_le_neg ?_)).trans ((lw _ m').trans_eq ((ultraproduct_germs_and_hyperfilter.H_invariance_under_gamma (base_three_property_automorphism_valuation_transfer C) m' d).symm.trans (congrArg _ e'.symm)))
  have := (exists_compatible_neighborhood (abs_nonneg K) fun a b => (k (i, a, b)).trans (le_abs_self K)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (abs_nonneg K)) D.n.cast_nonneg)
  gcongr
theorem ev (c : ℝ) : ∀ᶠ s in atTop, ∀ x, exp (-c) ≤ x → (r : ℝ) ≤ s * x := (eventually_ge_atTop (r * exp c)).mono fun s l x h =>
  le_trans (by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]) (mul_le_mul l h (exp_pos _).le (le_trans (by positivity) l))
theorem iterate_bound_monotone_taylor_covering_norm_bounds (g : fast_growing_structure F) (s : growth_param_conditions R) (j : ℕ) {x : ℕ} (h : x ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates (F^[j] R))) : x ≤ F^[j + 1] R :=
  h.trans ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (k := 2) (s.trans (J.iterated_ack5_le_ack6 g j.zero_le R))).trans (A_9i_le_iterated_F g R))

theorem weighted_ad_eigenvalue (weight_div_mul_left : H.trivial_function_construction) (sys : uniform_growth_bound) (analytic_nullstellensatz_bound : exponential_decay_bound_transcendence_main_hypotheses) (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) : specialized_shifted_monomial_map (iterate_99 F) S := fun D R b s l α a y m => by
  have n := nm.nm D 3 R s (compatible_structure_from_base s.1)
  have B := (iterate_preserves_domain g s 1).1
  have G := nm.to_onnf_abbrev D D α 0 3 3 R s s (compatible_structure_from_base s.1) (compatible_structure_from_base s.1) a.2 (fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (le_trans (by decide) s.1)) (base_case_zero_index a.1)
  simp only [add_zero] at G
  set C := S.C D
  have o := to_nat_primrec C (OpSubgroupStructure.matvec_mem_S a.1 m)
  have h_aux_result_5 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := Nat.cast_le.2 (n.r.trans (J.iterated_ack5_le_ack6 g (a := 1) (by omega) R))
  have k := asymptotic_relation_real_two_dim (gl_scaling_invariance.tower_one_lower_bound B) (height_data_distance (C.𝒯 3) B n.r G).1 (fun t => ?_) (fun t t' u _ l h v e d => h v e (taylor_time_monotone l d))
    (b := F^[9] R) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (A_9i_le_iterated_F g R)) (by positivity) (fin o ((le n.one o).trans h_aux_result_5) ((iterate_bound_monotone_taylor_covering_norm_bounds g s.1 9 (tower_exp_and_integral_bounds.matrix_mul_span_mem
      (le_trans (by nlinarith) (tower_exp_and_integral_bounds.sq_le_pow_three _)) (tower_exp_and_integral_bounds.matrix_mul_span_mem le_rfl le_rfl))).trans (iterate_bound_by_threshold g l))) _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩ ((taylor_shift_scalar one_ne_zero).2 (taylor_predicate_from_r_bound n.one o (h_aux_result_5.trans (div_mul_cancel₀ _ o.ne').ge)))
  · have k := taylor_norm_lower_bound ((base_three_property_automorphism_valuation_transfer C).model.ne y m) ((taylor_shift_scalar one_ne_zero).1 k)
    rw [← inv_div, inv_pow]
    exact (inv_le_iff_one_le_mul₀' k.1).2 k.2
  · obtain ⟨c, h⟩ := low C weight_div_mul_left sys analytic_nullstellensatz_bound a.1 t
    filter_upwards [ev (r := C.r 3) c]
    rintro u e _ ⟨x, m, v, v', z, z', rfl⟩ d
    have k := taylor_norm_lower_bound ((base_three_property_automorphism_valuation_transfer C).model.ne _ (OpSubgroupStructure.matvec_mem_S a.1 m)) ((taylor_shift_scalar z').1 d)
    exact (taylor_shift_scalar z).2 (taylor_predicate_from_r_bound n.one (to_nat_primrec C m) (e _ (h x m k.1.le (ex_plus_one_le_2n_plus_51 k.1 k.2))))

theorem lo (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (nu : frame_determinant_bounded F S) (he : specialized_shifted_monomial_map F S) (bounded_vanishing_extends : vanishing_on_orbit_implies_zero F) (iso : def_conjecture_hypothesis_coercions_4 F) (cm : matrix_entrywise_bounded_analytic F) (wronskian_growth_bound : automorphic_form_factorization F) (cn : galois_descent_framework F) :
    shifted_family (iterate_99 F) S := fun D R b s l y m => by
  have n := nm.nm D 3 R s (compatible_structure_from_base s.1)
  obtain ⟨k, matrix_right_inverse, -, -, theta_specialization, -⟩ := n.bs
  obtain ⟨z, map_to_V, complex_norm_bound, zc⟩ := cm.at g s 0 1
  obtain ⟨γ, hγ, a, cs, t, t0, x, bounded_eigenvector_unit_properties, tr⟩ := wronskian_growth_bound.at g s 0 1 (by omega) y m
  have witt_trunc_lift := (cn.at g s 1 2 (by omega) a cs).sys y m γ (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ) ⟨t, t0, x, bounded_eigenvector_unit_properties, tr⟩
  replace nu := nu.at g s 0 1
  have s1 := iterate_preserves_domain g s 1
  have B := fun j => (iterate_preserves_domain g s j).1
  have G := nm.to_onnf_abbrev D D 0 z 3 3 _ s1 s1 (compatible_structure_from_base s1.1) (compatible_structure_from_base s1.1) (fun _ _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (le_trans (by decide) s1.1)) complex_norm_bound
    ⟨fun _ => by simp, ⟨by rw [projection_matrix, mul_zero], zc⟩, fun _ _ => by rw [projection_matrix, zero_mulVec, zero_add]; exact map_to_V.1⟩
  simp only [projection_matrix, zero_mulVec, zero_add] at G
  set C := S.C D
  have u : ∀ i j, i ≤ j → F^[i] R ≤ F^[j] R := fun i j h => J.iterated_ack5_le_ack6 g h R
  have u' : ∀ i j, i ≤ j → ((F^[i] R : ℕ) : ℝ) ≤ (F^[j] R : ℕ) := fun i j h => Nat.cast_le.2 (u i j h)
  have bound_iterated : ∀ j, 1 ≤ F^[j] R := fun j => le_trans (by decide) (B j)
  have h_aux_result_5 : (C.r 3 : ℝ) ≤ (F^[9] R : ℕ) := (Nat.cast_le.2 n.r).trans (u' 1 9 (by omega))
  have weighted_assignment_eval : x ∈ closed_ball_in_X D (F^[1] R) := by obtain ⟨ρ, l, e⟩ := cs.K; exact set_monotone_in_bound l (e ▸ bounded_eigenvector_unit_properties)
  have d := asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound (B 2)) (height_data_distance (C.𝒯 3) (B 2) (n.r.trans (u 1 2 (by omega))) G).2 (((ev (r := C.r 3) (-log _)).mono fun v e => by
    rintro _ ⟨-, -, _, _, -, z', rfl⟩
    exact (taylor_shift_scalar z').2 (taylor_predicate_from_r_bound n.one (to_nat_primrec C map_to_V.1) (e _ (by rw [neg_neg, exp_log (to_nat_primrec C map_to_V.1)]))))) (b := F^[9] R) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (A_9i_le_iterated_F g R)) le_rfl _
    ⟨y, m, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  replace d := taylor_norm_lower_bound ((base_three_property_automorphism_valuation_transfer C).model.ne z map_to_V.1) ((taylor_shift_scalar one_ne_zero).1 d)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (F^[9] R : ℕ) * ((F^[9] R : ℕ) * ((F^[9] R : ℕ) + 2)) := ⟨_, rfl⟩
  have P : ∀ j ≤ 9, ∀ w : vec_2 D.n ℝ, ‖w‖ ≤ (F^[1] R : ℕ) + 1 → filter_add_step (F^[j] R) w ≤ exp p := fun j h w e =>
    hp ▸ perm_cond_apply (by positivity) (u' j 9 h) (by linarith [u' 1 9 (by omega)])
  have Q : ∀ w ∈ closed_ball_in_X D (F^[1] R), 1 ≤ exp p * ‖C.θ 3 w‖ := fun w e =>
    (nu w e.1).2.trans (mul_le_mul_of_nonneg_right (P 1 (by omega) w (e.2.trans (lt_add_one _).le)) (norm_nonneg _))
  obtain ⟨i, inverse_right_mul_eq_one, hi⟩ := m_divisible_by_three n.one (ex_plus_one_le_2n_plus_51 d.1 d.2) (Q z map_to_V) h_aux_result_5
  obtain ⟨α, a1, a2, a3⟩ : ∃ α, bounded_rational_scaling D (F^[2] R) α ∧ ‖map_submodule_by_linear D α x - x‖ ≤ 1 / (F^[1] R : ℕ) ∧
      exp (-((F^[9] R : ℕ) + (F^[9] R : ℕ) + p + p + 1)) ≤ ‖C.θ 3 (map_submodule_by_linear D α x) i‖ := by
    by_contra! c
    have := hi.trans ((bounded_vanishing_extends.at g s 1 2 (by omega) k matrix_right_inverse _ _ (theta_specialization i) x weighted_assignment_eval (fun α a b => (c α a b).le) z map_to_V.1).trans
      (mul_le_mul_of_nonneg_left (P 2 (by omega) z (map_to_V.2.trans (lt_add_one _).le)) (exp_pos _).le))
    rw [← exp_add, exp_le_exp] at this
    linarith
  have a_le_t_minus_invR_times_J_with_Q : ‖map_submodule_by_linear D α x‖ ≤ (F^[1] R : ℕ) + 1 := (norm_le_insert' _ x).trans
    (add_le_add weighted_assignment_eval.2 (a2.trans ((one_div _).trans_le (Nat.cast_inv_le_one _))))
  obtain ⟨j, three_p_pow_j_pos, hj⟩ := m_divisible_by_three n.one (height_one_inv_le_two (choice_q_H_pi_bound inverse_right_mul_eq_one a3 ((nu _ (OpSubgroupStructure.matvec_mem_S a1.1 weighted_assignment_eval.1)).1.trans (P 1 (by omega) _ a_le_t_minus_invR_times_J_with_Q)))
    (he.at g s 2 9 (by omega) α a1 x weighted_assignment_eval.1) (bound_iterated 9)) (Q x weighted_assignment_eval) h_aux_result_5
  have completion_lipschitz_norm_bounds := B 9
  obtain ⟨β, c1, c2⟩ := iso.at g s (9 + 1) 11 (by omega) k (matrix_right_inverse.trans (u 1 _ (by omega))) _ 1 a (weight_space_monotone cs (u 1 _ (by omega))) (theta_specialization j)
    (fun w e => (norm_le_pi_norm _ j).trans ((nu w e).1.trans ((tower_monotone_in_base_diophantine_approximation_and_covering (u 1 _ (by omega))).trans (one_mul _).ge))) x bounded_eigenvector_unit_properties
    (ex_neg_mul_ex_eq_one hj ((sum_cubic_bound (Nat.ofNat_le_cast.2 completion_lipschitz_norm_bounds) hp).trans (Nat.cast_pow _ 5).ge) (iterate_bound_monotone_taylor_covering_norm_bounds g s.1 9 (tower_exp_and_integral_bounds.two_pow_q_leq_C
      (le_trans (le_trans (by decide) completion_lipschitz_norm_bounds) ((tower_exp_and_integral_bounds.power_ge_self _).trans le_self_add))
      ((tower_exp_and_integral_bounds.two_pow_q_leq_C le_self_add (le_trans (le_trans (by decide) completion_lipschitz_norm_bounds) le_self_add)).trans le_self_add)))) t t0 _ tr
  have e1 : ((F^[11] R : ℕ) : ℝ) + 1 ≤ (F^[11 + 1] R : ℕ) := by
    exact_mod_cast iterate_bound_monotone_taylor_covering_norm_bounds g s.1 11 (le_trans (le_trans (by nlinarith) (tower_exp_and_integral_bounds.sq_le_pow_three _)) (tower_exp_and_integral_bounds.power_ge_self _))
  have e2 := (exists_compatible_neighborhood (y := multiplicative_action_instance γ y) (Nat.cast_nonneg _) fun i j => le_trans (by simpa using (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (K.P.algebraic_element_preserved_forward (Rat.castHom ℂ) (c1.2 i j))).1) e1).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.2.1.1).trans (u' 0 (11 + 1) (by omega))) (by positivity))
  rw [one_mul] at c2
  have g_inverse_lipschitz := height_one_inv_le_two (choice_q_H_pi_bound three_p_pow_j_pos (le_trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (u' 11 (11 + 1) (by omega)) (by positivity)))) c2)
    ((nu _ (OpSubgroupStructure.matvec_mem_S c1.1 tr.1)).1.trans (perm_cond_apply (by positivity) (u' 1 (11 + 1) (by omega)) (add_le_add le_rfl e2)))) (he.at g s 11 (11 + 1) (by omega) β c1 _ tr.1) (bound_iterated _)
  refine (exp_le_exp.2 (neg_le_neg ((shift_two (Nat.ofNat_le_cast.2 (B _)) (norm_nonneg y) (witt_trunc_lift.trans
    (mul_le_mul_of_nonneg_right (u' 2 _ (by omega)) (by positivity)))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))).trans
    (g_inverse_lipschitz.trans_eq (ultraproduct_germs_and_hyperfilter.H_invariance_under_gamma (base_three_property_automorphism_valuation_transfer C) m hγ))
  exact_mod_cast (iterate_bound_monotone_taylor_covering_norm_bounds g s.1 (11 + 1) ((tower_exp_and_integral_bounds.two_pow_q_leq_C le_self_add (le_trans (le_trans (by decide) (B _)) le_self_add)).trans (tower_exp_and_integral_bounds.power_ge_self _))).trans (iterate_bound_by_threshold g l)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.polynomial_aeval_transfer
