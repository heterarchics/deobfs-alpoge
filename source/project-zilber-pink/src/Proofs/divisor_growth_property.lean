import Proofs.derivation_eval_approximation
import Proofs.orthogonal_idempotent_decomp

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.auxiliary_structure_parametric_polynomial_construction_3
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.N.special_point_condition Matrix K Complex Filter Topology
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R m : ℕ} {y : vec_2 D.n ℝ} {G : Fin m → sq_matrix D.n ℤ}
variable (s : bounded_integral_element_bounded_integrality D R)
include s
theorem divisor_set_membership {r : ℕ} (l : r ≤ R) (h : analytic_path_structure D r (R, y)) : ∃ a : D.cone_data_approximation_admissibility, algebraic_element (A 60 R) a ∧ y ∈ a.set := by
  obtain ⟨m, G, ⟨-, w, top_level_sigma_equals_base, ⟨G₀, g_at_base⟩, g⟩, x, σ, t, a, b, c, d⟩ := h
  obtain ⟨π, p1, p2, two_pow_le_ack_three⟩ := braid_vector s top_level_sigma_equals_base ⟨fun i j => (g_at_base.1 i j).trans (Nat.cast_le.2 l), g_at_base.2⟩
  obtain ⟨x₀, m0, -, E, T⟩ := top_level_sigma_equals_base
  have pair_relation_def : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = R * (D.n + 1) := ⟨_, rfl⟩
  have Q_nonneg_diagonal : 0 < Q := hQ ▸ by positivity
  choose p γ q_bracket_bound pm_identity using fun j => scaled_product_sum (Q • σ j)
  obtain ⟨N, hN⟩ : ∃ N : Fin m × Fin D.n × Bool → vec_2 D.n ℤ, N = fun k => G k.1 *ᵥ p k.1 k.2 := ⟨_, rfl⟩
  have n1 : ∀ k, int_to_rat_coe (cast_vec_int_to_rat (N k)) = int_matrix_to_real_matrix_quadratic_form_bounds (G k.1) *ᵥ fun i => (p k.1 k.2 i : ℝ) := fun k => funext fun i => by
    simp [hN, int_to_rat_coe, cast_vec_int_to_rat, int_matrix_to_real_matrix_quadratic_form_bounds, mulVec, dotProduct]
  have shift_two : ∀ k, int_to_rat_coe (cast_vec_int_to_rat (N k)) ∈ almost_complex_lattice_automorphic.N.A.ev w 2 := fun k => let ⟨_, u, v⟩ := g k.1; u ((v.2 _).2 ⟨_, (n1 k).symm⟩)
  obtain ⟨m', e, t', li, t0, z⟩ := nonneg_linear_comb_to_independent (fun k => int_to_rat_coe (cast_vec_int_to_rat (N k))) _ (⇑(Fintype.equivFin _).symm)
    ((fun k => t k.1 * Q⁻¹ * γ k.1 k.2) ∘ (Fintype.equivFin _).symm) fun j => mul_nonneg (mul_nonneg (b _).1 (inv_pos.2 Q_nonneg_diagonal).le) (q_bracket_bound _ _).1
  have h_mu_property : ∀ u : Fin m' → ℝ, (∀ j, 0 ≤ u j) → hypothesis_structure_nonzero_weights D R (∑ j, u j • int_to_rat_coe (cast_vec_int_to_rat (N (e j)))) := fun u u0 => by
    classical
    refine (congrArg (hypothesis_structure_nonzero_weights D R) ?_).mp (d (fun k => (∑ j, if e j = k then u j else 0) * Q) (fun k => Q⁻¹ • fun i => (p k.1 k.2 i : ℝ)) fun k =>
      ⟨mul_nonneg (Finset.sum_nonneg fun j _ => ite_nonneg (u0 j) le_rfl) Q_nonneg_diagonal.le, fun i => ?_⟩)
    · simp only [mulVec_smul, n1, smul_smul, mul_inv_cancel_right₀ Q_nonneg_diagonal.ne', Finset.sum_smul]
      rw [Finset.sum_comm]
      simp
    · show |(R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i)| ≤ 1
      rw [show (R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i) = (p k.1 k.2 i - Q * σ k.1 i) / (D.n + 1) by rw [hQ]; field_simp, abs_div,
        abs_of_pos (a := (D.n + 1 : ℝ)) (by positivity)]
      exact div_le_one_of_le₀ ((q_bracket_bound k.1 k.2).2 i) (by positivity)
  have cp : IsCompact (closed_ball_in_X D R) ∧ closed_ball_in_X D R ⊆ D.X := ⟨(isCompact_closedBall (0 : vec_2 D.n ℝ) R).of_isClosed_subset
    ((complexify_cone_eq_image D.mem).2.inter (isClosed_le continuous_norm continuous_const)) fun _ k => mem_closedBall_zero_iff.2 k.2, fun _ => And.left⟩
  have degree_triple := fun j => shift_two (e j)
  refine ⟨⟨m', fun j => N (e j), _, cp, Fintype.linearIndependent_iff.2 fun u k j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li
    (fun j => u j) (funext fun i => by simpa [int_to_rat_coe, cast_vec_int_to_rat] using congrArg (Int.cast : ℤ → ℝ) (congrFun k i)) j), ad_triple_product_vanishes D_satisfies_property_2 m0 T degree_triple,
    pos' D_satisfies_property_2 m0 T degree_triple h_mu_property almost_complex_lattice_automorphic.N.matrix_exponential_convergence.matrix_exp_properties_hold, compact_uniform_bound_adjoint_nilpotent_bilinear D_satisfies_property_2 m0 T degree_triple h_mu_property eventual_algebraicity_holds almost_complex_lattice_automorphic.N.matrix_exponential_convergence.real_quadratic_operator cp⟩, ⟨fun j i => ?_, ⟨R, gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl, rfl⟩,
      π, p1, fun j => p2 _ (degree_triple j), two_pow_le_ack_three⟩, t', t0, x, a, ?_⟩
  · have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
    have k : ∀ j i, |p (e j).1 (e j).2 i| ≤ ((R * (D.n + 1) * R + (D.n + 1) : ℕ) : ℤ) := fun j i => Int.cast_le (R := ℝ).1 (by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((q_bracket_bound (e j).1 (e j).2).2 i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Q_nonneg_diagonal] at this
      push_cast
      rw [← hQ]
      linarith [mul_le_mul_of_nonneg_left (show _ ≤ (R : ℝ) from (b (e j).1).2 i) Q_nonneg_diagonal.le])
    refine le_trans ?_ (Nat.cast_le.2 (count_in_set (sc_from_ack_two s.1) (D.n * (R * (R * (D.n + 1) * R + (D.n + 1)))) 60))
    obtain ⟨_, -, v, -⟩ := g (e j).1
    show |N (e j) i| ≤ _
    rw [hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ => (abs_mul _ _).trans_le
      (mul_le_mul ((v i u).trans (Nat.cast_le.2 l)) (k j u) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]))
  · show D.structure_morphism_data (∑ j, (I * t' j) • fun i => (N (e j) i : ℂ)) x y
    rw [gamma_in_level3_implies fun j => N (e j)]
    refine (congrArg (fun Y => D.structure_morphism_data (I • unit_conjugate Y) x y) (z.symm.trans ((Equiv.sum_comp (Fintype.equivFin _).symm
      fun k : Fin m × Fin D.n × Bool => (t k.1 * Q⁻¹ * γ k.1 k.2) • int_to_rat_coe (cast_vec_int_to_rat (N k))).trans ?_))).mpr c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_smul_smul₀ Q_nonneg_diagonal.ne' (σ j), pm_identity j]
    simp only [n1, mulVec_smul, mulVec_sum, Finset.smul_sum, mul_smul]
omit s
theorem growth_function_property_orthogonal_idempotent_eigen_decomposition {F : ℕ → ℕ} (g : fast_growing_structure F) : prop_holds_diophantine_approximation_and_covering_7 (iterate_99 F) := fun D R b s l y ⟨P, p, r⟩ => by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  have : ∀ i j, sc_reaches_class (sc_from_ack_two s.1) (P.1 i j).natAbs 0 := fun i j => .implies_X (p i j).1
  have : sc_reaches_class (sc_from_ack_two s.1) (A 120 (A 47 R)) 167 := ⟨gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two s.1) (derivation_eval_structure_combined_approximation (monotone_in_rank_bound s (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (j := 47) le_rfl)))).comp
  have c0 : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1))
  have hc : K.algebraic_element ℝ (sc_from_ack_two s.1) (1 / R : ℝ) 9 := ⟨K.cons_bit (sc_from_ack_two s.1) 9⟩
  generalize (1 / R : ℝ) = c at r c0 hc
  have d : derivation_eval_structure (A 170 R) fun ρ : ℝ => ∀ y, D.approximable_by_witness P c y → analytic_path_structure D (A 47 R) (ρ, y) := by
    unfold data_bundle_almost_complex_lattice_automorphic.approximable_by_witness matrix_quadratic_form_bounds.p_adic_condition Matrix.IsSymm
    exact bounded_equivalence_monotone (sc_from_ack_two s.1) 170
  exact (divisor_set_membership (monotone_in_rank_bound s (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)) (asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound s.1) d (diophantine_union s p c0) (b := A 171 R) gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le le_rfl y r)).imp
    fun a k => ⟨weight_space_monotone k.1 (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans ((A_9i_le_iterated_F g R (i := 0) (k := 26)).trans (iterate_bound_by_threshold g l))), k.2⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.auxiliary_structure_parametric_polynomial_construction_3
