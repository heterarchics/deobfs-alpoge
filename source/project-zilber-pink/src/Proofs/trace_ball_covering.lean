import Proofs.operator_continuity_closure
import Proofs.analytic_convergence_rigidity
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties
open Matrix Filter Topology almost_complex_lattice_automorphic.L NormedSpace
theorem contractible_trace_balls_covering_holds_geodesic_trace_ball_properties (e : group_action_closure_axioms) : contractible_trace_balls_covering := ramsey_countable_set_all fun D y m =>
  closure_mono (Set.image_mono fun _ m => (Exists.choose_spec m).2.1) (((e D).1 y m).2.2 _)
theorem cocycle_ray_open {n : ℕ} {Q T : sq_matrix n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (v : vec_2 n ℝ) :
    (T *ᵥ v) ⬝ᵥ Q *ᵥ T *ᵥ v ≤ (T * T).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨P, P', d, e, rfl, rfl⟩ := q_selfadjoint_factorization h s
  have e' := mul_eq_one_comm.1 e
  have k : ∀ w, w ⬝ᵥ (P'ᵀ * P') *ᵥ w = (P' *ᵥ w) ⬝ᵥ P' *ᵥ w := fun w => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [k, k, mulVec_mulVec, ← mul_assoc, ← mul_assoc, e', one_mul, ← mulVec_mulVec, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, e', one_mul, mul_assoc _ P', e', mul_one, diagonal_mul_diagonal, trace_diagonal,
    dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => d i * d i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)) (mul_self_nonneg _)
theorem ball_system_axioms_from_height_axiom (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) : ball_system_axioms := fun D c h ρ => by
  have h0 := X_mem_domain_of_L h
  refine ⟨fun x m => ⟨m.1, mem_of_superset (inter_mem_nhdsWithin _ (((continuity_of_dual_L_on_real_domain c).tendsto x).eventually_lt_const
    ((block_diag_membership_component h).1 m).2)) fun _ i => (block_diag_membership_component h).2 i⟩, fun l => ⟨(block_diag_membership_component h).2 ⟨h, (self_distance_is_n h0).trans_lt l⟩, ball_is_contractible h l⟩,
    fun g r => ?_,
    fun ρ' l => ⟨_, compact_closed_ball h ρ, fun _ m => ⟨m.1, ((block_diag_membership_component h).1 m).2.le⟩, fun _ m => (block_diag_membership_component h).2 ⟨m.1, m.2.trans_lt l⟩⟩,
    fun y hy => by rw [block_diag_membership_component h, block_diag_membership_component hy, distance_symmetry_geodesic_trace_ball_properties, and_iff_right h, and_iff_right hy], ?_⟩
  · have u := mul_nonsing_inv _ r.1.1
    have k : ∀ w, inverse_shifted_imag_sq_is_order_1_smooth D.L (g *ᵥ c) (g *ᵥ w) = inverse_shifted_imag_sq_is_order_1_smooth D.L c w := fun w => by
      rw [inverse_shifted_imag_sq_is_order_1_smooth, parabolic_automorphism_structure.left_mult_conjugation r.1.2 u, parabolic_automorphism_structure.left_mult_conjugation r.1.2 u, mul_assoc, ← mul_assoc g⁻¹, ← mul_assoc g⁻¹, mul_eq_one_comm.1 u,
        one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, inverse_shifted_imag_sq_is_order_1_smooth]
    refine Set.ext fun y => ⟨?_, fun m => ?_⟩
    · rintro ⟨w, m, rfl⟩
      exact (block_diag_membership_component (r.2 c h)).2 ⟨r.2 w m.1, k w ▸ ((block_diag_membership_component h).1 m).2⟩
    · have e : g *ᵥ g⁻¹ *ᵥ y = y := by rw [mulVec_mulVec, u, one_mulVec]
      exact ⟨_, (block_diag_membership_component h).2 ⟨((cn D).2.1 g r).1.2 y m.1, by rw [← k, e]; exact ((block_diag_membership_component (r.2 c h)).1 m).2⟩, e⟩
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : vec_2 D.n ℝ) 1).image
    (continuous_const.mul ((N.matrix_exponential_convergence.ad_equivariance D).pow 2)).matrix_trace (f := fun y => (left_mult_conjugation D.L c * ad D.L ℝ y ^ 2).trace)).bddAbove
  obtain ⟨a, a0, ha⟩ := N.matrix_exponential_convergence.real_quadratic_operator D {c} (Set.singleton_subset_iff.2 h) isCompact_singleton
  obtain ⟨C, c1, c2, abs_le_one_cases⟩ : ∃ C, |(left_mult_conjugation D.L c).trace| + 2 * B < C ∧ c ⬝ᵥ neg_j_times_tau D.L c *ᵥ c / a ≤ C ∧ 1 ≤ C :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  refine ⟨C, fun y hy => ⟨(block_diag_membership_component h).2 ⟨hy, ?_⟩, fun t m => ?_⟩⟩
  · have s1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have s0 := zero_lt_one.trans_le s1
    have := hB ⟨(1 + ‖y‖)⁻¹ • y, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0]
      linarith), rfl⟩
    beta_reduce at this
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_pow, mul_smul_comm, trace_smul, smul_eq_mul, inv_pow, inv_mul_le_iff₀ (pow_pos s0 2)] at this
    rw [inverse_shifted_imag_sq_is_order_1_smooth, show left_mult_conjugation D.L y = 1 + (2 : ℝ) • ad D.L ℝ y ^ 2 from rfl, mul_add, mul_one, mul_smul_comm, trace_add, trace_smul,
      smul_eq_mul]
    linarith [mul_lt_mul_of_pos_right c1 (pow_pos s0 2), le_abs_self (left_mult_conjugation D.L c).trace,
      le_mul_of_one_le_right (abs_nonneg (left_mult_conjugation D.L c).trace) (one_le_pow₀ (n := 2) s1)]
  obtain ⟨Y, p, rfl⟩ := to_mvpolynomial h hy
  have l1 := ((block_diag_membership_component h).1 m).2
  have choice_q_H_pi_bound := ((le_add_of_nonneg_right ((posDef_simultaneous_diagonalization_lie h0).posSemidef.dotProduct_mulVec_nonneg Y)).trans (low h0 p)).trans l1.le
  have m_divisible_by_three : a * ‖upper_tail_sup D.L c Y‖ ^ 2 ≤ inverse_shifted_imag_sq_is_order_1_smooth D.L c (upper_tail_sup D.L c Y) * c ⬝ᵥ neg_j_times_tau D.L c *ᵥ c := by
    obtain ⟨d⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h0) (p.sym h0)
    refine (ha c rfl _).trans ((cocycle_ray_open (posDef_simultaneous_diagonalization_lie h0) (by rw [(ex_eq_ad_exp d).1, d.sym]) c).trans_eq (congrArg (· * _) ?_))
    rw [distance_symmetry_geodesic_trace_ball_properties, inverse_shifted_imag_sq_is_order_1_smooth, upper_tail_sup, (p.ex h0).1.left_mult_conjugation (exp_neg_exp_identity _), mul_assoc (exp _), ← (p.ex h0).2.1, ← mul_assoc, mul_assoc,
      left_mult_involution h0.1, mul_one]
  have t0 := (Nat.cast_nonneg _).trans choice_q_H_pi_bound
  have C0 := zero_le_one.trans abs_le_one_cases
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg C0 t0)).2 fun i => (norm_le_pi_norm _ i).trans
    (abs_le_of_sq_le_sq' (le_trans (le_of_mul_le_mul_left (m_divisible_by_three.trans ?_) a0) (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le abs_le_one_cases ((Nat.one_le_cast.2 i.pos).trans choice_q_H_pi_bound)) two_ne_zero)) (mul_nonneg C0 t0)).2
  exact (mul_le_mul l1.le ((div_le_iff₀' a0).1 c2) ((posDef_simultaneous_diagonalization_lie h0).posSemidef.dotProduct_mulVec_nonneg c) t0).trans_eq (by ring)
end almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties
