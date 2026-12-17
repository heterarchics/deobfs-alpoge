import Proofs.diophantine_approximation_estimates
import Proofs.diophantine_approximation_bounds_5
import Proofs.shear_matrix_convolution

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat mk_configured_data fiber_non_norm construct_matrix_family_sieve_approximation_bounds_2)
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters)

theorem reduction_bound_established : reduction_bound := by
  intro _ A d C s _ _ k z R Q hf hz hA h_theta_param hQ hk hR nonvanishing_log_representation hD
  haveI : schanuel_constants_2.bounded_by_m (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans (schanuel_constants_2.bounded_by_m.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := schanuel_constants_2.eventually_iff_forall_good.1 (schanuel_constants_2.nondivisibility_pairs h₀ 2) s h_theta_param
  obtain ⟨_, _, _, anti⟩ := schanuel_constants_2.eventually_iff_forall_good.1 schanuel_constants_2.seqs_positive_antitone s h_theta_param
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ := schanuel_constants_2.eventually_iff_forall_good.1 schanuel_constants_2.eventually_t_le_lam_le_J s h_theta_param
  have hl : 2 ≤ s.lam := ht.trans main_result_with_hypotheses_padic_matrix_lie_algebra
  have is_real_vector : ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).is_real_vector : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, construct_matrix_family_sieve_approximation_bounds_2, mk_configured_data]
    rw [this, Nat.cast_mul]
    gcongr
  have last_component_3 := schanuel_constants_2.eventually_iff_forall_good.1 (schanuel_constants_2.elliptic_curve_point_approximation_probabilistic_independence_bounds_4 hA h₀ 5 (schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))) s h_theta_param
    (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) (is_real_vector.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (last_component_3.holds_for_and (hdvd k Q hQ hk nonvanishing_log_representation)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_compat_2.trans (this.trans p.2.1))
    have hc := symmetry_extension.pair_index_injective (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := mk_configured_data (M := (A.res p.1).M) hc (fun v => A.fiber_map_x p.1 (z v)) R
      fun v => adelic_structure.preserved_under_submodule_elimination_and_entropy_2 _ (hz v)
    have off : D.exists_nonvanishing_homogeneous ((Q : ℤ), (1 : ℤ)) := fiber_non_norm D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.ef ((Q : ℤ), (1 : ℤ)) = morphism_evaluation_at_points p.1 (pair_index_to_nat k) D.z Q := by
      rw [eval_matches_divisor_function p.1 hc (A.res p.1).mass D (fun v => symmetry_extension.shear_matrix_onepoint_identity _ v), ← D.step_identity_on_valid_points off, Int.cast_one]
    have h₂ := eval_lipschitz_in_z_probabilistic_independence_bounds p.1 hc D.z x Q
    have h₃ : s.sc_inv_lam_pow_c 5 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).H : ℝ) * (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).is_real_vector ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
