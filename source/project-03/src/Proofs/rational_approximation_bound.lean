module
public import Proofs.box_approximation_existence
import Proofs.step_function_entropy
import Proofs.orthogonal_pair_projection
public import Proofs.schanuel_growth_parameters
public import Proofs.multi_scale_approx
public import Proofs.lift_construction_approximation

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
section Data
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
variable {hc : Function.Injective fun i => ((degree_triple i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ}
end Data
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v))
end Exact
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_large_prime (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ p : divisibility_constraints_full C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_c_le_J 7 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s left_kernel_of_one_minus_eps p
  exact_mod_cast (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.bounded_height_framework.schanuel_constants_2.lift_rational_approximation_bound (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 3 * c + 8 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm_from_origin w ≤ ∑ v, norm_from_origin (y v) + 6 ∧
      almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.res_functorial_map p.1 w) (morphism_evaluation_at_points (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6) ≤
          ∑ v, dist (A.res_functorial_map p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.elliptic_curve_point_approximation_probabilistic_independence_bounds_4 hA h₀ (c + 2) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_large_prime h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam (6 + 6 * C) (bounded_height_framework.schanuel_constants_2.six_plus_six_x_le_T C),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 3 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone]
    with s fib valuation_bound_abs_norm_power hl h_kernel_2 left_kernel_of_one_minus_eps ⟨_, _, _, anti⟩ y R D hy hR hD
  clear h_shift_bound
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : 0 ≤ R := (norm_nonneg_normed_cone_structure_2 _).trans ((hy 0).range.bounded_z_le_R A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_rho_le_r : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one mv_poly_ring_weighted_homogeneity_frobenius_approximation]
  choose z fin digit_weight ht of_target mean using fun v => (hy v).quantize_step hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ := fun v => bounded_iff.1 (digit_weight v)
  obtain ⟨range, lift_height_triple, h_height_triple⟩ := lift_six_one_height_triple int fin
  have total_rank_sum := lift_level_is_three_rho int fin
  have three_rho_le : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_sum_d_bound : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have all_t_in_e := lift_degree_bound_lift_construction_approximation_2 hA int fin (one_le_pow₀ (by linarith)) three_rho_le
  set E := lift_construction_lift_construction_approximation_2_3 z ρ int fin
  have h_sieve_weight : |(E.ef (int_pair_to_rat_pair (6, 1))).step_mean| ≤ 6 := by
    rw [lift_height_triple]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.shift_by_neg_mean hA (adelic_structure.mass_le_height_all_rational_points E.tomatrix_step_function_data_structure fin (int_pair_to_rat_pair (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (all_t_in_e.trans (add_le_add h_sum_d_bound ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (L := A.M.Sub Unit) A.mass _).trans (h_height_triple.trans ?_)
    have : ∀ v, norm_from_origin (z v) ≤ norm_from_origin (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, of_target v, show norm_from_origin (z v) = dist (z v) 0 from rfl,
        show norm_from_origin (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have power_sum_nonvanishing : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.total_rank_sum) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [total_rank_sum, show E.H = 3 from rfl]
      push_cast at three_rho_le ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_sum_d_bound.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 3])
    refine (fib E (by rw [total_rank_sum]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, character_orthogonality_2, e⟩ := lift_mod_p_evaluation_identity p.1 (valuation_bound_abs_norm_power p) int fin
    have h₁ : dist (A.res_functorial_map p.1 (E.ef (int_pair_to_rat_pair (6, 1))).shift_by_neg_mean) (A.res_functorial_map p.1 (E.ef (int_pair_to_rat_pair (6, 1)))) ≤ 6 :=
      (map_is_lipschitz_one_lattice_configuration_box_element _ _ _).trans ((dist_self_eq_abs (L := A.M.Sub Unit) A.mass _).trans_le h_sieve_weight)
    have h₂ := (hp E' red (6, 1) character_orthogonality_2).trans (anti (Nat.zero_le _))
    have h₃ := eval_lipschitz_in_z_probabilistic_independence_bounds p.1 (nat_injective_into_algebraic_closure (valuation_bound_abs_norm_power p)) (fun v => A.res_functorial_map p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.res_functorial_map p.1 (z v)) (yb v) ≤ 2 + dist (A.res_functorial_map p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.res_functorial_map p.1 (y v)) _).trans (by linarith [map_is_lipschitz_one_lattice_configuration_box_element p.1 (z v) (y v), of_target v])
    rw [e, Sc.sc_inv_lam_pow_c, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
