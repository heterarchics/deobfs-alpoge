module

public import Proofs.box_approximation_existence
import Proofs.step_function_entropy
import Proofs.orthogonal_pair_projection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
open normed_smul_metric_space

section Data
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def lift_construction_lift_construction_approximation_2_2 (hc : Function.Injective fun i => ((degree_triple i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) : matrix_step_filtration_foundations.matrix_step_function_data_structure M 3 where
  g v := matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (((degree_triple v : ℤ) : K) : OnePoint K)
  det _ := shear_matrix_det_nonzero _
  reduced_matrix_construction := shear_matrix_cross_product_nonzero hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((degree_triple i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ}
theorem lift_determinant_value : (lift_construction_lift_construction_approximation_2_2 hc z ρ h).total_rank_sum = 3 * ρ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, lift_construction_lift_construction_approximation_2_2]
def three_by_three_integer_matrices (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(degree_triple v : ℤ); 0, 1]
theorem lift_g_equals_matrix (v : Fin 3) : (lift_construction_lift_construction_approximation_2_2 hc z ρ h).g v = matrix_map_int_to_ring K (three_by_three_integer_matrices v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lift_construction_lift_construction_approximation_2_2, shear_matrix_eq, three_by_three_integer_matrices]
theorem lift_matrix_height_bound (v : Fin 3) : matrix_max_abs_entry (three_by_three_integer_matrices v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [three_by_three_integer_matrices, degree_triple]
theorem pair_six_one_nonzero_lift_construction_approximation_2_2 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem lift_applies_to_six_one (reduction_coordinate_height_dichotomy : ∀ v, ((6 - degree_triple v : ℤ) : K) ≠ 0) : (lift_construction_lift_construction_approximation_2_2 hc z ρ h).twisted_all_steps_in_complement (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨pair_six_one_nonzero_lift_construction_approximation_2_2, fun v => by simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, lift_construction_lift_construction_approximation_2_2, shear_matrix_eq, sub_eq_add_neg] using reduction_coordinate_height_dichotomy v⟩
theorem condition_transfer_equidistribution_approximation {y : M.F} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : step_function_bounded_support_probabilistic_independence_bounds y ρ := (bounded_iff.2 h).2

theorem height_bound_via_lift_lift_construction_approximation_2 [Infinite K] (hM : M.top_val = 1) {p : K × K} (hp : p ≠ 0) :
    norm_from_origin ((lift_construction_lift_construction_approximation_2_2 hc z ρ h).mk_step_function_data.support_pair p) ≤ ∑ v, norm_from_origin (z v) := by
  let D₀ := lift_construction_lift_construction_approximation_2_2 hc (fun _ => (0 : M.F)) 0 fun _ => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2
  have zero : norm_from_origin (D₀.mk_step_function_data.support_pair p) ≤ 0 := by
    have := ((condition_transfer_equidistribution_approximation (D₀.stepped_point_is_nonzero hp)).bounded_z_le_R hM).1
    rwa [lift_determinant_value, mul_zero, Nat.cast_zero] at this
  have h4 := matrix_step_filtration_foundations.eval_distance_le_sum_of_distances (lift_construction_lift_construction_approximation_2_2 hc z ρ h) D₀ rfl p hp
  rwa [norm_eq_zero_iff_normed_cone_structure.1 (zero.antisymm (norm_nonneg_normed_cone_structure_2 _))] at h4
end Data

theorem dist_self_eq_abs {L : Type*} [valued_complete_lattice L] (hL : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : dist x.shift_by_neg_mean x = |x.step_mean| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), step_function_structure_entropy_decomposition_determinant.dist_sq_projection_decomposition hL, step_function_structure_entropy_decomposition_determinant.projection_idempotent_orthogonal_pair_lattice_steps hL, step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps hL, sq_abs]
  simp

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}

theorem commutes_with_map_lift_construction_approximation_2 (P) (y : A.M.F) : A.res_functorial_map P y.shift_by_neg_mean = (A.res_functorial_map P y).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, adelic_structure.proj_translation, adelic_structure.projection_preserves_mean_and_support]

theorem injective_to_rat : Function.Injective fun i => ((degree_triple i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [degree_triple]
theorem six_minus_nonzero_rat (v : Fin 3) : ((6 - degree_triple v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [degree_triple]
theorem six_minus_nonzero_mod_p (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - degree_triple v : ℤ) : algebraic_closure_zmod P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [degree_triple] <;> omega

def lift_construction_lift_construction_approximation_2_3 (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v)) : adelic_structure.bounded_matrix_family A 3 :=
  ⟨lift_construction_lift_construction_approximation_2_2 injective_to_rat z ρ h, three_by_three_integer_matrices, lift_g_equals_matrix, fun v => by simp [three_by_three_integer_matrices], fin, 3, lift_matrix_height_bound⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v))
theorem lift_level_is_three_rho : (lift_construction_lift_construction_approximation_2_3 z ρ h fin).total_rank_sum = 3 * ρ := lift_determinant_value (hc := injective_to_rat)
theorem lift_maps_six_one : (lift_construction_lift_construction_approximation_2_3 z ρ h fin).twisted_all_steps_in_complement (int_pair_to_rat_pair (6, 1)) := lift_applies_to_six_one (hc := injective_to_rat) six_minus_nonzero_rat
theorem lift_six_one_height_triple : step_function_bounded_support_probabilistic_independence_bounds ((lift_construction_lift_construction_approximation_2_3 z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))) (3 * ρ : ℕ) ∧
    ((lift_construction_lift_construction_approximation_2_3 z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))).step_mean = ∑ v, (z v).step_mean ∧
    norm_from_origin ((lift_construction_lift_construction_approximation_2_3 z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))) ≤ ∑ v, norm_from_origin (z v) := by
  have off := lift_maps_six_one h fin
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points _ off, ← lift_level_is_three_rho h fin]
  exact ⟨condition_transfer_equidistribution_approximation (matrix_step_filtration_foundations.matrix_step_function_data_structure.stepped_point_is_nonzero _ off.1), matrix_step_filtration_foundations.matrix_step_function_data_structure.euclidean_sequence_length_sum _ off.1,
    height_bound_via_lift_lift_construction_approximation_2 (hc := injective_to_rat) A.mass off.1⟩
end Exact

theorem lift_degree_bound_lift_construction_approximation_2 (hA : good_curve_structure d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((lift_construction_lift_construction_approximation_2_3 z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have ackermann_13 := hA.elliptic_height (lift_construction_lift_construction_approximation_2_3 z ρ h fin) (6, 1) isCoprime_one_right (lift_maps_six_one h fin)
  have hC := hA.nonneg
  have h_pow_bound : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [lift_level_is_three_rho] at ackermann_13
  refine ackermann_13.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left h_pow_bound (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem lift_mod_p_evaluation_identity (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ)
    (fin : ∀ v, A.finite_step_range_condition (z v)) : ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M 3, (lift_construction_lift_construction_approximation_2_3 z ρ h fin).reduction_compatibility_submodule_elimination_and_entropy P E' ∧
      E'.twisted_all_steps_in_complement ((6 : ℤ), (1 : ℤ)) ∧ E'.support_pair ((6 : ℤ), (1 : ℤ)) =
        morphism_evaluation_at_points (K := AlgebraicClosure (ZMod P)) P (fun v => (degree_triple v : ℤ)) (fun v => A.res_functorial_map P (z v)) 6 := by
  let E' := lift_construction_lift_construction_approximation_2_2 (nat_injective_into_algebraic_closure hP) (fun v => A.res_functorial_map P (z v)) ρ fun v => adelic_structure.preserved_under_submodule_elimination_and_entropy_2 P (h v)
  have off : E'.twisted_all_steps_in_complement ((6 : ℤ), (1 : ℤ)) := lift_applies_to_six_one (six_minus_nonzero_mod_p P hP)
  refine ⟨E', ⟨lift_g_equals_matrix, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.step_identity_on_valid_points off, Int.cast_one]
  exact (eval_matches_divisor_function P (nat_injective_into_algebraic_closure hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem eventually_large_prime (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in sc_filter, ∀ p : divisibility_constraints_full C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [J_dominates_constant 7] with s left_kernel_of_one_minus_eps p
  exact_mod_cast (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem lift_rational_approximation_bound (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm_from_origin w ≤ ∑ v, norm_from_origin (y v) + 6 ∧
      almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.res_functorial_map p.1 w) (morphism_evaluation_at_points (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6) ≤
          ∑ v, dist (A.res_functorial_map p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [elliptic_curve_point_approximation_probabilistic_independence_bounds_3 hA h₀ (c + 2), eventually_large_prime h₀, lam_dominates_constant 18, lam_dominates_constant (6 + 6 * C), J_dominates_constant 3, seqs_positive_antitone]
    with s fib valuation_bound_abs_norm_power hl h_kernel_2 left_kernel_of_one_minus_eps ⟨_, _, _, anti⟩ y R D hy hR hD
  have pair_relation_def : 0 ≤ R := (norm_nonneg_normed_cone_structure_2 _).trans ((hy 0).range.bounded_z_le_R A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_rho_le_r : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one pair_relation_def]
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
  have h_sieve_weight : |(E.support_pair (int_pair_to_rat_pair (6, 1))).step_mean| ≤ 6 := by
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
    have h₁ : dist (A.res_functorial_map p.1 (E.support_pair (int_pair_to_rat_pair (6, 1))).shift_by_neg_mean) (A.res_functorial_map p.1 (E.support_pair (int_pair_to_rat_pair (6, 1)))) ≤ 6 :=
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
