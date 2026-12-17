module

public import Proofs.equidistribution_box_approximation
import Proofs.entropy_step_convolution_2
import Proofs.projection_orth_decomp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
open normed_smul_metric_space
section Data
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
def lift_construction_lift_construction_approximation_2_4 (hc : Function.Injective fun i => ((degree_triple i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) : matrix_step_filtration_foundations.matrix_step_function_data_structure M 3 where
  g v := matrix_step_filtration_foundations.matrix_from_fin3 (((degree_triple v : ℤ) : K) : OnePoint K)
  det _ := shear_matrix_det_one _
  reduced_matrix_construction := shear_rows_pairwise_independent hc
  z := z
  R _ := ρ
  int := h
variable {hc : Function.Injective fun i => ((degree_triple i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ}
  {h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ}
theorem lift_radius_equals_three_rho : (lift_construction_lift_construction_approximation_2_4 hc z ρ h).total_rank_sum = 3 * ρ := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, lift_construction_lift_construction_approximation_2_4]
def three_by_three_integer_matrices (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(degree_triple v : ℤ); 0, 1]
theorem lift_generator_formula (v : Fin 3) : (lift_construction_lift_construction_approximation_2_4 hc z ρ h).g v = matrix_map_int_to_ring K (three_by_three_integer_matrices v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lift_construction_lift_construction_approximation_2_4, three_by_three_integer_matrices, shear_matrix_eq, matrix_map_int_to_ring]
theorem lift_matrix_height_bound (v : Fin 3) : matrix_max_abs_entry (three_by_three_integer_matrices v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [three_by_three_integer_matrices, degree_triple]
theorem pair_six_one_nonzero_lift_construction_approximation_2_3 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]
theorem lift_six_one_property (reduction_coordinate_height_dichotomy : ∀ v, ((6 - degree_triple v : ℤ) : K) ≠ 0) :
    (lift_construction_lift_construction_approximation_2_4 hc z ρ h).twisted_all_steps_in_complement (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨pair_six_one_nonzero_lift_construction_approximation_2_3, fun v => by simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, lift_construction_lift_construction_approximation_2_4, shear_matrix_eq, sub_eq_add_neg] using reduction_coordinate_height_dichotomy v⟩
theorem integrality_transfer {y : M.F} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : step_function_threshold_probabilistic_independence_bounds y ρ := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have lt : (ρ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h.1 a, ← h.2.2]
  exact y.anti (by exact_mod_cast lt)
theorem height_bound_lift_lift_construction_approximation_2 [Infinite K] (hM : M.top_val = 1) {p : K × K} (hp : p ≠ 0) :
    norm_from_origin ((lift_construction_lift_construction_approximation_2_4 hc z ρ h).mk_step_function_data.support_pair p) ≤ ∑ v, norm_from_origin (z v) := by
  have is_step_fn_filtration : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (0 : M.F) 0 :=
    ⟨fun a => by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, Int.ceil_le], by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset],
      by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]⟩
  let D₀ : matrix_step_filtration_foundations.matrix_step_function_data_structure M 3 := { lift_construction_lift_construction_approximation_2_4 hc z ρ h with
    z := fun _ => 0, R := fun _ => 0, int := fun _ => is_step_fn_filtration }
  obtain ⟨e, top, bot⟩ : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (D₀.mk_step_function_data.support_pair p) 0 := by
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, D₀] using D₀.bound_at_infinity hp
  simp only [Nat.cast_zero, neg_zero, zero_add] at top bot
  have zero : D₀.mk_step_function_data.support_pair p = 0 := step_function_structure_entropy_decomposition_determinant.ext <| funext fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs with ha
    · exact top_le_iff.1 (top ▸ (D₀.mk_step_function_data.support_pair p).anti ha)
    · have : (0 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast not_le.1 ha)
      rw [e a]
      have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ⌈a⌉ by omega)
      exact le_bot_iff.1 (bot ▸ (D₀.mk_step_function_data.support_pair p).anti one)
  have minimizer_stability := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (lift_construction_lift_construction_approximation_2_4 hc z ρ h) D₀ rfl p hp
  rw [zero] at minimizer_stability
  simpa [norm_from_origin, D₀, lift_construction_lift_construction_approximation_2_4] using minimizer_stability
end Data
theorem dist_eq_abs_val {L : Type*} [valued_complete_lattice L] (hL : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist x.is_rat_of x = |x.step_mean| := by
  have sq := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hL x.is_rat_of x
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hL, dist_self, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}
theorem lift_proj_commutes (P) (y : A.M.F) : A.field_map P y.is_rat_of = (A.field_map P y).is_rat_of := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, (restriction_preserves_invariants P y).1]; rfl
theorem int_to_rat_injective : Function.Injective fun i => ((degree_triple i : ℤ) : ℚ) := by
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [degree_triple] at e
theorem six_minus_embedding_nonzero_rat (v : Fin 3) : ((6 - degree_triple v : ℤ) : ℚ) ≠ 0 := by
  fin_cases v <;> norm_num [degree_triple]
theorem six_minus_embedding_nonzero_mod_p (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) :
    ((6 - degree_triple v : ℤ) : algebraic_closure_zmod P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) P.1]
  have pos : (0 : ℤ) < 6 - degree_triple v := by fin_cases v <;> simp [degree_triple]
  exact fun d => by have := Int.le_of_dvd pos d; omega
def lift_construct_triple (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v)) :
    matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A 3 :=
  ⟨lift_construction_lift_construction_approximation_2_4 int_to_rat_injective z ρ h, three_by_three_integer_matrices, lift_generator_formula, fun v => by simp [three_by_three_integer_matrices], fin, 3, lift_matrix_height_bound⟩
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v))
theorem lift_level_is_three_rho : (lift_construct_triple z ρ h fin).total_rank_sum = 3 * ρ := lift_radius_equals_three_rho (hc := int_to_rat_injective)
theorem lift_maps_six_one : (lift_construct_triple z ρ h fin).twisted_all_steps_in_complement (int_pair_to_rat_pair (6, 1)) := lift_six_one_property (hc := int_to_rat_injective) six_minus_embedding_nonzero_rat
theorem lift_triple_properties : step_function_threshold_probabilistic_independence_bounds ((lift_construct_triple z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))) (3 * ρ : ℕ) ∧
    ((lift_construct_triple z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))).step_mean = ∑ v, (z v).step_mean ∧
    norm_from_origin ((lift_construct_triple z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))) ≤ ∑ v, norm_from_origin (z v) := by
  have off := lift_maps_six_one h fin
  rw [← (lift_construct_triple z ρ h fin).step_id_on_valid off]
  have range := integrality_transfer ((lift_construct_triple z ρ h fin).bound_at_infinity off.1)
  rw [lift_level_is_three_rho] at range
  exact ⟨range, (lift_construct_triple z ρ h fin).equals_sum off.1, height_bound_lift_lift_construction_approximation_2 (hc := int_to_rat_injective) A.mass off.1⟩
end Exact
theorem lift_triple_discrepancy_bound (hA : good_curve_structure d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ)
    (fin : ∀ v, A.finite_step_range_condition (z v)) {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((lift_construct_triple z ρ h fin).support_pair (int_pair_to_rat_pair (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have law := hA.elliptic_height (lift_construct_triple z ρ h fin) (6, 1) isCoprime_one_right (lift_maps_six_one h fin)
  have H : ((lift_construct_triple z ρ h fin).H : ℝ) = 3 := by simp [lift_construct_triple]
  rw [H, lift_level_is_three_rho, show ht (6, 1) = Real.log 6 by simp [ht]] at law
  push_cast at law hr
  have choice_H_plus_one_le_2_b := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
  have lx := Real.log_le_self (show (0 : ℝ) ≤ 2 * 3 * (3 * ρ) by positivity)
  have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * ρ) hr 2
  have real_inequality_convexity : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have t1 : (3 * ρ : ℝ) ^ 2 * Real.log 6 ≤ 6 * r ^ 3 := by
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)]
  have t2 : (3 * ρ : ℝ) ^ 2 * Real.log (2 * 3 * (3 * ρ)) ≤ 6 * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left lx (sq_nonneg (3 * ρ : ℝ))]
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_left t2 hA.nonneg
  have node_field_element : ∑ v, d.D ((lift_construct_triple z ρ h fin).z v) = ∑ v, d.D (z v) := rfl
  linarith
private theorem int_to_mod_p_injective (P : Nat.Primes) (hP : 7 ≤ P.1) :
    Function.Injective fun i => ((degree_triple i : ℤ) : algebraic_closure_zmod P) := fun i j e => by
  have d : ((degree_triple i - degree_triple j : ℤ) : algebraic_closure_zmod P) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact e
  rw [CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) P.1] at d
  have b : ∀ i, degree_triple i ≤ 3 := by decide
  have := Int.eq_zero_of_abs_lt_dvd d (by have := b i; have := b j; rw [abs_lt]; omega)
  exact (by decide : Function.Injective degree_triple) (by omega)
theorem lift_mod_p_existence (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ}
    (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ) (fin : ∀ v, A.finite_step_range_condition (z v)) :
    ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M 3, (lift_construct_triple z ρ h fin).matrix_family_local_compat P E' ∧
      E'.twisted_all_steps_in_complement ((6 : ℤ), (1 : ℤ)) ∧ E'.support_pair ((6 : ℤ), (1 : ℤ)) =
        one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod P)) P (fun v => (degree_triple v : ℤ))
          (fun v => A.field_map P (z v)) 6 := by
  have : Fact P.1.Prime := ⟨P.2⟩
  have hc := int_to_mod_p_injective P hP
  have int : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.field_map P (z v)) ρ := fun v =>
    have r := (field_ext_map_preserves_and P (δ := 0)).1 (integrality_transfer (h v))
    ⟨fun a => congrArg (A.red P) ((h v).1 a), r.1, r.2 _ (by linarith)⟩
  have off := lift_six_one_property (hc := hc) (z := fun v => A.field_map P (z v)) (h := int) (six_minus_embedding_nonzero_mod_p P hP)
  refine ⟨lift_construction_lift_construction_approximation_2_4 hc _ ρ int, ⟨lift_generator_formula, fun v => rfl, rfl⟩, off, ?_⟩
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ off, Int.cast_one]
  exact (weighted_sum_equals_height P hc (A.res P).mass (lift_construction_lift_construction_approximation_2_4 hc _ ρ int) (fun v => rfl) 6).symm
theorem eventually_primes_geq_seven (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ p : divisibility_constraints_full C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [J_eventually_ge_const 7] with s left_kernel_of_one_minus_eps p
  exact_mod_cast (left_kernel_of_one_minus_eps.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1) : (7 : ℝ) ≤ p.1.1)
theorem lift_main_approximation_lift_construction_approximation_2_3 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm_from_origin w ≤ ∑ v, norm_from_origin (y v) + 6 ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.field_map p.1 w) (one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6) ≤
          ∑ v, dist (A.field_map p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [elliptic_curve_point_approximation_probabilistic_independence_bounds_5 hA h₀ (c + 1), eventually_primes_geq_seven h₀, lam_eventually_ge_const ((6 + 6 * C) * 12 ^ 3 + 100),
    J_eventually_ge_const 2, eventually_positive_antitone_sequences_probabilistic_independence_bounds] with s fib valuation_bound_abs_norm_power hl left_kernel_of_one_minus_eps ⟨_, _, _, anti⟩ y R D hy hR hD
  have C0 := hA.nonneg
  have L1 : 100 ≤ s.lam := by nlinarith
  have good_point_analytic_differentiability : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have pair_relation_def : 0 ≤ R := (hy 0).range.ball_radius_nonneg_probabilistic_independence_bounds_3 (submodule_index_one A)
  have galois_group_representation : R + 2 * 1 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil R]
  have ceil_bound : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ R + 3 := by push_cast; linarith [Nat.ceil_lt_add_one pair_relation_def]
  generalize ⌈R⌉₊ + 2 = ρ at galois_group_representation ceil_bound
  choose z cubic_polynomial_log_height_main_inequality substitution_preserves_property h_structure nz h_decode_integer using fun v => (hy v).quantize_step hA one_pos galois_group_representation
  have int : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) ρ := fun v =>
    ⟨fun a => by simpa using (substitution_preserves_property v).1 a, (substitution_preserves_property v).2.1, (substitution_preserves_property v).2.2 _ (by linarith)⟩
  obtain ⟨integer_interval_from_radius, mean, y_common_value⟩ := lift_triple_properties int cubic_polynomial_log_height_main_inequality
  set F := (lift_construct_triple z ρ int cubic_polynomial_log_height_main_inequality).support_pair (int_pair_to_rat_pair (6, 1)) with hF
  have h_step_mean_bound_2 : |F.step_mean| ≤ 6 := by
    rw [mean, Fin.sum_univ_three]
    linarith [abs_add_three (z 0).step_mean (z 1).step_mean (z 2).step_mean, h_decode_integer 0, h_decode_integer 1, h_decode_integer 2]
  have nonvanishing_exists : ∀ v, norm_from_origin (z v) ≤ norm_from_origin (y v) + 2 := fun v => by
    unfold norm_from_origin; linarith [nz v, dist_triangle (z v) (y v) 0]
  have h_degree_bound_37 := lift_triple_discrepancy_bound hA int cubic_polynomial_log_height_main_inequality (r := 12 * s.lam ^ c) (by linarith) (by push_cast; linarith)
  have lambda_at_least_100 : (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 ≤ s.lam ^ (3 * c + 1) :=
    calc (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 = (6 + 6 * C) * 12 ^ 3 * s.lam ^ (3 * c) := by ring
      _ ≤ s.lam * s.lam ^ (3 * c) := by gcongr; linarith
      _ = s.lam ^ (3 * c + 1) := by ring
  have up : 100 * s.lam ^ c ≤ s.lam ^ (c + 1) := by rw [pow_succ]; nlinarith
  have H : ((lift_construct_triple z ρ int cubic_polynomial_log_height_main_inequality).H : ℝ) = 3 := by simp [lift_construct_triple]
  have density_zero_filter := fib (lift_construct_triple z ρ int cubic_polynomial_log_height_main_inequality) (by rw [lift_level_is_three_rho]; push_cast; linarith)
    (by rw [H, lift_level_is_three_rho]; push_cast
        linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * 3 * (3 * ρ))])
    (show ∑ v, d.D (z v) ≤ s.J ^ 4 by
      rw [Fin.sum_univ_three]; nlinarith [h_structure 0, h_structure 1, h_structure 2, pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 3])
  refine ⟨F.is_rat_of, (IsRat.is_rat_of hA (matroid_structure_entropy_decomposition_determinant_3.field_element_property _ cubic_polynomial_log_height_main_inequality _) integer_interval_from_radius).mono (by rw [← hF]; push_cast; linarith)
    (by rw [Fin.sum_univ_three] at h_degree_bound_37; linarith [h_structure 0, h_structure 1, h_structure 2]), ?_,
    density_zero_filter.mono (anti (Nat.le_succ c)) fun p hp yb => ?_⟩
  · rw [Fin.sum_univ_three] at y_common_value ⊢
    linarith [nonvanishing_exists 0, nonvanishing_exists 1, nonvanishing_exists 2, step_function_structure_entropy_decomposition_determinant.le_R (submodule_index_one A) F]
  have : Fact p.1.1.Prime := ⟨p.1.2⟩
  obtain ⟨E', red, off, eq⟩ := lift_mod_p_existence p.1 (valuation_bound_abs_norm_power p) int cubic_polynomial_log_height_main_inequality
  have Z_satisfies_relation : dist (A.field_map p.1 F) (E'.support_pair ((6 : ℤ), (1 : ℤ))) ≤ s.sc_inv_lam_pow_c (c + 1) := hp E' red (6, 1) off
  have minimizer_stability := lipschitz_bound_probabilistic_independence_bounds p.1 (int_to_mod_p_injective p.1 (valuation_bound_abs_norm_power p)) (fun v => A.field_map p.1 (z v)) yb 6
  have char_zero_extension := dist_eq_abs_val (show top_val ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
    (A.field_map p.1 F)
  rw [(restriction_preserves_invariants p.1 F).1] at char_zero_extension
  rw [eq] at Z_satisfies_relation
  have partial_unit_update : ∀ v, dist (A.field_map p.1 (z v)) (yb v) ≤ dist (A.field_map p.1 (y v)) (yb v) + 2 := fun v => by
    linarith [dist_triangle (A.field_map p.1 (z v)) (A.field_map p.1 (y v)) (yb v), restriction_is_contraction p.1 (z v) (y v),
      nz v]
  have ti1 : s.sc_inv_lam_pow_c (c + 1) ≤ 1 := (anti (Nat.zero_le _)).trans (by simp [Sc.sc_inv_lam_pow_c])
  rw [lift_proj_commutes, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at minimizer_stability
  linarith [dist_triangle4 (A.field_map p.1 F).is_rat_of (A.field_map p.1 F) (one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod p.1))
    p.1 (fun v => (degree_triple v : ℤ)) (fun v => A.field_map p.1 (z v)) 6)
    (one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (degree_triple v : ℤ)) yb 6), partial_unit_update 0, partial_unit_update 1, partial_unit_update 2]
end entropy_decomposition_determinant.probabilistic_independence_bounds.Lift
