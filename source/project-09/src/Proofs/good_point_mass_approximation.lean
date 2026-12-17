module

public import Proofs.shear_matrix_embedding
public import Proofs.quasirandom_fiber_bounds
public import Proofs.sc_coefficient_bounds

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
open normed_smul_metric_space lattice_element_bounds_and_evaluations

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}

structure good_point_structure_projection_norm_quasirandom_bounds (d : entropy_structure A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.sc_nnreal 16
  high : (r : ℝ) * s.sc_nnreal 16 ≤ R + 3 * s.lam * s.t + s.sc_inv_lam_pow_c 16
  fin : A.finite_step_range_condition z₀
  digit_weight : step_function_periodic_bounded z₀ (s.sc_nnreal 16) (r * s.sc_nnreal 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.step_mean| ≤ 2 * s.sc_inv_lam_pow_c 16
  of_target : dist z₀ (y ⊞₂ epsilon_bound_v2 s.inverse_log_squared s.lam • G) ≤ 3 * s.sc_inv_lam_pow_c 16
  red : almost_every_def (s.sc_inv_lam_pow_c 16) fun p : divisibility_constraints_full C₀ s.J =>
    dist (A.res_functorial_map p.1 z₀) (A.res_functorial_map p.1 y ⊞₂ epsilon_bound_v2 s.inverse_log_squared s.lam • A.res_functorial_map p.1 G) ≤ 3 * s.sc_inv_lam_pow_c 16

theorem IsRat.is_rat_radius_nonneg_projection_norm_quasirandom_bounds_2 {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R :=
  (norm_nonneg_normed_cone_structure_2 y).trans (h.range.bounded_z_le_R A.mass).1

theorem exists_large_exponent_bound (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C₁ : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, good_point_structure_projection_norm_quasirandom_bounds d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', box⟩ := sum_rational_approximation hA h₀ 16
  refine ⟨c + C' + 2, ?_⟩
  filter_upwards [box, eventually_c_le_t 5, lam_dominates_poly_in_t 2 1, eventually_c_le_lam 4, J_dominates_poly_in_lam 2 (c + 1), eventually_c_le_J 1, seqs_positive_antitone]
    with s box ht hl hypothesis_14 left_kernel_of_one_minus_eps hJ₁ anti y G R D hy hG hR hD
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := sc_bound (zero_le_one.trans l₁) (by linarith)
  have power_2 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have linear_combination_problem_instance_parameters : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (epsilon_bound_v2 s.inverse_log_squared s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have box_set : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (epsilon_bound_v2 s.inverse_log_squared s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, of_target, red⟩ := box y _ R _ D _ hy (hG.smul hA (epsilon_bound_v2 s.inverse_log_squared s.lam)) (hR.trans (power_2 (by norm_num)))
    (range.trans (box_set.trans (power_2 (by norm_num)))) (hD.trans linear_combination_problem_instance_parameters) (height.trans (left_kernel_of_one_minus_eps.trans linear_combination_problem_instance_parameters))
  have pos : 0 < s.sc_inv_lam_pow_c 16 := anti.2.2.1 16
  have one : s.sc_inv_lam_pow_c 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.is_rat_radius_nonneg_projection_norm_quasirandom_bounds_2 hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.sc_inv_lam_pow_c 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.sc_inv_lam_pow_c 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.sc_inv_lam_pow_c 16 ≤ R + 3 * s.lam * s.t + s.sc_inv_lam_pow_c 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, digit_weight, ht', decode_integer_from_nat, mean⟩ := hw.quantize_step hA pos (R' := r * s.sc_inv_lam_pow_c 16) (by nlinarith)
  rw [← eta_lam_product_formula (zero_le_one.trans l₁)] at low digit_weight
  refine ⟨r, z₀, low, (eta_lam_product_formula (zero_le_one.trans l₁) 16).symm ▸ high, fin, digit_weight, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [power_2 (show c + 1 ≤ c + C' + 1 by omega), power_2 (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ epsilon_bound_v2 s.inverse_log_squared s.lam • G)]
  · rw [adelic_structure.proj_smul_x] at hp
    linarith [dist_triangle (A.res_functorial_map p.1 z₀) (A.res_functorial_map p.1 w) (A.res_functorial_map p.1 y ⊞₂ epsilon_bound_v2 s.inverse_log_squared s.lam • A.res_functorial_map p.1 G),
      map_is_lipschitz_one_lattice_configuration_box_element p.1 z₀ w]

theorem mass_construction_bound (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in sc_filter, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.sc_J_pow_floor C₀ + 1) → equiv_relabeling_as_monodromy_matrix) (σ : Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)), A.finite_step_range_condition z₀ →
    step_function_periodic_bounded z₀ (s.sc_nnreal 16) (r * s.sc_nnreal 16) → (r : ℝ) * s.sc_nnreal 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (fin_succ_cast_to_field ℚ ∘ σ) →
    A.finite_step_range_condition (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.sc_nnreal 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.sc_nnreal 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    almost_every_def (s.sc_inv_lam_pow_c 21) fun p : divisibility_constraints_full C₀ s.J => Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : algebraic_closure_zmod p.1) ≠ fin_succ_cast_to_field _ (σ v)) →
      dist (A.res_functorial_map p.1 (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.sc_nnreal 16) r (fun i => g i • z₀) σ x))
        (scaled_frame_vector_probabilistic_independence_bounds_2 (A.res p.1).mass (fin_succ_cast_to_field _) (s.sc_nnreal 16) r (fun i => g i • A.res_functorial_map p.1 z₀) σ x) ≤ s.sc_inv_lam_pow_c 21 := by
  filter_upwards [elliptic_curve_point_approximation_probabilistic_independence_bounds_4 hA h₀ 21, sc_eventual_bounds h₀, eventually_c_le_lam 2, eventually_c_le_lam (4 * C), J_dominates_poly_in_lam 1 16, eventually_c_le_J 1, seqs_positive_antitone]
    with s fib sizes hl hC left_kernel_of_one_minus_eps hJ₁ anti r z₀ g σ fin digit_weight hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.sc_nnreal 16 := by rw [← NNReal.coe_pos, eta_lam_product_formula l₀.le]; exact anti.2.2.1 16
  have one : (s.sc_nnreal 16 : ℝ) ≤ 1 := by rw [eta_lam_product_formula l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨iterate_set_finite, ht⟩ := exists_point_in_A_with_bounded_diameter g hA pos fin digit_weight h
  refine ⟨iterate_set_finite, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.sc_nnreal 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := scaled_partition_preserves_mass_and_diameter_sum g (σ := σ) hA pos fin digit_weight
  obtain ⟨E, hE, hH, hg⟩ := exists_embedding_with_prescribed_vertices h h₁
  have total_rank_sum : E.total_rank_sum = 2 * r := by simp [hE, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, build_frame_data_probabilistic_independence_bounds_2]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.sc_nnreal 16 : ℝ) * s.lam ^ 16 = 1 := by rw [eta_lam_product_formula l₀.le]; exact sc_coefficient_shift l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (reduction_preserves_mass_distance_bound g p.1 h h' hE hg hp x hx).trans ?_
  · rw [total_rank_sum, pow_succ']
    push_cast
    gcongr
  · rw [total_rank_sum, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one

theorem truncated_statement_field_lemma {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : admissible_structure_entropy_decomposition_determinant K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → equiv_relabeling_as_monodromy_matrix) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := scaled_frame_vector_probabilistic_independence_bounds_2 W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      norm_from_origin z₀ ^ 2 - norm_from_origin (ξ 0) ^ 2 + 2 * (norm_from_origin (ξ 0) ^ 2 - 𝔼 i, inner_product_form (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = norm_from_origin z₀ ^ 2 + norm_from_origin (ξ 0) ^ 2 - 2 * inner_product_form (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq (g i • z₀), smul_invariant_pairing, dist_self_eq_norm_sq, approximation_val_independent_of_s W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

theorem multiplicative_g_dist_bound (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1) {g : ℕ → equiv_relabeling_as_monodromy_matrix}
    (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F) (index_map_x : algebraic_closure_zmod P → (A.res P).M.F)
    (c : Fin k → algebraic_closure_zmod P) {δ : ℝ} (h : ∀ x : ℕ, (∀ v, (x : algebraic_closure_zmod P) ≠ c v) → dist (A.res_functorial_map P (ξ x)) (index_map_x x) ≤ δ) :
    dist (g P • A.res_functorial_map P z₀) (A.res_functorial_map P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', off, e, sum⟩ := pair_avoiding_forbidden_values (K := algebraic_closure_zmod P) P P.2.pos hk hm c
    fun i => dist (g (i + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i))
  have T_r_determine_point : (((i' : ℕ) + 1 : ℕ) : algebraic_closure_zmod P) = (((i : ℕ) + 1 : ℕ) : algebraic_closure_zmod P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P : ℕ), CharP.cast_eq_zero (algebraic_closure_zmod P) P, add_zero]
  have h₁ : dist (A.res_functorial_map P (ξ (fin_succ_cast_to_field ℚ i))) (index_map_x _) ≤ δ := h _ off
  have h₂ : dist (A.res_functorial_map P (ξ (fin_succ_cast_to_field ℚ i'))) (index_map_x _) ≤ δ := h _ (T_r_determine_point ▸ off)
  have d₁ := map_is_lipschitz_one_lattice_configuration_box_element P (ξ (fin_succ_cast_to_field ℚ i)) (g (i + 1) • z₀)
  have d₂ := map_is_lipschitz_one_lattice_configuration_box_element P (g (i' + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i'))
  have shift : dist (g (i' + 1) • A.res_functorial_map P z₀) (g (i + 1) • A.res_functorial_map P z₀) = dist (g P • A.res_functorial_map P z₀) (A.res_functorial_map P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, _root_.dist_smul]
  rw [T_r_determine_point] at h₂
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_2, dist_comm (ξ _)] at d₁
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_2] at d₂
  have t₁ := dist_triangle4 (g (i' + 1) • A.res_functorial_map P z₀) (A.res_functorial_map P (ξ (fin_succ_cast_to_field ℚ i'))) (index_map_x ((i : ℕ) + 1 : ℕ))
    (g (i + 1) • A.res_functorial_map P z₀)
  have t₂ := dist_triangle_left (index_map_x ((i : ℕ) + 1 : ℕ)) (g (i + 1) • A.res_functorial_map P z₀) (A.res_functorial_map P (ξ (fin_succ_cast_to_field ℚ i)))
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
