module

public import Proofs.diagram_dual_map_bounds
public import Proofs.empty_module_14

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds

theorem perturbed_centroid_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : normed_smul_metric_space.p_adic_norm_formula h ≤ k * r) (hz : normed_smul_metric_space.p_adic_norm_formula z = r) (fin_sum_inclusion : k * r ^ 2 - e ≤ normed_smul_metric_space.fin_sum_inclusion h z) (Z_satisfies_relation : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ normed_smul_metric_space.fin_sum_inclusion u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have hr : 0 ≤ r := hz ▸ normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cc : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / k := by simp
  have minimizer_stability := normed_smul_metric_space.cross_inner_product_approx z h u
  rw [hz, normed_smul_metric_space.hermitian_trace_form_symmetric z h, normed_smul_metric_space.hermitian_trace_form_symmetric z u] at minimizer_stability
  have hd : dist h u ≤ δ := by rwa [dist_comm]
  refine ⟨by nlinarith [(abs_le.1 minimizer_stability).2, mul_le_mul_of_nonneg_left hd hr], ?_⟩
  have d1 : dist ((k : ℝ≥0)⁻¹ • u) ((k : ℝ≥0)⁻¹ • h) ≤ δ / k := by
    rw [normed_smul_metric_space.dist_smul_nnreal, cc]
    calc 1 / (k : ℝ) * dist u h = dist u h / k := by ring
      _ ≤ δ / k := by gcongr
  have d2 : dist ((k : ℝ≥0)⁻¹ • h) z ^ 2 ≤ 2 * e / k := by
    have cross_term_bound_bilinear_form_roots := normed_smul_metric_space.bracket_group_invariant (k : ℝ≥0)⁻¹ 1 h z
    rw [one_smul, NNReal.coe_one, mul_one] at cross_term_bound_bilinear_form_roots
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_smul_nnreal, cross_term_bound_bilinear_form_roots, hz, cc]
    have a0 : 0 ≤ 1 / (k : ℝ) * normed_smul_metric_space.p_adic_norm_formula h := mul_nonneg (by positivity) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 h)
    have a1 : 1 / (k : ℝ) * normed_smul_metric_space.p_adic_norm_formula h ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
      linarith [mul_comm (k : ℝ) r]
    have a2 := pow_le_pow_left₀ a0 a1 2
    have a3 := mul_le_mul_of_nonneg_left fin_sum_inclusion (show (0 : ℝ) ≤ 1 / k by positivity)
    have a_le_t_minus_invR_times_J_with_Q : 1 / (k : ℝ) * (k * r ^ 2 - e) = r ^ 2 - e / k := by field_simp
    linarith [show 2 * e / k = 2 * (e / k) by ring]
  have d3 : dist ((k : ℝ≥0)⁻¹ • h) z ≤ √(2 * e / k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt d2)
  exact (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add d1 d3)

abbrev negated_fin_embedding (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem determinant_expansion_single_entry {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = matrix_map_int_to_ring K (negated_fin_embedding N)) (s₁ s₂ : ℤ) : D.linear_combination_of_evaluations v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, hg]
  simp [matrix_map_int_to_ring, negated_fin_embedding]
  ring

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n k : ℕ}

theorem zmod_reduction_compat (hn : 0 < n) (x : ℤ) : reduce_mod_p_measure_minkowski_constructions (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [reduce_mod_p_measure_minkowski_constructions, ← ZMod.cast_eq_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem zmod_unit_injective : Function.Injective (embed_zmod_to_algebraic_closure (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem evaluation_norm_equality {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : minkowski_functional_axioms ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) (h_k_exists_3 : proper_analytic_action_data fun ω α => E' α ω) (a) :
    normed_smul_metric_space.p_adic_norm_formula (ζ E a) = normed_smul_metric_space.p_adic_norm_formula (ζ E' a) := by
  have h1 := h.gram E a a hE
  have h2 := h.gram E' a a h_k_exists_3
  rw [← h2] at h1
  simp only [normed_smul_metric_space.fin_sum_inclusion, dist_self] at h1
  have n1 : 0 ≤ normed_smul_metric_space.p_adic_norm_formula (ζ E a) := dist_nonneg
  have shift_two : 0 ≤ normed_smul_metric_space.p_adic_norm_formula (ζ E' a) := dist_nonneg
  nlinarith [sq_nonneg (normed_smul_metric_space.p_adic_norm_formula (ζ E a) - normed_smul_metric_space.p_adic_norm_formula (ζ E' a)),
    sq_nonneg (normed_smul_metric_space.p_adic_norm_formula (ζ E a) + normed_smul_metric_space.p_adic_norm_formula (ζ E' a))]

omit [NeZero p] in
theorem determinant_vandermonde_formula (D : matrix_step_filtration_foundations.matrix_step_function_data_structure W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = matrix_map_int_to_ring _ (negated_fin_embedding (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.bounded_prime_predicate (s₁, s₂)) :
    D.box_sum_over_finite_set (s₁, s₂) = mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) D.z (embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / s₂)) := by
  have hnd : Function.Injective fun v => embed_zmod_to_algebraic_closure (p := p) (N v : ZMod p) := zmod_unit_injective.comp hN
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid D off, mackey_prime_characteristic, probabilistic_independence_bounds.zeta_equals_divisor_eval_general p _ _ _ D (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
    (fun w => by simp) (fun v => ?lin) (fun v => (hnd.extend_apply _ _ v).symm)]
  case lin =>
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, hg]
    simp [matrix_map_int_to_ring, negated_fin_embedding, embed_zmod_to_algebraic_closure, matrix_step_filtration_foundations.scaled_y0]
  have hc : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).2 h₂
  have key := matrix_step_filtration_foundations.shift_under_embedding D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]) (by simp) (matrix_step_filtration_foundations.scaled_y0 (embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / s₂))) _ hc
  simp only [Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at key
  rw [← key]
  congr 1
  simp only [embed_zmod_to_algebraic_closure, map_div₀, map_intCast]
  simp [matrix_step_filtration_foundations.scaled_y0, Prod.smul_mk, mul_div_cancel₀ _ hc]

end Field

theorem distance_bound_vandermonde {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {N : Fin k → ℤ} (hg : ∀ v, E.parameterized_level_map v = negated_fin_embedding (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (transformed_cubic : ∀ E', E.matrix_family_local_compat P E' → E'.bounded_prime_predicate (s₁, s₂) → dist (A.field_map P (E.box_sum_over_finite_set (imag_det_def (s₁, s₂)))) (E'.box_sum_over_finite_set (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.field_map P (E.box_sum_over_finite_set (imag_det_def (s₁, s₂)))) (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P))
      (fun v => A.field_map P (E.z v)) (embed_zmod_to_algebraic_closure ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have nat_poly_bound_growth_bound_predicates : Pairwise fun v w =>
      ¬((P : ℕ) : ℤ) ∣ E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 := by
    intro v w hvw hd
    apply hvw (hN _)
    rw [hg, hg] at hd
    simp [negated_fin_embedding] at hd
    show ((N v : ℤ) : ZMod P) = N w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rw [show N w - N v = -(-N w + N v) by ring]
    exact dvd_neg.2 hd
  obtain ⟨E', h_k_exists_3⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P nat_poly_bound_growth_bound_predicates
  have h_next_n_formula : ∀ v, E'.g v = matrix_map_int_to_ring _ (negated_fin_embedding (N v)) := fun v => by rw [h_k_exists_3.1 v, hg]
  have off : E'.bounded_prime_predicate ((s₁ : algebraic_closure_zmod P), (s₂ : algebraic_closure_zmod P)) := by
    refine ⟨fun h0 => h₂ ?_, fun v => ?_⟩
    · have h' : algebraMap (ZMod P) (algebraic_closure_zmod P) (s₂ : ZMod P) = 0 := by
        rw [map_intCast]
        simpa using congrArg Prod.snd h0
      exact (map_eq_zero _).1 h'
    · rw [determinant_expansion_single_entry E' (h_next_n_formula v)]
      rw [← map_intCast (algebraMap (ZMod P) (algebraic_closure_zmod P))]
      exact (map_ne_zero _).2 (h₁ v)
  have key := transformed_cubic E' h_k_exists_3 off
  rwa [determinant_vandermonde_formula (W := A.res P) E' h_next_n_formula hN h₂ off, show E'.z = _ from funext h_k_exists_3.2.1] at key

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
