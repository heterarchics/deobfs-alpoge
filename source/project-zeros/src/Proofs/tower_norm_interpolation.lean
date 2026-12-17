module

public import Proofs.convolution_shift_compat
import Proofs.stochastic_independence
import Proofs.evaluation_bound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
open normed_smul_metric_space renaming_stabilizer_and_projections
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η l : ℝ}

theorem distance_scaling_convolution_shift_and_tower_norm_bounds (x y : modular_function_space W n) {α : ℝ} (hα : 0 ≤ α) (E : product_finite_type → ZMod (p ^ n)) :
    metric_convex_combination α (x E) (y E) = matrix_patch x y α.toNNReal E := by
  rw [metric_convex_combination, matrix_patch, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

theorem scale_one_gives_second (x y : modular_function_space W n) : matrix_patch x y 1 = y := funext fun E => by simp [matrix_patch]

theorem pair_sum_bound {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    ∃ E' : product_finite_type → ZMod (p ^ n), uniform_random_variable (shifted_pair E E') := by
  obtain ⟨E', h_k_exists_2, hind⟩ := exists_independent_rename (ZMod (p ^ n)) hE.1
  exact ⟨E', indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_k_exists_2, hind.symm⟩⟩

variable [W.IsDense] {D : dense_data_structure W}

theorem base_case_norm_bound (D : dense_data_structure W) (hp : 3 ≤ p) : subgaussian_moment_bound (0 : W.M.F) := by
  simpa using D.lift_pair_integrality hp
    (a_measurable (Fact.out : p.Prime).two_le (σ := Empty) Function.Embedding.ofIsEmpty) 0 (·.elim)

theorem orthogonal_decomposition_sq {x y : modular_function_space W n} (hx : eqv_and_measurable_structure x) (hy : Eqv y) {E₁ E₂ : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (s : ℤ) :
    norm_from_origin (x (span_scaled_element E₁ E₂ s) ⊞₂ y E₂) ^ 2 = norm_from_origin (x E₁) ^ 2 + norm_from_origin (y E₂) ^ 2 := by
  obtain ⟨hL, h₂, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE s)
  have key := (pythagorean_indep_families hind (hx.apply_satisfies _ hL) (fun q _ => (zero_cone_shift_subtraction_properties q).le)
    (by simpa using hx.apply_satisfies _ hL) (hx.eqv.span_implies hL) (fixed_set_of_cocycle_nonempty_closed _).1.zero (hy.span_implies h₂)
    (fixed_set_of_cocycle_nonempty_closed _).1.zero).1
  have e := equiv_map_invariant_on_independent hx.eqv hL (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).1
  simp only [op_zero_right, norm_from_origin] at key e ⊢; rw [key, e]

variable (T : bounded_lattice_hom_structure D n η l) {j : ℕ}

theorem tower_element_norm_property (hp : 3 ≤ p) (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    subgaussian_moment_bound (T.G j E) := by
  obtain ⟨E', h_k_exists_2⟩ := pair_sum_bound hE
  rcases hj.lt_or_eq with h | rfl
  · simpa [matrix_patch] using (T.lift_pair_integrality j h 0 zero_le_one E E' h_k_exists_2).1
  · cases j with
    | zero => rw [T.G_at_zero_vanishes]; exact base_case_norm_bound D hp
    | succ m => simpa [scale_one_gives_second] using (T.lift_pair_integrality m m.lt_succ_self 1 le_rfl E E' h_k_exists_2).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem interpolation_bound_convolution_shift_and_tower_norm_bounds (h : valid_params_probabilistic_independence_bounds p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable E) : subgaussian_moment_bound (metric_convex_combination α (T.G j E) (T.G (j + 1) E)) ∧
      norm_from_origin (metric_convex_combination α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * log_ratio_expr η ∧
      dist (metric_convex_combination α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * log_ratio_expr η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.interpolation_inner_product j hj _ ha _ ha E hE
  have m1 := T.interpolation_inner_product j hj _ ha 1 le_rfl E hE
  have o := T.interpolation_inner_product j hj 1 le_rfl 1 le_rfl E hE
  rw [scale_one_gives_second] at m1 o
  rw [distance_scaling_convolution_shift_and_tower_norm_bounds _ _ hα.1, dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, m, m1, o, Real.coe_toNNReal _ hα.1]
  refine ⟨(T.lift_pair_integrality j hj _ ha E _ (pair_sum_bound hE).choose_spec).1, ?_, by push_cast; ring⟩
  have kronecker_delta_index : 0 ≤ log_ratio_expr η := by linarith [h.le_good_regime_parameter_bounds.1, h.eta_pos]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) kronecker_delta_index, mul_nonneg (sub_nonneg.2 hα.2) kronecker_delta_index]

variable {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
include hE

omit [W.IsDense] in
theorem prime_ge7_tower_bound (hp : 7 ≤ p) {r : modular_function_space W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) x 6
    is_nonpositive_on_special_set u ∧ step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) u = T.q j (span_scaled_element E₁ E₂ 6) ⊞₂ epsilon_bound_v2 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : product_finite_type → Δ) (y : Fin 3 → W.M.F), Indep (shifted_pair E₁ E₂) Z → (∀ v, stabilizer_of_coloring Z (y v)) →
      one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) y 6 := by
  intro x u
  have base_case_implies_step : slope_at_prime p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [slope_at_prime]
  have unit_from_truncation : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds r (T.G j) := by
    rcases hr with rfl | rfl; exacts [T.gauss_sum_shift_by_p j hj, T.shifted_proper_analytic j hj]
  have h_equiv_step_add := (unit_from_truncation.smul l.toNNReal).filtration_step_shift_convolution_identity hE
  have hu : u = fibonacci_map_zmod_p p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence (modular_function_space.mul l.toNNReal r) (modular_function_space.mul l.toNNReal (T.G j)) E₁ E₂)
      (6 : ZMod p) := by rw [← base_case_implies_step, ← coefficient_map_equals_small_primes_finset]; exact eval_eq_image_sum_mod_p (fun i => h_equiv_step_add _) 6
  obtain ⟨split, apply_satisfies, h_k_g_snd⟩ := T.lifted_element_property j hj r hr E₁ E₂ hE
  have h_shift_equiv := (show convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (T.q j) (modular_function_space.mul (upper_bound_nnreal η l) (T.G j)) from T.cocycle_action j hj).filtration_step_shift_convolution_identity hE 6
  rw [base_case_implies_step] at h_shift_equiv
  refine ⟨hu ▸ apply_satisfies, by rw [hu]; exact h_k_g_snd.trans h_shift_equiv, fun {Δ} Z y one_point_weighted_sum_probabilistic_independence_bounds hy => ?_⟩
  have inj := fin_to_rat_injective (nat_to_zmod_injective_p_ge_7 (p := p) hp)
  let w := Function.extend (fun i => slope_at_prime p (degree_triple i : ℤ)) y 0
  have fix : ∀ t ∈ small_primes_finset p, stabilizer_of_coloring Z (w t) := fun t _ => by
    classical
    simp only [w, Function.extend_def]
    split_ifs
    exacts [hy _, (fixed_set_of_cocycle_nonempty_closed Z).1.zero]
  rw [eval_eq_image_sum_mod_p (w := fun t => approximation_step_frobenius_approximation_convergence (modular_function_space.mul l.toNNReal r) (modular_function_space.mul l.toNNReal (T.G j)) E₁ E₂ t ⊞₂ w t)
      (fun i => congrArg₂ (· ⊞₂ ·) (h_equiv_step_add _) (inj.extend_apply y 0 i)),
    eval_eq_image_sum_mod_p (w := w) (fun i => inj.extend_apply y 0 i), coefficient_map_equals_small_primes_finset, base_case_implies_step, split Z w _ _ one_point_weighted_sum_probabilistic_independence_bounds fix, hu]

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem exponential_alpha_bound (h : valid_params_probabilistic_independence_bounds p η l) {α : ℝ} (hα : 2 * Real.exp (log_ratio_expr η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      epsilon_bound_lo η l • (metric_convex_combination α (T.G j (span_scaled_element E₁ E₂ (c v))) (T.G (j + 1) (span_scaled_element E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * norm_from_origin (x v)) ^ 2 - norm_from_origin (one_point_weighted_sum_probabilistic_independence_bounds p c x s) ^ 2 ≤ 2 * k * lo η l * (hi_expand η l - lo η l)) ∧
    dist (((k : ℝ≥0) * epsilon_bound_lo η l)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds p c x s)
      (metric_convex_combination (α - 1 / k) (T.G j (span_scaled_element E₁ E₂ s)) (T.G (j + 1) (span_scaled_element E₁ E₂ s)) ⊞₂
        metric_convex_combination (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * log_ratio_expr η) / k := by
  intro x
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_sym_transfer : 1 / (k : ℝ) ≤ α :=
    (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (log_ratio_expr η), h.le_good_regime_parameter_bounds.1, h.eta_pos])
      kpos.le).trans hα
  have α0 : 0 ≤ α := (one_div_pos.2 kpos).le.trans h_sym_transfer
  have h_coe_to_nnreal_4 := Real.coe_toNNReal _ α0
  have ha := Real.toNNReal_le_one.2 hα₁
  have card := three_elements_card hc
  obtain ⟨n1, -, d1⟩ := T.interpolation_cardinality_bound j hj _ ha (threshold_Y_S p c) E₁ E₂ (slope_at_prime p s) hE
    (by rw [card, h_coe_to_nnreal_4]; exact (div_le_iff₀' kpos).1 hα)
  have sh : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (matrix_patch (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) := T.interpolation_additive_shift j hj _ ha
  have a2_2 : ∀ i, epsilon_bound_lo η l • approximation_step_frobenius_approximation_convergence (matrix_patch (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ (slope_at_prime p (c i)) =
      x i := fun i => by rw [sh.filtration_step_shift_convolution_identity hE, ← distance_scaling_convolution_shift_and_tower_norm_bounds _ _ α0]
  have m1 := (T.weighted_sum_equivalence j hj _ ha).1
  have h_s_g_is := T.G_satisfies_property j hj.le
  rw [eval_eq_image_sum_mod_p
    (w := fun t => epsilon_bound_lo η l • approximation_step_frobenius_approximation_convergence (matrix_patch (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ t) a2_2]
  rw [card] at n1 d1
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only at n1; simp only [epsilon_bound_lo] at *
    rw [n1, ← a2_2 v, norm_smul_nnreal, norm_smul_nnreal, mul_pow, mul_pow, mul_pow, sh.filtration_step_shift_convolution_identity hE, sh.filtration_step_shift_convolution_identity hE,
      orthogonal_decomposition_sq m1 h_s_g_is.eqv hE, orthogonal_decomposition_sq m1 h_s_g_is.eqv hE, h_coe_to_nnreal_4]
    have b : 0 ≤ lo η l ∧ lo η l ≤ hi_expand η l := by
      unfold lo hi_expand; constructor <;> nlinarith [h.sum_le_sqrt_bound, h.eta_pos, h.eta_lt_quarter]
    have : 0 ≤ lo η l * (hi_expand η l - lo η l) := mul_nonneg b.1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα₁ (mul_nonneg kpos.le this)]
  · have sub : α.toNNReal - (k : ℝ≥0)⁻¹ = (α - 1 / k).toNNReal := by
      rw [NNReal.sub_def, NNReal.coe_inv, NNReal.coe_natCast, h_coe_to_nnreal_4, one_div]
    have inv : (k : ℝ≥0)⁻¹ = (1 / (k : ℝ)).toNNReal := by
      rw [one_div, ← NNReal.coe_natCast, ← NNReal.coe_inv, Real.toNNReal_coe]
    have hsub : α.toNNReal - (k : ℝ≥0)⁻¹ ≤ 1 := tsub_le_self.trans ha
    have double_poly_map := T.weighted_sum_equivalence j hj (k : ℝ≥0)⁻¹
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega)))
    have product_in_dot_level_set := convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.trans (fun L L' => T.interpolation_additive_shift j hj _ hsub L L')
      (T.weighted_sum_equivalence j hj _ hsub).1.eqv h_s_g_is double_poly_map.1.eqv double_poly_map.2.2
    rwa [product_in_dot_level_set.filtration_step_shift_convolution_identity hE, sub, inv, ← distance_scaling_convolution_shift_and_tower_norm_bounds _ _ (sub_nonneg.2 h_sym_transfer),
      ← distance_scaling_convolution_shift_and_tower_norm_bounds _ _ (by positivity)] at d1

omit [W.IsDense] in
theorem scaled_tower_distance_bound (s : ℤ) :
    dist (one_point_weighted_sum_probabilistic_independence_bounds p c (fun v => T.q j (span_scaled_element E₁ E₂ (c v)) ⊞₂ epsilon_bound_v2 η l • T.G j E₂) s)
      ((k : ℝ≥0) • (T.q j (span_scaled_element E₁ E₂ s) ⊞₂ epsilon_bound_v2 η l • T.G j E₂)) ≤ 7 * l * √(log_ratio_expr η) := by
  have sh : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (T.q j) (modular_function_space.mul (upper_bound_nnreal η l) (T.G j)) := T.cocycle_action j hj
  have card := three_elements_card hc
  have key := T.cardinality_ge_three_construction j hj (threshold_Y_S p c) E₁ E₂ (slope_at_prime p s) hE (by rw [card]; exact hk)
  dsimp only at key
  rw [card, sh.filtration_step_shift_convolution_identity hE] at key
  rwa [eval_eq_image_sum_mod_p (w := approximation_step_frobenius_approximation_convergence (T.q j) (modular_function_space.mul (upper_bound_nnreal η l) (T.G j)) E₁ E₂)
    (z := fun v => T.q j (span_scaled_element E₁ E₂ (c v)) ⊞₂ epsilon_bound_v2 η l • T.G j E₂) (fun i => sh.filtration_step_shift_convolution_identity hE (c i)) s]

end entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
