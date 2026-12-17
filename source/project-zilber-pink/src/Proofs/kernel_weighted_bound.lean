module
public import Proofs.coprime_approximation_distance
public import Proofs.filter_limit_squeeze_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance

open cone_framework

variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → indexed_integer_family_abbrev} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem kernel_equality_for_f_and_z (one_point_weighted_sum_probabilistic_independence_bounds : compatible_family_truncated_gauge_approximation R Z) (hF : compatible_family_truncated_gauge_approximation R F) (w : σ × Fin R.n → ℝ≥0) : p_adic_norm_formula (W.K F w) = p_adic_norm_formula (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.norm_sq_of_G_eq_j_times_v, W.tocone_framework.kernel_inner_product_formula_indexed_family_kernel hF,
    W.tocone_framework.kernel_inner_product_formula_indexed_family_kernel one_point_weighted_sum_probabilistic_independence_bounds]

omit [DecidableEq σ] in
theorem weighted_sum_distance_bound_measure_update_invariance (hn : 0 < R.n) (hF : ∀ δ, R.equidistribution_bound_probabilistic_independence_bounds (F δ) (f δ)) (hi : R.modular_asymptotic_boundedness F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.weight_function_sieve_bilinear_intersection_axioms (f δ)) (hu : R.submodule_extension_structure F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * lift_sum_formula R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.tocone_framework.total_scale * dist x (W.K F w) ≤ W.D x := by
  have weighted_monomial_function : compatible_family_truncated_gauge_approximation R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  have term : ∀ δ, t δ * lift_sum_formula R.n W.κ (fun j => w (δ, j)) -
      t δ * (√W.tocone_framework.total_scale * dist x (W.K F w)) ≤ t δ * fin_sum_inclusion x (W.tocone_framework.ζ 1 (F δ)) := by
    intro δ
    have hm := W.tocone_framework.kernel_zeta_inner_product weighted_monomial_function w δ
    have hl := normed_lattice_class.inner_lipschitz_second (W.tocone_framework.ζ 1 (F δ)) (W.K F w) x
    rw [W.tocone_framework.zeta_norm (hF δ) 1, NNReal.coe_one, one_mul, normed_lattice_class.hermitian_trace_form_symmetric _ (W.K F w), hm,
      normed_lattice_class.hermitian_trace_form_symmetric, dist_comm] at hl
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
  have hsum := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) => term δ
  rw [Finset.sum_sub_distrib] at hsum
  have e : (∑ δ, t δ) * √W.tocone_framework.total_scale * dist x (W.K F w) =
      ∑ δ, t δ * (√W.tocone_framework.total_scale * dist x (W.K F w)) := by
    rw [mul_assoc, Finset.sum_mul]
  linarith [W.weighted_sum_bound_by_distance hn hF ht hu x]

theorem dual_base_change {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ low_level_map_evaluation_maps_and_complement_decomposition_3, R.equidistribution_bound_probabilistic_independence_bounds (𝔭.four_point_cayley_matrix (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_3)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) w = s) (hn : p_adic_norm_formula s = p_adic_norm_formula (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (lift_sum_formula R.n W.κ (fun j => w (α, j)) - lift_sum_formula R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  set N := p_adic_norm_formula (W.K Z w) with hN
  have valuation_bound_submodule_2 : 0 ≤ N := dist_nonneg
  have h_21 : dist (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) = N := W.dist_eq_norm_origin 𝔭 _ h
  have key : ∀ η > 0, 𝔭.depth R * N ^ 2 ≤ 𝔭.depth R * W.eval_right_branch 𝔭 s (W.ν 𝔭 (W.K Z w)) + η := by
    intro η hη
    have hpos : 0 < 1 + C + 𝔭.depth R * N := by positivity
    set ε := η / (1 + C + 𝔭.depth R * N) with hε
    have hε0 : 0 < ε := div_pos hη hpos
    obtain ⟨x, hx, reduce_polynomial_identity_to_S⟩ := W.C_expression Z z α γ w 𝔭 kernel_nonzero one_point_weighted_sum_probabilistic_independence_bounds hz h hw hL ε hε0
    rw [hs] at hx
    have hlip := W.bilinear_lipschitz_bound 𝔭 x s (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) h
    rw [W.bilinear_form_vanishes_at_origin 𝔭 x h, W.bilinear_form_vanishes_at_origin 𝔭 s h, h_21] at hlip
    have hlo := low x
    have c1 : C * dist x s ≤ C * ε := mul_le_mul_of_nonneg_left hx hC
    have c2 : 𝔭.depth R * (dist x s * N) ≤ 𝔭.depth R * (ε * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx valuation_bound_submodule_2) hd.le
    have abs_le_one_cases : 𝔭.depth R * (W.eval_right_branch 𝔭 x (W.ν 𝔭 (W.K Z w)) - W.eval_right_branch 𝔭 s (W.ν 𝔭 (W.K Z w))) ≤
        𝔭.depth R * (dist x s * N) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have he : ε * (1 + C + 𝔭.depth R * N) = η := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have hb : N ^ 2 ≤ W.eval_right_branch 𝔭 s (W.ν 𝔭 (W.K Z w)) :=
    le_of_mul_le_mul_left (le_of_forall_pos_le_add key) hd
  have hsq := W.dist_sq_bound 𝔭 s (W.ν 𝔭 (W.K Z w)) h
  rw [h_21, hn] at hsq
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := W.ν 𝔭 (W.K Z w)) (y := W.ν 𝔭 s)])).symm

theorem nu_equality_via_function_update (hn : 0 < R.n) {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z)
    (kernel_nonzero : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (log_height_upper_bound_height_bounds_and_monotonicity : R.weight_function_sieve_bilinear_intersection_axioms (z α) = R.weight_function_sieve_bilinear_intersection_axioms (z γ)) (hdt : 𝔭.depth R ≤ R.weight_function_sieve_bilinear_intersection_axioms (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) {low_level_map_evaluation_maps_and_complement_decomposition_3 : ℕ → ℝ} (hL : R.equidistribution_bound_probabilistic_independence_bounds (𝔭.four_point_cayley_matrix (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_3)
    (z_not_in_lattice : R.weight_function_sieve_bilinear_intersection_axioms low_level_map_evaluation_maps_and_complement_decomposition_3 = R.weight_function_sieve_bilinear_intersection_axioms (z γ) + 𝔭.depth R) {Y : indexed_integer_family_abbrev} {y : ℕ → ℝ} (hY : R.equidistribution_bound_probabilistic_independence_bounds Y y) (hy : R.weight_function_sieve_bilinear_intersection_axioms y = R.weight_function_sieve_bilinear_intersection_axioms (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) (hi : R.modular_asymptotic_boundedness F)
    (hu : R.submodule_extension_structure F (Function.update (Function.update (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)) γ (R.weight_function_sieve_bilinear_intersection_axioms (z γ) - 𝔭.depth R)) α
      (R.weight_function_sieve_bilinear_intersection_axioms (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set d := 𝔭.depth R
  set f := Function.update (Function.update z γ y) α low_level_map_evaluation_maps_and_complement_decomposition_3 with hf
  set t := Function.update (Function.update (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)) γ (R.weight_function_sieve_bilinear_intersection_axioms (z γ) - d)) α (R.weight_function_sieve_bilinear_intersection_axioms (z γ) + d)
    with htd
  have hFs : ∀ δ, R.equidistribution_bound_probabilistic_independence_bounds (F δ) (f δ) := by
    intro δ
    rw [hF, hf]
    by_cases ha : δ = α
    · subst ha
      simpa only [Function.update_self] using hL
    by_cases hg : δ = γ
    · subst hg
      simpa only [Function.update_of_ne ha, Function.update_self] using hY
    simpa only [Function.update_of_ne ha, Function.update_of_ne hg] using one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies δ
  have ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.weight_function_sieve_bilinear_intersection_axioms (f δ) := by
    intro δ
    have h0 := (one_point_weighted_sum_probabilistic_independence_bounds.2.1 γ).limit_bounded_by_two.1
    by_cases ha : δ = α
    · subst ha
      simp only [htd, hf, Function.update_self, z_not_in_lattice]
      constructor <;> linarith
    by_cases hg : δ = γ
    · subst hg
      simp only [htd, hf, Function.update_of_ne ha, Function.update_self, hy]
      constructor <;> linarith
    simp only [htd, hf, Function.update_of_ne ha, Function.update_of_ne hg]
    exact ⟨(one_point_weighted_sum_probabilistic_independence_bounds.2.1 δ).limit_bounded_by_two.1, le_rfl⟩
  have weighted_monomial_function : compatible_family_truncated_gauge_approximation R F := ⟨fun δ => ⟨_, hFs δ⟩, hi⟩
  refine dual_base_change W h hd one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero hz hw ⟨low_level_map_evaluation_maps_and_complement_decomposition_3, hL⟩ rfl ?_ (C := (∑ δ, t δ) * √W.tocone_framework.total_scale)
    (mul_nonneg (Finset.sum_nonneg fun δ _ => (ht δ).1) (Real.sqrt_nonneg _)) fun x => ?_
  · rw [hK]
    exact kernel_equality_for_f_and_z W (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise one_point_weighted_sum_probabilistic_independence_bounds) weighted_monomial_function w
  · have box_extension_bound := weighted_sum_distance_bound_measure_update_invariance W hn hFs hi ht hu w x
    have hsum := sum_update_shift_identity_measure_update_invariance_3 kernel_nonzero (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ))
      (fun δ => lift_sum_formula R.n W.κ (fun j => w (δ, j))) d log_height_upper_bound_height_bounds_and_monotonicity
    rw [← htd] at hsum
    have h_finrank_le_2 := W.distance_of_kernel_formula hn one_point_weighted_sum_probabilistic_independence_bounds w
    rw [hK]
    linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance
