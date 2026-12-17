module

public import Proofs.discrepancy_weighted_sums
public import Proofs.measure_update_invariance_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance

open cone_framework

variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → indexed_integer_family_abbrev} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem kernel_equality (morphism_evaluation_at_points : good_tuple_structure_truncated_gauge_approximation R Z) (hF : good_tuple_structure_truncated_gauge_approximation R F) (w : σ × Fin R.n → ℝ≥0) : norm_from_origin (W.K F w) = norm_from_origin (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_lattice_class.rep_norm_squared, normed_lattice_class.rep_norm_squared, W.tocone_framework.K_inner_product_formula morphism_evaluation_at_points, W.tocone_framework.K_inner_product_formula hF]

omit [DecidableEq σ] in
theorem weighted_kernel_distance_bound (hn : 0 < R.n) (hF : ∀ δ, R.distribution_approximation (F δ) (f δ)) (hi : R.modular_asymptotic_boundedness F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.weight_function_sieve_bilinear_intersection_axioms (f δ)) (hu : R.entropy_condition F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * top_val R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.tocone_framework.total_scale * dist x (W.K F w) ≤ W.D x := by
  have flat_case_split : good_tuple_structure_truncated_gauge_approximation R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.weighted_sum_bounded_by_D hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have realized_L_lipschitz := normed_lattice_class.bilinear_form_lipschitz_in_second_arg (W.tocone_framework.ζ 1 (F δ)) (W.K F w) x
  rw [W.tocone_framework.zeta_norm_formula (hF δ), NNReal.coe_one, one_mul, normed_lattice_class.dist_symm_normed_cone_structure, W.tocone_framework.kernel_zeta_interaction flat_case_split,
    normed_lattice_class.dist_symm_normed_cone_structure, dist_comm] at realized_L_lipschitz
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem dual_base_change {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ low_level_map_evaluation_maps_and_complement_decomposition_2, R.distribution_approximation (𝔭.submodule_2 (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_2)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.submodule_2 (Z α) (Z γ))) w = s) (hn : norm_from_origin s = norm_from_origin (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (top_val R.n W.κ (fun j => w (α, j)) - top_val R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.tocone_framework.nu_eq_of_equal_norm h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := norm_from_origin (W.K Z w) with hN
  have valuation_bound_submodule_2 : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, of_target, modified_energy_functional⟩ := W.approximation_depth_bound Z z α γ w 𝔭 kernel_nonzero morphism_evaluation_at_points hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have eta_bound : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at of_target
  have realized_L_lipschitz := W.tocone_framework.joint_bound h x s (W.ν 𝔭 (W.K Z w))
  rw [W.dist_eq_norm_origin 𝔭 _ h, ← hN] at realized_L_lipschitz
  have h_error_bound_2 := mul_le_mul_of_nonneg_left (realized_L_lipschitz.trans (mul_le_mul_of_nonneg_right of_target valuation_bound_submodule_2)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left of_target hC]

theorem measure_equality_via_intermediate_config (hn : 0 < R.n) {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) (morphism_evaluation_at_points : R.indexed_family_independence Z z)
    (kernel_nonzero : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (log_height_upper_bound_height_bounds_and_monotonicity : R.weight_function_sieve_bilinear_intersection_axioms (z α) = R.weight_function_sieve_bilinear_intersection_axioms (z γ)) (hdt : 𝔭.depth R ≤ R.weight_function_sieve_bilinear_intersection_axioms (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) {low_level_map_evaluation_maps_and_complement_decomposition_2 : ℕ → ℝ} (hL : R.distribution_approximation (𝔭.submodule_2 (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_2)
    (z_not_in_lattice : R.weight_function_sieve_bilinear_intersection_axioms low_level_map_evaluation_maps_and_complement_decomposition_2 = R.weight_function_sieve_bilinear_intersection_axioms (z γ) + 𝔭.depth R) {Y : indexed_integer_family_abbrev} {y : ℕ → ℝ} (hY : R.distribution_approximation Y y) (hy : R.weight_function_sieve_bilinear_intersection_axioms y = R.weight_function_sieve_bilinear_intersection_axioms (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.submodule_2 (Z α) (Z γ))) (hi : R.modular_asymptotic_boundedness F)
    (hu : R.entropy_condition F (Function.update (Function.update (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)) γ (R.weight_function_sieve_bilinear_intersection_axioms (z γ) - 𝔭.depth R)) α
      (R.weight_function_sieve_bilinear_intersection_axioms (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.submodule_2 (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.submodule_2 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)) γ (R.weight_function_sieve_bilinear_intersection_axioms (z γ) - 𝔭.depth R)) α
    (R.weight_function_sieve_bilinear_intersection_axioms (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α low_level_map_evaluation_maps_and_complement_decomposition_2
  have data : ∀ δ, R.distribution_approximation (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.weight_function_sieve_bilinear_intersection_axioms (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, z_not_in_lattice.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne kernel_nonzero.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨morphism_evaluation_at_points.implies_pointwise δ, (morphism_evaluation_at_points.2.1 δ).limit_in_zero_two.1, le_rfl⟩
  have flat_case_split : good_tuple_structure_truncated_gauge_approximation R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.tocone_framework.total_scale :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine dual_base_change W h hd morphism_evaluation_at_points kernel_nonzero hz hw ⟨_, hL⟩ hK (kernel_equality W (good_tuple_structure_truncated_gauge_approximation.is_good_family_intro morphism_evaluation_at_points) flat_case_split w) hC fun x => ?_
  have low := weighted_kernel_distance_bound W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, sum_update_shift_identity_measure_update_invariance_2 kernel_nonzero (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)) _ _ log_height_upper_bound_height_bounds_and_monotonicity, ← W.discrepancy_of_K_construction hn morphism_evaluation_at_points, ← ht] at low

end entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance
