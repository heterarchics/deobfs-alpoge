module
public import Proofs.local_approximation
public import Proofs.rational_tower_density
import Proofs.telescoping_integral_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.probabilistic_independence_bounds_6
public import Proofs.step_function_approx_2
public import Proofs.rational_approximation

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ}
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.sequence_ratio_bounds (k : ℝ) (c : ℕ)
    (hT : k ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.T) :
    ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, 0 < s.sc_inv_lam_pow_c (c + 1) ∧ k * s.sc_inv_lam_pow_c (c + 1) ≤ s.sc_inv_lam_pow_c c ∧ s.sc_inv_lam_pow_c c ≤ 1 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w k 0 c hT,
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le c)⟩
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_prime_weighted_sum_bound {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (h_shift_bound : b + 2 * c + 1 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => s.lam ^ b * f p.1 ≤ s.sc_inv_lam_pow_c c ^ 2 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_J9_le h₀,
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 (b + 2 * c) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s prime_count_in_interval hc hb left_kernel_of_one_minus_eps hl f h0 sum
  clear h_shift_bound
  rw [one_mul] at hc hb
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have sc_inv_lam_pow_c : s.sc_inv_lam_pow_c c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (almost_every_def.almost_every_log_bound f h0 (inv_pos.2 j_squared_eq_neg_one) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.sc_inv_lam_pow_c c * s.J⁻¹ * probabilistic_independence_bounds.prime_count_in_interval C₀ s.J := by rw [sc_inv_lam_pow_c]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.sc_inv_lam_pow_c c ^ 2 := by rw [sc_inv_lam_pow_c]; field
variable (hA : good_curve_structure d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.rational_approximation_single (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ x : path_2 pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure → hermitian_norm (A.F x) ^ 2 ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 →
    ∃ w, IsRat d w ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_dist_bound (c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.sequence_ratio_bounds 2 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 121 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 1 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t (2 * C) 1 (bounded_height_framework_2.schanuel_constants_2.two_x_le_schanuel_threshold C) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear h_shift_bound
  have hn : hermitian_norm (A.F x) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := (pow_le_pow_iff_left₀ (sup_det_nonneg _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have tail_span : 10 * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * hermitian_norm (A.F x) ≤ a := by
    have root : 11 ≤ √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * hermitian_norm (A.F x) ≤ 10 * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by gcongr
      _ ≤ ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) - 1) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (W_map_preserves_property hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) tail_span
  obtain ⟨fin, height⟩ := hA.ring_component_def x _ 0 δ₀ a hx
  have of_target : dist (((A.F x).is_unit_modulation _ 0 δ₀).is_unit_dilation a) (A.F x) ≤ s.sc_inv_lam_pow_c c := by
    have realized_L_lipschitz := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (A.F x) ((A.F x).is_unit_modulation _ 0 δ₀)
    have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) δ₀ (A.F x)
    rw [sub_unit_measure_eq_one A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at realized_L_lipschitz
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).is_unit_modulation _ 0 δ₀).is_unit_dilation a) (A.F x) ((A.F x).is_unit_dilation a)]
  obtain ⟨shift_by_neg_mean, mean⟩ := proj_distance_le_distance (sub_unit_measure_eq_one A) (((A.F x).is_unit_modulation _ 0 δ₀).is_unit_dilation a) (A.toadmissible_structure_entropy_decomposition_determinant.f_d_valuation_zero hx).1
  refine ⟨_, (IsRat.shift_by_neg_mean hA fin (ball_of_z a _)).mono (by linarith) (height.trans ?_), shift_by_neg_mean.trans of_target⟩
  have := mul_le_mul_of_nonneg_left (show hermitian_norm (A.F x) + s.sc_inv_lam_pow_c (c + 1) ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.rational_approx_local_system (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ {Γ : Type} (Z : product_finite_type → Γ), Loc Z → H Z ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 →
    ∃ w, IsRat d w ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2) (s.lam ^ C') ∧ dist w (algebraic_zeros_property A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ s.sc_inv_lam_pow_c c) :=
  ⟨1, rfl, (bounded_height_framework_2.schanuel_constants_2.rational_approximation_single hA c (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))).mono fun _ h _ _ morphism_evaluation_at_points hH => h _ (kernel_F_is_valid_point morphism_evaluation_at_points) ((gaussian_variance_eq_entropy morphism_evaluation_at_points).trans_le hH)⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.rational_approx_finset (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ I : Finset pair_index_type_entropy_decomposition_determinant, H (prime_homogeneity_conjecture I) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 →
    ∃ w, IsRat d w ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2) (s.lam ^ C') ∧ dist w (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) ≤ s.sc_inv_lam_pow_c c) :=
  ⟨1, rfl, (bounded_height_framework_2.schanuel_constants_2.rational_approximation_single hA c (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))).mono fun _ h I hH => h _ (top_level_finset_satisfies_property I) ((finite_set_construction_property_and_height I).2.trans_le hH)⟩
include h₀
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.binary_operation_approximation (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 3 * c + 4 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.sc_inv_lam_pow_c (c + 1) ∧ dist z' z ≤ 2 * s.sc_inv_lam_pow_c (c + 1) ∧ A.finite_step_range_condition (y' ⊞₂ z') ∧
      step_function_bounded_support_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * s.sc_inv_lam_pow_c (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      almost_every_def (s.sc_inv_lam_pow_c (c + 1)) fun p : divisibility_constraints_full C₀ s.J =>
        dist (A.fiber_map_x p.1 (y' ⊞₂ z')) (A.fiber_map_x p.1 y' ⊞₂ A.fiber_map_x p.1 z') ≤ s.sc_inv_lam_pow_c (c + 1) ∧
        dist y' z' ≤ dist (A.fiber_map_x p.1 y') (A.fiber_map_x p.1 z') + s.sc_inv_lam_pow_c (c + 1) := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_prime_weighted_sum_bound h₀ (c + 1) (c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.sequence_ratio_bounds 2 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 16 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam (8 * C) (bounded_height_framework_2.schanuel_constants_2.eight_x_le_threshold_T C),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 (3 * c + 2) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 3 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s density_zero_filter ⟨δ₀, δ₁, δ₂⟩ hl hC h_compat_2 left_kernel_of_one_minus_eps y z R R' B B' hy hz hR hR' hB hB'
  clear h_shift_bound
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    is_rat_pair_approximation (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have aux_bound_g_n : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.sc_inv_lam_pow_c (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.sc_inv_lam_pow_c, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (density_zero_filter f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.sc_inv_lam_pow_c (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.fiber_map_x p.1 y') (y := A.fiber_map_x p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.sum_rational_approximation (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 3 * c + 4 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.sc_inv_lam_pow_c c ∧
      almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => dist (A.fiber_map_x p.1 w) (A.fiber_map_x p.1 y ⊞₂ A.fiber_map_x p.1 z) ≤ s.sc_inv_lam_pow_c c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.binary_operation_approximation hA h₀ c (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.sequence_ratio_bounds 9 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear h_shift_bound
  obtain ⟨y', z', ny, nz, fin, range, height, density_zero_filter⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have of_target := shift_isometry y' z' y z
  obtain ⟨shift_by_neg_mean, mean⟩ := proj_distance_le_distance (sub_unit_measure_eq_one A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.shift_by_neg_mean hA fin range).mono (by linarith) height, by linarith,
    density_zero_filter.mono (by linarith) fun p hp => ?_⟩
  have shift := map_is_lipschitz_one_lattice_configuration_box_element p.1 (y' ⊞₂ z').shift_by_neg_mean (y' ⊞₂ z')
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 (sub_unit_measure_eq_one A), abs_neg, ← step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean] at shift
  linarith [hp.1, map_is_lipschitz_one_lattice_configuration_box_element p.1 y' y, map_is_lipschitz_one_lattice_configuration_box_element p.1 z' z,
    shift_isometry (A.fiber_map_x p.1 y') (A.fiber_map_x p.1 z') (A.fiber_map_x p.1 y) (A.fiber_map_x p.1 z),
    dist_triangle4 (A.fiber_map_x p.1 (y' ⊞₂ z').shift_by_neg_mean) (A.fiber_map_x p.1 (y' ⊞₂ z')) (A.fiber_map_x p.1 y' ⊞₂ A.fiber_map_x p.1 z')
      (A.fiber_map_x p.1 y ⊞₂ A.fiber_map_x p.1 z)]
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.finite_sum_rational_approximation (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 6 * c + 7 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (partial_sum_in_set u N) ≤ N * s.sc_inv_lam_pow_c (2 * c + 1) ∧
      almost_every_def (N * s.sc_inv_lam_pow_c (2 * c + 1)) fun p : divisibility_constraints_full C₀ s.J =>
        dist (A.fiber_map_x p.1 w) (partial_sum_in_set (fun i => A.fiber_map_x p.1 (u i)) N) ≤ N * s.sc_inv_lam_pow_c (2 * c + 1)) := by
  obtain ⟨C', normalized_approx, box⟩ := bounded_height_framework_2.schanuel_constants_2.sum_rational_approximation hA h₀ (2 * c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 3 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 C' (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s box hl hc hC left_kernel_of_one_minus_eps u N R B hu hN hR hB
  clear h_shift_bound normalized_approx
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.zero_2 hA, by simp [partial_sum_in_set], .ramsey_of_always (by simp) fun p => ?_⟩
    simpa [partial_sum_in_set] using norm_eq_zero_iff_normed_cone_structure.1 ((map_preserves_lattice_configuration_box_element_3 (A := A) p.1 0).2.trans norm_zero_normed_cone_structure_2)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, of_target, density_zero_filter⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', rational_inner_product_under_cubic_eigenvalue, valuation_inequality_via_constant_substitution, h_witness_95⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [partial_sum_in_set, Nat.cast_succ]
    refine ⟨w', rational_inner_product_under_cubic_eigenvalue.mono (by linarith) (by linarith), ?_, (density_zero_filter.holds_for_and h_witness_95).mono (by linarith) fun p hp => ?_⟩
    · have := shift_isometry w (u N) (partial_sum_in_set u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (partial_sum_in_set u N ⊞₂ u N)]
    · have := shift_isometry (A.fiber_map_x p.1 w) (A.fiber_map_x p.1 (u N)) (partial_sum_in_set (fun i => A.fiber_map_x p.1 (u i)) N) (A.fiber_map_x p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.fiber_map_x p.1 w') (A.fiber_map_x p.1 w ⊞₂ A.fiber_map_x p.1 (u N))
        (partial_sum_in_set (fun i => A.fiber_map_x p.1 (u i)) N ⊞₂ A.fiber_map_x p.1 (u N))]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.normalized_finite_sum_approximation (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 6 * c + 7 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (scaled_partial_sum_probabilistic_independence_bounds_2 u N) ≤ s.sc_inv_lam_pow_c c ∧
      almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => dist (A.fiber_map_x p.1 w) (scaled_partial_sum_probabilistic_independence_bounds_2 (fun i => A.fiber_map_x p.1 (u i)) N) ≤ s.sc_inv_lam_pow_c c) := by
  obtain ⟨C', normalized_approx, fiber_sum_bound_chart_section_projection⟩ := bounded_height_framework_2.schanuel_constants_2.finite_sum_rational_approximation hA h₀ c (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [fiber_sum_bound_chart_section_projection,
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 1 c c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone] with s fiber_sum_bound_chart_section_projection small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear h_shift_bound normalized_approx
  obtain ⟨w, rat, of_target, density_zero_filter⟩ := fiber_sum_bound_chart_section_projection u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.sc_inv_lam_pow_c (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.sc_inv_lam_pow_c c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ _ _).trans_le (mean _ of_target), density_zero_filter.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [adelic_structure.proj_smul_x]
    exact (normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ _ _).trans_le (mean _ hp)
theorem _root_.bounded_height_framework_2.schanuel_constants_2.distance_lower_bound_projection (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 3 * c + 4 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => dist y z ≤ dist (A.fiber_map_x p.1 y) (A.fiber_map_x p.1 z) + s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.binary_operation_approximation hA h₀ c (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.sequence_ratio_bounds 9 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear h_shift_bound
  obtain ⟨y', z', ny, nz, -, -, -, density_zero_filter⟩ := pair y z R R B B hy hz hR hR hB hB
  refine density_zero_filter.mono (by linarith) fun p hp => ?_
  linarith [hp.2, map_is_lipschitz_one_lattice_configuration_box_element p.1 y' y, map_is_lipschitz_one_lattice_configuration_box_element p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.fiber_map_x p.1 y') (A.fiber_map_x p.1 z') (A.fiber_map_x p.1 y) (A.fiber_map_x p.1 z)]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.elliptic_curve_point_approximation_probabilistic_independence_bounds_4 (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 3 * c + 2 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ {k : ℕ} (E : adelic_structure.bounded_matrix_family A k), (E.is_real_vector : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.is_real_vector) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    almost_every_def (s.sc_inv_lam_pow_c c) fun p : divisibility_constraints_full C₀ s.J => ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res p.1).M k, E.ring_hom_on_valuation_subring p.1 E' →
      ∀ x : ℤ × ℤ, E'.exists_nonvanishing_homogeneous (x.1, x.2) →
      dist (A.fiber_map_x p.1 (E.ef (int_pair_to_rat_pair x))) (E'.ef (x.1, x.2)) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_prime_weighted_sum_bound h₀ (c + 1) c (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 4 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 4 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam C (3 * c) (bounded_height_framework_2.schanuel_constants_2.x_le_schanuel_threshold C) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone]
    with s density_zero_filter hl hc hC left_kernel_of_one_minus_eps ⟨_, _, pos, _⟩ k E hR nonvanishing_log_representation hD
  clear h_shift_bound
  obtain ⟨precompose_injective, good_reduction_wit, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have aux_bound_g_n : C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ s.J ^ 4 :=
    calc C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ C * E.is_real_vector ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ left_kernel_of_one_minus_eps four_ne_zero)
  refine (density_zero_filter precompose_injective good_reduction_wit fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.is_real_vector * (∑ v, d.D (E.z v) + C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector))
        ≤ 2 * E.is_real_vector * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.is_real_vector * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (good_reduction_wit _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end entropy_decomposition_determinant.probabilistic_independence_bounds
