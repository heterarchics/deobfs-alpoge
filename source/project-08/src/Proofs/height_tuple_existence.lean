module

public import Proofs.degree_truncation_shift
public import Proofs.evaluation_lipschitz_scaling

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
open normed_smul_metric_space

variable {A : adelic_structure} (d : entropy_structure A) {y z : A.M.F}

theorem approximate_point_existence_growth_sequence_moments (successor_x : A.finite_step_range_condition y) {r : ℝ} (hy : y.bounded_support_step r) (t : ℝ≥0) :
    ∃ y', A.finite_step_range_condition y' ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.extend_metric_to_depth_n (successor_x.smul t) one_pos
  refine ⟨((t • y).quantize_step 1 θ one_pos).bounded_shift (-θ), ((successor_x.smul t).quantize_step θ one_pos).bounded_shift _,
    asymptotic_bounds_and_scaling.scaled_membership_ceil_bound (hy.smul t) hθ, ?_, ?_⟩
  · rw [asymptotic_bounds_and_scaling.scaling_preserves_dimension, ← d.depth_scalar_mul_exact t 0 y, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
    exact hD
  · have shift := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation A) ((t • y).quantize_step 1 θ one_pos) (-θ)
    have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := θ) one_pos (t • y)
    rw [asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).quantize_step 1 θ one_pos).bounded_shift (-θ)) ((t • y).quantize_step 1 θ one_pos) (t • y), hθ.2]

theorem height_subadditivity_with_prime_correction {C : ℝ} (hA : d.good_curve_structure C) {r : ℕ} (hr : 1 ≤ r) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z)
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y r) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.Sub_scaled P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := bounded_iff.2 hy
  have substitution_preserves_property := bounded_iff.2 hz
  have box := hA.box y z 1 r one_pos hr' successor_x cubic_polynomial_log_height_main_inequality my substitution_preserves_property
  have part := (d.summable_log_times one_pos successor_x cubic_polynomial_log_height_main_inequality my substitution_preserves_property).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (adelic_structure.nonneg_three_step_matrix_construction_2 ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have error_term_def := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [entropy_structure.joint_deficiency, div_one] at box
  simp only [mul_comm (A.Sub_scaled _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure good_tuple_structure_growth_sequence_moments (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.finite_step_range_condition Y
  mean : Y.step_mean = ∑ l ∈ s, (y l).step_mean
  sc9_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.res_functorial_map P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.res_functorial_map P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem good_tuple_existence {C : ℝ} (hA : d.good_curve_structure C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.finite_step_range_condition (y l))
    (approximation_step_frobenius_approximation_convergence : ∀ l, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Y (s.card * r) ∧ good_tuple_structure_growth_sequence_moments d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2.weight_dominate (Nat.zero_le _), .zero_2, by simp [step_function_structure_entropy_decomposition_determinant.mass_zero], fun _ => le_rfl,
      fun T => by simp [d.diameter_zero], fun P W _ f a f₀ _ => ?_⟩
    have : A.res_functorial_map P 0 = 0 := by simpa using adelic_structure.proj_smul_x P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, core_W_prime_M_F, h⟩ := ih (by omega)
    have h_is_step_function : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y l) ρ := (approximation_step_frobenius_approximation_convergence l).weight_dominate (by omega)
    have h_step_filtration : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Y ρ := core_W_prime_M_F.weight_dominate (by omega)
    have col := fun P => adelic_structure.nonneg_three_step_matrix_construction_2 P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.Sub_scaled P (y l) Y + err P, ((approximation_step_frobenius_approximation_convergence l).bounded_additivity_bounded_step_function_properties core_W_prime_M_F).weight_dominate ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.sc9_nonneg P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h.mean, Finset.sum_cons]
    · have step := height_subadditivity_with_prime_correction d hA hρ (fin l) h.fin h_is_step_function h_step_filtration T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.approximation_error_bound_height_and_prime_bounds one_pos (fin l) h.fin (bounded_iff.2 h_is_step_function) (bounded_iff.2 h_step_filtration) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.Sub_scaled P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.Sub_scaled P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.sc9_nonneg P)))
      have project_from_sum := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := shift_isometry (A.res_functorial_map P (y l)) (A.res_functorial_map P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have triangular_map := dist_triangle (A.res_functorial_map P (y l ⊞₂ Y)) (A.res_functorial_map P (y l) ⊞₂ A.res_functorial_map P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
