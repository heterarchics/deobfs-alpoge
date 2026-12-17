module

public import Proofs.step_function_degree_bounds
public import Proofs.step_function_lipschitz_2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {y z : A.M.F}

theorem approximation_with_height_control (successor_x : A.finite_step_range_condition y) {r : ℝ} (hy : y.bounded_support_step r) (t : ℝ≥0) :
    ∃ y', A.finite_step_range_condition y' ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧
      dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_depth_n_exact_extension (successor_x.smul t) one_pos
  set w := (t • y).quantize_step 1 θ one_pos
  refine ⟨w.translate_step (-θ), ((successor_x.smul t).quantize_step θ one_pos).translate_step _,
    asymptotic_bounds_and_scaling.step_bounded_by_ceil_plus_one (hy.smul t) hθ, ?_, ?_⟩
  · rw [asymptotic_bounds_and_scaling.d_invariant_under, ← d.degree_smul_scaling_height_and_prime_bounds_3 t 0 y, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    exact hD
  · have hm := asymptotic_bounds_and_scaling.sub_unit_trivial A
    have e₁ : dist (w.translate_step (-θ)) w ≤ 1 := by
      rw [step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm, abs_neg, abs_of_nonneg hθ.1]
      exact hθ.2.le
    have e₂ : dist w (t • y) ≤ 1 := by
      simpa [hm, dist_comm] using step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := θ) one_pos (t • y)
    linarith [dist_triangle (w.translate_step (-θ)) w (t • y)]

theorem subadditivity_with_prime_correction {C : ℝ} (hA : d.good_curve_structure C) {r : ℕ} (hr : 1 ≤ r) (successor_x : A.finite_step_range_condition y)
    (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y r) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.Sub_scaled P y z * Real.log P ≤
      d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := bounded_at_one_iff.2 hy
  have substitution_preserves_property := bounded_at_one_iff.2 hz
  have box := hA.box y z 1 r one_pos hr' successor_x cubic_polynomial_log_height_main_inequality my substitution_preserves_property
  have part := (d.log_weighted_summable one_pos successor_x cubic_polynomial_log_height_main_inequality my substitution_preserves_property).sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P y z)
  have nonvanishing_log_representation : Real.log (2 * r / 1) ≤ 2 * r := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC := mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [entropy_structure.joint_deficiency] at box
  simp only [mul_comm (A.Sub_scaled _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure structured_height_bound (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.finite_step_range_condition Y
  mean : Y.step_mean = ∑ l ∈ s, (y l).step_mean
  sc9_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤
      ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W),
    f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.field_map P Y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, dist (A.field_map P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem existence_of_structured_height_bound {C : ℝ} (hA : d.good_curve_structure C) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.finite_step_range_condition (y l)) (approximation_step_frobenius_approximation_convergence : ∀ l, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y l) r) (s : Finset ι)
    (hs : s.card * r ≤ ρ) :
    ∃ Y err, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Y (s.card * r) ∧ structured_height_bound d y C ρ s Y err := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simpa using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2,
      ⟨matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.zero_2, by simp [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero], fun _ => le_rfl, fun T => by simp [d.diameter_of_zero_is_zero], ?_⟩⟩
    intro P W _ f a h0 _
    have h : A.field_map P 0 = 0 := step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _
    simp [h, h0]
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs ⊢
    have hs' : s.card * r ≤ ρ := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hs
    obtain ⟨Y, err, box_nat, hY⟩ := ih hs'
    have ly : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y l) ρ := (approximation_step_frobenius_approximation_convergence l).mono (le_trans (by nlinarith) hs)
    have is_step_function_mono : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Y ρ := box_nat.mono hs'
    refine ⟨y l ⊞₂ Y, fun P => A.Sub_scaled P (y l) Y + err P, ?_,
      ⟨(fin l).box hY.fin, ?_, fun P => add_nonneg (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P _ _) (hY.sc9_nonneg P),
        ?_, ?_⟩⟩
    · simpa [add_mul, add_comm] using (approximation_step_frobenius_approximation_convergence l).box box_nat
    · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hY.mean, Finset.sum_insert hl]
    · intro T
      have k := subadditivity_with_prime_correction d hA hρ (fin l) hY.fin ly is_step_function_mono T
      have h := hY.height T
      rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      linarith
    · intro P W _ f a h0 hf
      simp only [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      rw [hf]
      have c0 := matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P (y l) Y
      have e0 := hY.sc9_nonneg P
      have s1 := Real.abs_le_sqrt ((d.projection_distance_and_join_bound one_pos (fin l) hY.fin (bounded_at_one_iff.2 ly)
        (bounded_at_one_iff.2 is_step_function_mono) P).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ 8 * (ρ : ℝ) * (A.Sub_scaled P (y l) Y + err P)))
      have s2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        8 * (ρ : ℝ) * err P ≤ 8 * ρ * (A.Sub_scaled P (y l) Y + err P))
      rw [abs_of_nonneg dist_nonneg] at s1
      have := mul_le_mul_of_nonneg_left s2 s.card.cast_nonneg
      push_cast
      linarith [hY.red P f a h0 hf,
        op_lipschitz (A.field_map P (y l)) (A.field_map P Y) (f (a l)) (f (∑ l ∈ s, a l)),
        dist_triangle (A.field_map P (y l ⊞₂ Y)) (A.field_map P (y l) ⊞₂ A.field_map P Y)
          (f (a l) ⊞₂ f (∑ l ∈ s, a l))]
end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
