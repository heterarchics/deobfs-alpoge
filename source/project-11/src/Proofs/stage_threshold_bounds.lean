import Proofs.index_type_convenience
import Proofs.bounded_height_base

section

namespace multivariate_polynomial_homogeneous

open NumberField

theorem diophantine_approximation_height_bounds.good_point_structure_auxiliary_data_good_points.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : diophantine_approximation_height_bounds.good_point_structure_auxiliary_data_good_points d ε A) :
    diophantine_approximation_height_bounds.good_point_structure_auxiliary_data_good_points d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (bounded_height_framework.nonneg_bounded_height_framework x)
  linarith [h F hF x h0 h1]

theorem threshold_lower_bounds_multivariate_polynomial_homogeneous {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ ∧ 50 * d ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ ∧
      ∀ j < d + 1, bounded_height_framework.height_bound_monomial_system.degree_sequence d s l m κ j ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1) + bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) := by
    unfold bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core; positivity
  have h2 : 100 * d * r ^ 4 ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1) + bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) ≤
      bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem sum_bound_by_next_stage {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (i + 1) ≤ bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1 + 1) = 8 * d * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) := by
      unfold bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup; ring
    have := Nat.le_mul_of_pos_left (bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem stage_monotone {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ i ≤ bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem stage_lower_bound {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) := by
  simpa [bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup] using stage_monotone hd κ (show 1 ≤ j + 1 by omega)

theorem log_abs_nonneg_multivariate_polynomial_homogeneous (x : ℤ) : 0 ≤ bounded_height_framework.negation_vector x :=
  Real.log_nonneg (le_max_left _ _)

theorem house_nonneg_multivariate_polynomial_homogeneous_2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ bounded_height_framework.height_bound_monomial_system.log_house x :=
  Real.log_nonneg (le_max_left _ _)

theorem discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous (F : Type) [Field F] [NumberField F] :
    1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
  linarith

theorem abs_val_submultiplicative (x y : ℤ) : bounded_height_framework.negation_vector (x * y) ≤ bounded_height_framework.negation_vector x + bounded_height_framework.negation_vector y := by
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem norm_bounded_by_house_pow {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem abs_norm_bounded_by_house_times_degree {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    bounded_height_framework.negation_vector (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house x := by
  unfold bounded_height_framework.negation_vector bounded_height_framework.height_bound_monomial_system.log_house
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((norm_bounded_by_house_pow x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem house_of_small_integer {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    bounded_height_framework.height_bound_monomial_system.log_house (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold bounded_height_framework.height_bound_monomial_system.log_house
  linarith

end multivariate_polynomial_homogeneous
