module

public import Proofs.step_function_degree_bounds
public import Proofs.entropy_smoothness_bounds
public import Proofs.move_group_energy_bounds
public import Proofs.lower_bound_thresholds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace partition_degree_bounds
private theorem energy_inequality_energy_approximation_bounds_2 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_kernel_cond : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_beta_3 : 0 < β := one_pos.trans_le hβ
  have h_nonneg_13 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have power_param : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have inequality_n_times_h_over_Q : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem log_bound_with_ceiling {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem height_scaling_bound {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {R N : ℕ} (hN : 0 < N)
    (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : step_function_is_staircase y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (bounded_at_one_iff.2 h).2⟩
  have triangular_action_conditions : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have joint_condition_transfer : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ triangular_action_conditions, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ triangular_action_conditions]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, joint_condition_transfer]

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (ν : A.geometric_data) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem entropy_bound_with_beta [NeZero B] {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ lift_matrix_invariance (submodule_family_from_aux (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.triangle_and_distance_bounds C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (h_beta_le_b : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (successor_x : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    -d.corrected_integral_def ν y ≤ 3 * β * a * p_adic_norm_formula y.is_rat_of + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have germ_valuation_axioms : (1 : ℝ) ≤ B := hβ.trans h_beta_le_b
  have log_bound_result_2 := log_bound_with_ceiling hR germ_valuation_axioms ha
  have unit_factor_two : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have le_ceil_bound : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have height_bound_implications : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0_in_domain_X := norm_nonneg_normed_cone_structure_3 y.is_rat_of
  set ϱ := p_adic_norm_formula y.is_rat_of + a⁻¹ with h_kernel_cond
  have h_scaled_norm_eq : a * ϱ = a * p_adic_norm_formula y.is_rat_of + 1 := by rw [h_kernel_cond]; field_simp
  have rho_pos_2 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_nonneg_13 : 0 < Λ := by positivity
  have lambda_over_n_le_one : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ rho_pos_2]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [h_scaled_norm_eq]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := inverse_error_bounded d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L) (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) h_nonneg_13 (by positivity) (by rw [range]; exact (inv_le_one_of_one_le₀ height_bound_implications).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left log_bound_result_2 (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left lambda_over_n_le_one (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left unit_factor_two (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨successor_x, by rw [range]; exact height_scaling_bound hN hy⟩
  have total := energy_inequality_energy_approximation_bounds_2 hβ hB (by positivity) rho_pos_2 (by positivity) hΛ ht
  have penalty : Λ / 2 * p_adic_norm_formula y.is_rat_of ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have def_complement_element : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * p_adic_norm_formula y.is_rat_of + 1) := by rw [h_scaled_norm_eq]
  linarith

private theorem trivial_bound_energy_approximation_bounds [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ} (small : a ≤ 1 ∨ R = 0)
    (successor_x : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : -d.corrected_integral_def ν y ≤ B * R := by
  have a0 : 0 ≤ a := (size_nonneg_energy_approximation_bounds ν c 0).trans (size_le 0)
  have le := distance_from_partial_construction_bound d ν c size_le .univ successor_x
  have range := bounded_implies_diameter_bound (sub_unit_trivial A) R.cast_nonneg (bounded_at_one_iff.2 hy)
  rw [univ_eq_x] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ lift_matrix_invariance (submodule_family_from_aux (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.triangle_and_distance_bounds C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (successor_x : A.finite_step_range_condition y)
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : -d.corrected_integral_def ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * p_adic_norm_formula y.is_rat_of + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have a0 : 0 ≤ a := (size_nonneg_energy_approximation_bounds ν c 0).trans (size_le 0)
  have germ_valuation_axioms : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow germ_valuation_axioms (by norm_num)
  have h_beta_le_b : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le germ_valuation_axioms (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have h_b_le_power : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le germ_valuation_axioms (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have unit_factor_two : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0_in_domain_X := norm_nonneg_normed_cone_structure_3 y.is_rat_of
  have main_rank_bound : 2 ≤ C := by linarith
  rw [two] at h_b_le_power ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.corrected_integral_def ν y ≤ B * R := trivial_bound_energy_approximation_bounds d ν c size_le small successor_x hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (entropy_bound_with_beta d ν c hI fixed size_le hC₀ C0 hβ four h_beta_le_b small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) successor_x hy).trans ?_
    gcongr
    norm_num
end partition_degree_bounds

namespace entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.constant_upgrade {C₀ C : ℝ} (box : d.triangle_and_distance_bounds C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) : d.partitioned_height_bound C := by
  intro B I g ν c a hI fixed size_le y R successor_x hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← partition_degree_bounds.distance_invariant_under_move_energy_approximation_bounds_3 d ν g⁻¹ successor_x, ← partition_degree_bounds.approx_map_preserves_norm g⁻¹ y]
  refine partition_degree_bounds.bound d _ c hI (fun ℓ hℓ h hh => ?_) (fun i => (partition_degree_bounds.move_preserves_size ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (successor_x.map_submodule_by_linear g⁻¹) (bounded_at_one_iff.1 (partition_degree_bounds.preserved_under_action g⁻¹ (bounded_at_one_iff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.constant_upgrade_numeric {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.partitioned_height_bound C :=
  bounded_height_framework.E.gaussian_moment_pi_bound.constant_upgrade d (box := bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_96 d (le_refl (96 : ℝ))) (C0 := by norm_num) hC

end entropy_structure
end entropy_decomposition_determinant
