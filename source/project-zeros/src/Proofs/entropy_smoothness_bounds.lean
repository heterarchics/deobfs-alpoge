module
public import Proofs.step_function_degree_bounds
import Proofs.move_group_energy_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace partition_degree_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (ν : A.geometric_data) {B : ℕ} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end partition_degree_bounds

namespace entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

section Helpers
variable (ν : A.geometric_data) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem algebraic_inequality_beta_bound {B β a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_kernel_cond : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε /
                   Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_beta_3 : 0 < β := by linarith
  have h_nonneg_26 : 0 < Λ := by
    rw [hΛ]
    positivity
  set s := √(ε / Λ)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = ε * ϱ / (2 * β * a) := by
    rw [Real.sq_sqrt (by positivity), hΛ]
    field_simp
  have e1 : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    rw [hΛ]
    field_simp
  have e2 : 2 * a / Λ = ϱ / β := by
    rw [hΛ]
    field_simp
  rw [e2] at ht
  have nested_bool_fin_sum_type : B * t ≤ β ^ 2 * (ϱ / β + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * t) ^ 2 = B ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * (B * (ϱ / β + 8 * s) ^ 2) := by gcongr
      _ = (β ^ 2 * (ϱ / β + 8 * s)) ^ 2 := by
        rw [mul_pow, ← pow_mul, hB]
        ring
  have am : 8 * β ^ 2 * a * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : (8 * β ^ 2 * a * s) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, s2]
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have eval_rename_sum_inr_eq_aeval_map : a * (β ^ 2 * (ϱ / β + 8 * s)) = β * a * ϱ + 8 * β ^ 2 * a * s := by field_simp
  have := mul_le_mul_of_nonneg_left nested_bool_fin_sum_type ha.le
  have := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hβ)
  linarith

private theorem smoothness_interpolation {R : ℝ} {N : ℕ} (hN : 0 < N) (hy : step_function_is_staircase y 1 R) : step_function_is_staircase y (1 / N) R := by
  refine ⟨fun b => ?_, hy.2⟩
  have valuation_bound_submodule : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show b / (1 / (N : ℝ)) = b * N by field_simp]
  have h1 : b ≤ 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ valuation_bound_submodule]
    exact Int.le_ceil _
  have h2 : 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) ≤ (⌈b⌉ : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ valuation_bound_submodule]
    have : ⌈b * N⌉ ≤ ⌈b⌉ * (N : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil b) valuation_bound_submodule.le)
    exact_mod_cast this
  have hb : y.step b = y.step ⌈b⌉ := by simpa using hy.1 b
  exact le_antisymm (hb.le.trans (y.anti h2)) (y.anti h1)

private theorem entropy_bound_with_beta [NeZero B] {I : Fin B →
    Finset pair_index_type_entropy_decomposition_determinant} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab_u_alpha (rescaled_eta (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        partition_degree_bounds.size ν c i ≤ a)
    {C₀ β : ℝ} (hC₀ : d.joint_deficiency_lower_bound C₀) (C0 : 0 ≤ C₀) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (h_beta_le_b : β ≤
        B) (ha : 1 < a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (successor_x : A.finite_step_range_condition y) (hy : step_function_is_staircase y 1 R) :
    -d.corrected_integral_def ν y ≤ 3 * β * a * norm_from_origin y.is_rat_of + (18 * C₀ + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have sl2_triple_module_conversion : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne B))
  set L := Real.log (2 + R * B * a)
  set n := norm_from_origin y.is_rat_of
  have n0 : 0 ≤ n := norm_nonneg_normed_cone_structure_3 _
  have x1 : 1 ≤ (R : ℝ) * B * a := by nlinarith [one_le_mul_of_one_le_of_one_le hR sl2_triple_module_conversion]
  have hL : 1 / 2 ≤ L := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith)
    linarith [Real.log_two_gt_d9]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have N2 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have projective_three_points : (N : ℝ) ≤ 3 * B * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) * a ^ 2 by positivity)
    nlinarith
  have valuation_bound_submodule : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := Nat.cast_pos.1 valuation_bound_submodule
  have nonvanishing_log_representation : Real.log (2 * R * N) ≤ 4 * L := by
    have key : 2 * R * N ≤ (2 + R * B * a) ^ 4 := by
      calc 2 * R * N ≤ 2 * R * (3 * B * a ^ 2) := by gcongr
        _ ≤ 6 * (R * B * a) ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hR sl2_triple_module_conversion]
        _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [sq_nonneg (R * B * a), sq_nonneg (R * B * a - 2)]
    calc _ ≤ Real.log ((2 + R * B * a) ^ 4) := Real.log_le_log (by positivity) key
      _ = 4 * L := by
        rw [Real.log_pow]
        norm_num
        rfl
  set ϱ := n + 1 / a with h_kernel_cond
  have h_scaled_norm_eq : a * ϱ = a * n + 1 := by
    rw [h_kernel_cond]
    field_simp
  have rho_pos_2 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_nonneg_26 : 0 < Λ := by positivity
  have lambda_over_n_le_one : Λ ≤ N := by
    have : Λ ≤ 2 * β * a * a := by
      have : 1 ≤ a * ϱ := by
        rw [h_scaled_norm_eq]
        nlinarith
      rw [hΛ, div_le_iff₀ rho_pos_2]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * β * a)]
    nlinarith [mul_le_mul_of_nonneg_right h_beta_le_b (sq_nonneg a)]
  set ε := (2 * C₀ + 3) * R * L
  have h_zero_smul : 0 < L := by linarith
  have ε0 : 0 < ε := by positivity
  have e : ((R * N : ℕ) : ℝ) * (1 / N) = R := by
    push_cast
    field_simp
  obtain ⟨t, ht, hD⟩ := partition_degree_bounds.inverse_error_bounded (r := R *
      N) d ν c hI fixed hs hC₀ (by positivity : (0 : ℝ) < 1 / N)
    h_nonneg_26 ε0 (by rw [e, div_le_iff₀ valuation_bound_submodule]; nlinarith)
    (by
      rw [e, show 2 * (R : ℝ) / (1 / N) = 2 * R * N by field_simp]
      have := mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg C0 (by linarith : (0 : ℝ) ≤ R))
      have : Λ * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one valuation_bound_submodule]
        exact lambda_over_n_le_one
      nlinarith)
    (by rw [e]; exact ⟨successor_x, smoothness_interpolation hN hy⟩)
  have hc := algebraic_inequality_beta_bound hβ hB (by linarith) rho_pos_2 ε0.le hΛ ht
  have : Λ / 2 * n ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr
    have := one_div_pos.2 (by linarith : 0 < a)
    linarith
  have : β * (a * ϱ) = β * a * n + β := by
    rw [h_scaled_norm_eq]
    ring
  have h_lower_bound_18 : 1 ≤ 2 * R * L := by
    have := mul_le_mul hR hL (by norm_num) (by linarith)
    linarith
  have : β ≤ β ^ 2 * (2 * R * L) :=
    (le_self_pow₀ hβ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg β) h_lower_bound_18)
  linarith

private theorem bound {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab_u_alpha (rescaled_eta (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        partition_degree_bounds.size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.joint_deficiency_lower_bound C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (successor_x : A.finite_step_range_condition y)
    (hy : step_function_is_staircase y 1 R) : -d.corrected_integral_def ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_from_origin y.is_rat_of + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R *
          B * a) := by
  have valuation_maximal_ideal_adjoin : 0 < B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (c ⟨2, Nat.prime_two⟩).elim0
  have : NeZero B := ⟨valuation_maximal_ideal_adjoin.ne'⟩
  have sl2_triple_module_conversion : (1 : ℝ) ≤ B := Nat.one_le_cast.2 valuation_maximal_ideal_adjoin
  have a0 : 0 ≤ a := (partition_degree_bounds.size_nonneg_energy_approximation_bounds ν c ⟨0, valuation_maximal_ideal_adjoin⟩).trans (hs _)
  have e2 : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have bounded_rational_projection_from_linear_map : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_beta_le_iterate : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow sl2_triple_module_conversion (by norm_num)
  have h_beta_le_b : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le sl2_triple_module_conversion (by norm_num)
  have h_b_le_power : (B : ℝ) ≤ ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← e2]
    exact Real.self_le_rpow_of_one_le sl2_triple_module_conversion (by norm_num)
  rw [e2]
  generalize (B : ℝ) ^ (3 / 4 : ℝ) = β at bounded_rational_projection_from_linear_map h_beta_le_iterate h_beta_le_b h_b_le_power ⊢
  have n0 : 0 ≤ norm_from_origin y.is_rat_of := norm_nonneg_normed_cone_structure_3 _
  have L : 1 / 2 ≤ Real.log (2 + R * B * a) := by
    have : 0 ≤ (R : ℝ) * B * a := by positivity
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith),
        Real.log_two_gt_d9]
  have pair_relation_def : (0 : ℝ) ≤ R := R.cast_nonneg
  have P0 : 0 ≤ β ^ 2 * R * Real.log (2 + R * B * a) := by positivity
  by_cases small : a ≤ 1 ∨ R = 0
  ·
    have hp := partition_degree_bounds.distance_from_partial_construction_bound d ν c hs .univ successor_x
    rw [partition_degree_bounds.univ_eq_nu] at hp
    have nR : norm_from_origin y.is_rat_of ≤ R := partition_degree_bounds.bounded_implies_diameter_bound (partition_degree_bounds.sub_unit_trivial A) R.cast_nonneg hy
    have and_of_pred : a * norm_from_origin y.is_rat_of ≤ R := by
      rcases small with h | h
      · nlinarith
      · subst h
        push_cast at nR ⊢
        nlinarith
    have := mul_le_mul h_b_le_power and_of_pred (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ C * Real.log (2 + R * B * a) by nlinarith) (show 0 ≤
        β ^ 2 * R by positivity)
    have : 0 ≤ β * a * norm_from_origin y.is_rat_of := by positivity
    nlinarith
  · push Not at small
    have := entropy_bound_with_beta d ν c hI fixed hs hC₀ C0 h_beta_le_iterate bounded_rational_projection_from_linear_map h_beta_le_b small.1 (Nat.one_le_cast.2
        (Nat.pos_of_ne_zero small.2)) successor_x hy
    have := mul_le_mul_of_nonneg_right hC P0
    have : 0 ≤ β * a * norm_from_origin y.is_rat_of := by positivity
    nlinarith

end Helpers

theorem eventually_valid_constant : ∀ᶠ C in atTop, d.partitioned_height_bound C := by
  obtain ⟨C₀, hC₀, C0⟩ := (d.uniform_measure_on_symmetric_interval.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed hs y R successor_x hy
  rw [← partition_degree_bounds.distance_invariant_under_move_energy_approximation_bounds_3 d ν g⁻¹ successor_x, ← partition_degree_bounds.invariant_under_action_energy_approximation_bounds g⁻¹ y]
  refine bound d (partition_degree_bounds.move ν g⁻¹) c hI (fun ℓ hℓ h hh => ?_)
    (fun i => (partition_degree_bounds.move_preserves_size ν c g⁻¹ i).trans_le (hs i)) hC₀ C0 hC (successor_x.cyclic_permutation g⁻¹)
    (partition_degree_bounds.diophantine_approx_preserved_under_action g⁻¹ (bounded_at_one_iff.2 hy))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  conv_rhs => rw [← fixed ℓ hℓ h hh]
  rw [smul_smul, smul_smul]
  congr 1
  group

end entropy_structure
end entropy_decomposition_determinant
