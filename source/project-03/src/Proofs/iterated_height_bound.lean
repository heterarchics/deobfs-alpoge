import Proofs.harmonic_transfer_structure
import Proofs.iterated_bound_shifts
import Proofs.height_bound_multivariable
import Proofs.lattice_congruence_quadratic
import Proofs.theta_lattice_quasi_periodicity
import Proofs.theta_series_quadratic_forms_2

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype matrix_quadratic_forms multivariable_power_series_bounds ring_automorphism_lifting.K
open scoped Nat

namespace iterated_degree_height_bounds

variable {H : ℕ → ℕ} {b n x : ℕ} (h : good_function_structure_probabilistic_independence_bounds H)
include h

theorem iterated_bound_plus_74 (hx : x ≤ H^[n] b) : auxiliary_degree_bound_multivariable_power_series_bounds x ≤ H^[n + 30] b := by
  unfold auxiliary_degree_bound_multivariable_power_series_bounds
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterate_ge_thousand h (by decide) (by omega)
    | apply bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterated_bound_plus_12 h | apply bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterated_bound_plus_18 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem iterated_bound_plus_97 (hx : x ≤ H^[n] b) : auxiliary_height_coefficient x ≤ H^[n + 32] b := by
  unfold auxiliary_height_coefficient
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply iterated_bound_plus_74 h | apply bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterated_bound_plus_18 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

end iterated_degree_height_bounds

theorem lift_preserves_third_property_admissible_structure_main_existence_3 : iterated_degree_height_bounds := by
  intro G G' hG hF g M k n A δ _ Φ hM h₄ hk hcov hsize e r hr h_error_bound_eq τ hτ
  obtain ⟨S, _, X, hA, decay, cubic_growth_dominance, fibre, -, s, hX⟩ := hF g M k n A δ Φ hM h₄ hk hcov hsize
  have h_continuous_bound : M ≠ 0 := by
    have : 0 < def_factorial_power_bound g := by
      unfold def_factorial_power_bound
      positivity
    omega
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  obtain ⟨c, hc, hl⟩ := cubic_growth_dominance r hr
  obtain ⟨s', index_map_x, neg_varpi_le_xi, c', d', c₀, -, -, -, hf⟩ := X.reduce s ξ hξ
  obtain ⟨j, hj⟩ := hl s' index_map_x neg_varpi_le_xi
  have kernel_nonzero : X.form s' index_map_x j ≠ 0 := norm_pos_iff.1 ((mul_pos hc (Real.exp_pos _)).trans_le hj)
  have hΦ : Φ τ j ≠ 0 := by
    intro z
    have := congrFun hf j
    rw [h₁] at this
    simp only [z, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.smul_apply,
      smul_eq_mul, pow_zero, mul_one] at this
    exact mul_ne_zero (pow_ne_zero _ c₀) kernel_nonzero this.symm
  refine ⟨fun z => hΦ (congrFun z j), ?_⟩
  rintro L _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds h_continuous_bound h₄ hτ
  have hle : 4 ^ g ≤ 4 * k * (4 ^ g * (e + 1)) := by
    have : 1 ≤ 4 * k * (e + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 ^ g = 1 * 4 ^ g := (one_mul _).symm
      _ ≤ 4 * k * (e + 1) * 4 ^ g := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have card : Fintype.card (connected_decomposition_group_action (Fin g) 2) + (4 * k * (4 ^ g * (e + 1)) - 4 ^ g) = 4 * k * (4 ^ g * (e + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have error_bound_expression_approximation_error_bounds_3_3 : ((4 ^ g * (e + 1) : ℕ) : ℝ) * (4 * r) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
    push_cast
    linarith
  have key := X.height_bound_main_multivariable_power_series_bounds hA (decay χ hχ) (cubic_growth_dominance r hr) error_bound_expression_approximation_error_bounds_3_3 card L i y 1 (w ^ 4) s ξ hξ κ 1
    ((n : ℂ) ^ 4 * κ' ^ 4) (h₀.trans hy) ((fibre s ξ).trans (funext fun _ => by simp))
    (h₁.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, twisted_eval_symmetric_case hτ.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have hC : (auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) ≤
      G' (g + M + k + A + e) := by
    have g₀ := hG.1
    have a₁ : G (g + M + A) ≤ G^[4] (g + M + k + A + e) :=
      g₀.up (i := 1) (g₀.1 (by omega : g + M + A ≤ g + M + k + A + e)) (by norm_num)
    have a₂ : 4 * k ≤ G^[4] (g + M + k + A + e) :=
      g₀.dual_scalar_mul_le (bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterate_ge_thousand g₀ (by norm_num) (by norm_num))
        ((by omega : k ≤ g + M + k + A + e).trans (g₀.le_iterate_self 3 _))
    have a₃ : 4 ^ g * (e + 1) ≤ G^[4] (g + M + k + A + e) :=
      g₀.dual_scalar_mul_le (g₀.two_pow_q_le_C (bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterate_ge_thousand g₀ (by norm_num) (by norm_num))
          ((by omega : g ≤ g + M + k + A + e).trans (g₀.le_iterate_self 2 _)))
        (g₀.norm_add_le_of_le_padic_norm_bounds_and_embeddings ((by omega : e ≤ g + M + k + A + e).trans (g₀.le_iterate_self 2 _))
          (bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterate_ge_thousand g₀ (by norm_num) (by norm_num)))
    have a₄ := bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.four_var_iterated_bound_plus_12 g₀ a₁ a₂ (Nat.zero_le _) a₃
    exact_mod_cast hG.le (iterated_degree_height_bounds.iterated_bound_plus_97 g₀ a₄) (by norm_num)
  rw [logHeight_pow, Nat.cast_sub hle] at key
  simp only [CharP.cast_eq_zero, zero_mul, add_zero] at key
  push_cast at key
  have d : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have Y := logHeight_nonneg y
  have P : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have u : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  generalize (4 : ℝ) ^ g = E at key P
  generalize (e : ℝ) + 1 = U at key u ⊢
  generalize (auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) = C at key hC
  have q : (0 : ℝ) < 4 * E * U := mul_pos (by linarith) (by linarith)
  have v : ((k : ℝ) - 1 / U) * logHeight y * (4 * E * U) = 4 * k * (E * U) * logHeight y - 4 * E * logHeight y := by
    field_simp
  refine le_of_mul_le_mul_right ?_ q
  rw [v]
  have r₁ : C * finrank ℚ L ≤ 4 * E * U * (G' (g + M + k + A + e) * finrank ℚ L) := by
    have : (1 : ℝ) ≤ 4 * E * U := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hC d, mul_nonneg (Nat.cast_nonneg (α := ℝ) (G' (g + M + k + A + e))) d]
  nlinarith

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
