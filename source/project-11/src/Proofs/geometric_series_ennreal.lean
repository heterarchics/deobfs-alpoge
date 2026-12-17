import Proofs.witt_vector_tsum_identities
import Auxiliary.geometric_series_inequalities

open scoped ENNReal
open Finset

namespace bounded_height_framework.witt_vector_weighted_frobenius

theorem inv_one_minus_ennreal_eq_ofReal_inv {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using valuation_weight_filtration.main_structure_unitary_approximation_setup.inv_one_minus_pow_eq_ofReal_inv hr one_pos

theorem geometric_ratio_ennreal {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [inv_one_minus_ennreal_eq_ofReal_inv hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem tsum_k_times_r_pow_k {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have monic_root_height_bound : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := valuation_weight_filtration.main_structure_unitary_approximation_setup.ennreal_lt_one_toReal_lt_one hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have log_height_bound : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal monic_root_height_bound]
  simp_rw [log_height_bound]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, inv_one_minus_ennreal_eq_ofReal_inv hr,
    ← ENNReal.ofReal_toReal monic_root_height_bound, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem multidim_tsum_a_j_times_prod_r_pow {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [tsum_prod_swap n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases boolean_component_weight : v = j
    · subst boolean_component_weight
      simp [tsum_k_times_r_pow_k (hr v)]
    · simp [boolean_component_weight, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem one_div_x_minus_one_le_exp_ratio {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem sum_p_pow_j_plus_one_le_two_p_pow_m {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

private noncomputable def r_j_def (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  boltzmann_factor p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def f_j_def (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((r_j_def p m T j).toReal / (1 - (r_j_def p m T j).toReal))

private theorem r_j_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    r_j_def p m T j < 1 :=
  pow_lt_one₀ zero_le (lt_one_witt_vector_weighted_frobenius_3 hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem eq_prod_inv_one_minus_r_j (p m : ℕ) (T : ℝ) :
    card_sum_le_nq_pow_100 p m T = ∏ j, (1 - r_j_def p m T j)⁻¹ :=
  geometric_series_product_formula _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

private theorem tsum_alpha_weighted_eq_sum_f_j {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (digit_value p α : ℝ≥0∞) * boltzmann_factor p m T ^ ratio_mod_p p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (r_j_def p m T j * (1 - r_j_def p m T j)⁻¹) *
        ∏ v, (1 - r_j_def p m T v)⁻¹ := by
  have h_inv_weight_sq : ∀ α : Fin m → ℕ, boltzmann_factor p m T ^ ratio_mod_p p α = ∏ j, r_j_def p m T j ^ α j := by
    intro α
    simp only [ratio_mod_p, r_j_def, ← pow_mul, prod_pow_eq_pow_sum]
  have h_vanishes : ∀ α : Fin m → ℕ, (digit_value p α : ℝ≥0∞) * boltzmann_factor p m T ^ ratio_mod_p p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, r_j_def p m T v ^ α v) := by
    intro α
    rw [h_inv_weight_sq, digit_value, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [h_vanishes]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, multidim_tsum_a_j_times_prod_r_pow _ (r_j_lt_one hp hT) j]
  ring

private theorem f_j_nonneg {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ f_j_def p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (valuation_weight_filtration.main_structure_unitary_approximation_setup.ennreal_lt_one_toReal_lt_one (r_j_lt_one hp hT j)).le))

private theorem r_j_to_real_equals_exp (p m : ℕ) (T : ℝ) (j : Fin m) :
    (r_j_def p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [r_j_def, boltzmann_factor, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem f_j_lower_bound {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ f_j_def p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (one_div_x_minus_one_le_exp_ratio hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [f_j_def, r_j_to_real_equals_exp]
  refine le_of_eq_of_le ?_ h
  field_simp

private theorem sum_f_j_lower_bound_harmonic {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, f_j_def p m T j := by
  have h_upper_bound := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => f_j_lower_bound hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have log2_lower_bound : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have h_geom_sum := sum_p_pow_j_plus_one_le_two_p_pow_m (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, log2_lower_bound] at h_upper_bound
  linarith

theorem partition_nonzero_finite_main : partition_nonzero_finite := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, f_j_def p m T j, sum_nonneg fun j _ => f_j_nonneg hp hT j,
    sum_f_j_lower_bound_harmonic hp hT, ?_⟩
  · rw [eq_prod_inv_one_minus_r_j]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [eq_prod_inv_one_minus_r_j]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (r_j_lt_one hp hT j)).ne'
  · rw [tsum_alpha_weighted_eq_sum_f_j hp hT, eq_prod_inv_one_minus_r_j,
      ENNReal.ofReal_sum_of_nonneg fun j _ => f_j_nonneg hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [f_j_def, ENNReal.ofReal_mul (by positivity),
      geometric_ratio_ennreal (r_j_lt_one hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end bounded_height_framework.witt_vector_weighted_frobenius
