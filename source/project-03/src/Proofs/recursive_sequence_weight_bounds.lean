module
public import Proofs.bounded_height_covering

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_monomial_system

theorem algebraic_inequality_main_bound {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have theta_series_eq : s ≤ s * w := le_mul_of_one_le_right hs hw
  have h_zero_smul : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) h_zero_smul)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have reduction_coordinate_height_dichotomy : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have h_moller_2 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) h_moller_2
  have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem algebraic_inequality_with_parameters {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have le_mul_of_one : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have moller_char_formula : 0 ≤ d * κ := by positivity
  have h_quadratic_form_lattice_bounds : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 moller_char_formula
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left h7 h0
  have h_sub_ne_zero := mul_le_mul_of_nonneg_left h_quadratic_form_lattice_bounds h0
  have eval_sum_result := mul_nonneg h0 hS0
  nlinarith

theorem recursive_sequence_partial_sum_bound {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, exists_renaming_subgroup d κ (i + 1) ≤ exists_renaming_subgroup d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : exists_renaming_subgroup d κ (j + 1 + 1) = 8 * d * exists_renaming_subgroup d κ (j + 1) := by unfold exists_renaming_subgroup; ring
    have := Nat.le_mul_of_pos_left (exists_renaming_subgroup d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem recursive_sequence_monotonicity_height_bound_monomial_system {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : exists_renaming_subgroup d κ i ≤ exists_renaming_subgroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem recursive_sequence_lower_bound {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ exists_renaming_subgroup d κ (j + 1) := by
  have := recursive_sequence_monotonicity_height_bound_monomial_system hd κ (show 1 ≤ j + 1 by omega)
  rwa [exists_renaming_subgroup, pow_one] at this

theorem threshold_quantity_triple_lower_bound {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ threshold_k d r s l m κ ∧ 50 * d ≤ threshold_k d r s l m κ ∧ ∀ j < d + 1, degree_sequence d s l m κ j ≤ threshold_k d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1) := by unfold spectral_decomposition_core; positivity
  have h2 : 100 * d * r ^ 4 ≤ threshold_k d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1) ≤ threshold_k d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (recursive_sequence_monotonicity_height_bound_monomial_system hd κ hj.le)

theorem weight_function_scales_linearly (d r s l m κ : ℕ) (ω : finite_index_full_lattice r → ℝ) {J : ℝ} (left_kernel_of_one_minus_eps : 0 < J) (j : ℕ) :
    indicator_nnreal_module_map_teichmuller d r s l m κ (fun x => ω x / J) j = indicator_nnreal_module_map_teichmuller d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [indicator_nnreal_module_map_teichmuller]; ring
  | succ j => simp only [indicator_nnreal_module_map_teichmuller, max_div_div_right left_kernel_of_one_minus_eps.le]; ring

theorem weight_function_nonnegativity {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : finite_index_full_lattice r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ indicator_nnreal_module_map_teichmuller d r s l m κ ω j := by
  have h1 := h finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J
  have h2 := h finite_index_full_lattice.index_three
  have h3 := h finite_index_full_lattice.index_zero_index_type_convenience
  have h4 := h finite_index_full_lattice.index_one_index_type_convenience
  have h5 := h finite_index_full_lattice.c
  have reduction_coordinate_height_dichotomy := h finite_index_full_lattice.m
  have h7 : 0 ≤ max (ω finite_index_full_lattice.a) (max (ω finite_index_full_lattice.b) (ω finite_index_full_lattice.c)) := (h finite_index_full_lattice.a).trans (le_max_left _ _)
  have z_sub_x_ne_zero : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [indicator_nnreal_module_map_teichmuller]; positivity
  | succ j => simp only [indicator_nnreal_module_map_teichmuller]; positivity

theorem opaque_function_lower_bound_8d (d t : ℕ) : 8 * d ≤ rank_bound_height_bound_monomial_system d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold rank_bound_height_bound_monomial_system
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem lambda_parameter_lower_bound (s d t : ℕ) : 2 * s + 1 ≤ s_eq_lam s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold s_eq_lam
  rw [mul_assoc]
  omega

end bounded_height_framework.height_bound_monomial_system
