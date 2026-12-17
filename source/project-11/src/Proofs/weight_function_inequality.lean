import Proofs.stage_threshold_bounds
import Proofs.monomial_one_degree_bounds
import Proofs.bounded_height_base

open scoped BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

private theorem arithmetic_inequality_with_parameters_multivariate_polynomial_homogeneous {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have h_moller : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) h_moller,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem arithmetic_inequality_second {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have le_mul_of_one : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have h_quadratic_form_lattice_bounds : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have moller_char_formula : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left moller_char_formula h0, mul_le_mul_of_nonneg_left h_quadratic_form_lattice_bounds h0, mul_nonneg h0 hS0]

theorem scaling_homogeneity_multivariate_polynomial_homogeneous (d r s l m κ : ℕ) (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) {J : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (j : ℕ) : bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ (fun x => τ x / J) j = bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller]; ring
  | succ j => simp only [bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller, max_div_div_right left_kernel_of_one_minus_eps.le]; ring

theorem nonnegativity_of_construction {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ τ j := by
  have := hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two
  have := hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three
  have := hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience
  have := hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience
  have := hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.c
  have := hτ bounded_height_framework.height_bound_monomial_system.index_type_convenience.m
  have : 0 ≤ max (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.a) (max (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.b) (τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller] <;> positivity

theorem eight_d_leq_dim_bound (d t : ℕ) : 8 * d ≤ bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem two_s_plus_one_leq_bound (s d t : ℕ) :
    2 * s + 1 ≤ bounded_height_framework.height_bound_monomial_system.s_eq_lam s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [bounded_height_framework.height_bound_monomial_system.s_eq_lam, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem main_inequality_with_norm {s m κ d t : ℕ} {h o : ℝ}
    {z : bounded_height_framework.height_bound_monomial_system.index_type_convenience (bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : bounded_height_framework.height_bound_monomial_system.solution_constraints d (bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t * o ≤ h) (j : ℕ) :
    bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d (bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t) s (bounded_height_framework.height_bound_monomial_system.s_eq_lam s d t) m κ (fun x => bounded_height_framework.height_bound_monomial_system.log_house (z x)) j +
        h ≤
      bounded_height_framework.height_bound_monomial_system.degree_sequence d s (bounded_height_framework.height_bound_monomial_system.s_eq_lam s d t) m κ j *
        bounded_height_framework.negation_vector (Algebra.norm ℤ (z (bounded_height_framework.height_bound_monomial_system.index_to_variable (bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have sc_inv_t_pow_a : (bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t : ℝ) = 22 * w := by rw [hw, bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system]; push_cast; ring
    have el : (bounded_height_framework.height_bound_monomial_system.s_eq_lam s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, bounded_height_framework.height_bound_monomial_system.s_eq_lam]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have h_y_ge_o : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← sc_inv_t_pow_a]
    have hy0 : 0 ≤ y := ho.trans h_y_ge_o
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have algebra_extension_property_valuation_approximation_main : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.lam_ge_100 bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two (by simp)
    have h2 := fd.lam_ge_100 bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [sc_inv_t_pow_a, ← hy] at h3 h4
    have nonzero_weight_existence_main_implication_chains_2 : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [sc_inv_t_pow_a, nonzero_weight_existence_main_implication_chains_2] at h5
    have hT : (1 : ℝ) ≤ bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core; positivity))
    have := arithmetic_inequality_with_parameters_multivariate_polynomial_homogeneous (S := bounded_height_framework.height_bound_monomial_system.log_house (z .index_two) + bounded_height_framework.height_bound_monomial_system.log_house (z .index_three))
      (a := bounded_height_framework.height_bound_monomial_system.log_house (z .index_zero_index_type_convenience) + bounded_height_framework.height_bound_monomial_system.log_house (z .index_one_index_type_convenience))
      (N := bounded_height_framework.negation_vector (Algebra.norm ℤ (z .constant_1))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have e_map_i_idempotent : ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (bounded_height_framework.height_bound_monomial_system.s_eq_lam s d t - (2 * s + 1)) : ℕ) : ℝ) =
        bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (two_s_plus_one_leq_bound s d t), el]
      push_cast
      ring
    dsimp only [bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller, bounded_height_framework.height_bound_monomial_system.degree_sequence, bounded_height_framework.height_bound_monomial_system.index_to_variable]
    rw [e_map_i_idempotent, sc_inv_t_pow_a, el]
    linarith
  | succ j =>
    have h1 := fd.lam_ge_100 bounded_height_framework.height_bound_monomial_system.index_type_convenience.a (by simp)
    have h2 := fd.lam_ge_100 bounded_height_framework.height_bound_monomial_system.index_type_convenience.b (by simp)
    have h3 := fd.lam_ge_100 bounded_height_framework.height_bound_monomial_system.index_type_convenience.c (by simp)
    have h4 : (8 * d : ℝ) ≤ bounded_height_framework.height_bound_monomial_system.rank_bound_height_bound_monomial_system d t := by exact_mod_cast eight_d_leq_dim_bound d t
    dsimp only [bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller, bounded_height_framework.height_bound_monomial_system.degree_sequence, bounded_height_framework.height_bound_monomial_system.index_to_variable]
    rw [Finset.sum_range_succ]
    exact arithmetic_inequality_second hd' κ.cast_nonneg (by exact_mod_cast stage_lower_bound hd κ j)
      (by exact_mod_cast sum_bound_by_next_stage hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.implies_E

end multivariate_polynomial_homogeneous
