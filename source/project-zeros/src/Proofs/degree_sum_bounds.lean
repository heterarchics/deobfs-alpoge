module

public import Proofs.degree_increment_sieve
public import Proofs.finset_sum_shift_collapse
public import Proofs.resultant_ring_map
public import Proofs.matrix_kernel_image

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem top_if_divisible (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (m * s v)) (e : ℕ) : sub_infimum E s (-(m : ℤ)) e = ⊤ := by
  simp only [sub_infimum, sub_step]
  refine iInf_eq_top.mpr fun v => ?_
  have reduce_polynomial_identity_to_S : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [reduce_polynomial_identity_to_S, matrix_step_filtration_foundations.pi_map_top]
  apply matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_image_top_of_surjective
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (matrix_step_filtration_foundations.matrix_map_det_nonzero (E.det v) e)

theorem deg_zero_outside_range (d : entropy_structure A) {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : d.deg (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, d.degree_top_eq_zero_height_and_prime_bounds_2]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, d.degree_bot_eq_zero_height_and_prime_bounds_2]

theorem sum_diff_w_bound (w : ℤ → ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1) (c : ℤ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (w (c + t) - w (c + t + 5)) ≤ 5 := by
  have hsplit : ∀ t : ℕ, w (c + t) - w (c + t + 5) =
      ∑ j ∈ Finset.range 5, (w (c + j + t) - w (c + (j + 1 : ℕ) + t)) := by
    intro t
    rw [Finset.sum_range_sub' (fun j : ℕ => w (c + j + t)) 5]
    simp only [Nat.cast_zero, add_zero, Nat.cast_ofNat]
    congr 2 <;> ring
  rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range 5,
      ∑ t ∈ Finset.range T, (w (c + j + t) - w (c + (j + 1 : ℕ) + t)) ≤ 1 := by
    intro j _
    have hcol : ∀ t : ℕ, w (c + (j + 1 : ℕ) + t) = w (c + j + (t + 1 : ℕ)) := by
      intro t
      congr 1
      push_cast
      ring
    simp only [hcol]
    rw [Finset.sum_range_sub' (fun t : ℕ => w (c + j + t)) T]
    simp only [Nat.cast_zero, add_zero]
    linarith [h1 (c + j), h0 (c + j + T)]
  calc _ ≤ ∑ j ∈ Finset.range 5, (1 : ℝ) := Finset.sum_le_sum hinner
    _ = 5 := by simp

theorem log_inequality_sg {sg : ℕ} (hsg : 1 ≤ sg) :
    ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 ≤
      4 * sg * Real.log (24 * sg) := by
  have hr : 1 < 3 * sg + 1 := by omega
  have house_pow_le_pow_house : 2 ^ (Nat.clog 2 (3 * sg + 1)) ≤ 2 * (3 * sg + 1) := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hr
    have hc : 1 ≤ Nat.clog 2 (3 * sg + 1) := Nat.clog_pos (by norm_num) (by omega)
    have : 2 ^ (Nat.clog 2 (3 * sg + 1)) = 2 * 2 ^ (Nat.clog 2 (3 * sg + 1)).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
    omega
  have nonvanishing_log_representation : (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 ≤ Real.log (24 * sg) := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    apply Real.log_le_log (by positivity)
    have h2 : (2 : ℝ) ^ ((1 : ℝ) + (Nat.clog 2 (3 * sg + 1) : ℝ)) =
        2 * ((2 ^ (Nat.clog 2 (3 * sg + 1)) : ℕ) : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
      push_cast
      ring
    rw [h2]
    have : ((2 ^ (Nat.clog 2 (3 * sg + 1)) : ℕ) : ℝ) ≤ 2 * (3 * sg + 1) := by exact_mod_cast house_pow_le_pow_house
    have hs : (1 : ℝ) ≤ sg := by exact_mod_cast hsg
    nlinarith
  have h_r_le_r_pow4 : ((3 * sg + 1 : ℕ) : ℝ) ≤ 4 * sg := by
    have hs : (1 : ℝ) ≤ sg := by exact_mod_cast hsg
    push_cast
    linarith
  have h_last_bound_3 : 0 ≤ (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 := by positivity
  calc ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2
      = ((3 * sg + 1 : ℕ) : ℝ) * ((1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2) := by ring
    _ ≤ (4 * sg) * Real.log (24 * sg) := by
        apply mul_le_mul h_r_le_r_pow4 nonvanishing_log_representation h_last_bound_3 (by positivity)
    _ = 4 * sg * Real.log (24 * sg) := by ring

end additive_combinatorics_sieve
