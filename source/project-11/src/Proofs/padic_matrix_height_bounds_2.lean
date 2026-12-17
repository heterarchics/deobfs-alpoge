module

public import Proofs.elliptic_mass_height
public import Proofs.padic_matrix_height_bounds
import Proofs.matrix_det_submodule_weight

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub matrix_step_filtration_foundations adelic_structure
variable {A : adelic_structure} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k)

abbrev matrix_succ_pred_embedding (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := bidiagonal_matrix 1 0 e

theorem matrix_succ_pred_rational_cast (e : ℕ) : matrix_map_int_to_ring ℚ (matrix_succ_pred_embedding e) = bidiagonal_matrix 1 0 e := by
  ext i j
  simp [bidiagonal_matrix]

theorem matrix_succ_pred_left_inverse (e : ℕ) : indicator_matrix_entropy_decomposition_determinant_2 ℤ (Fin.succ : Fin e → Fin (e + 1)) * matrix_succ_pred_embedding e = 1 := by
  rw [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2]
  ext i j
  simp [bidiagonal_matrix, Matrix.one_apply, Fin.ext_iff]

theorem eval_degree_shift (h₀ : E.twisted_all_steps_in_complement (0, 1)) (e : ℕ) :
    psi_bot_comap (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1)) = mapped_sub (matrix_succ_pred_embedding e) (E.step_infimum_submodule e) := by
  have off : E.twisted_all_steps_in_complement (0, -1) := ⟨by simp, fun v => by simpa [matrix_step_function_data_structure.linear_2] using h₀.2 v⟩
  rw [psi_bot_comap, mapped_sub, ev_map_to_rat, matrix_succ_pred_rational_cast, pair_kernel_is_line (by simp), ← E.succ_valuation_identity off e, sub_map_comap, inf_comm]
  simp

theorem degree_bound_after_transformation {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) :
    d.deg (mapped_sub (matrix_succ_pred_embedding e) S) ≤ d.deg S + 2 * entropy_bound_m (2 * e + 1) := by
  have div := d.almost_leq_div hS (p := (0, 1)) isCoprime_one_right
  have split := d.degree_of_right_inverse (geometric_data.triv A) (matrix_succ_pred_left_inverse e) hS
  rw [d.trivial_degree_eq_deg, d.trivial_degree_eq_deg, ← d.degree_coe_int_eq hS, matrix_succ_pred_rational_cast] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem valuation_bound_at_ev_zero {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.sub_module_closure_inductive S) : d.atom_2 S (ev 0 e) ≤ 2 * entropy_bound_m (e + 1) := by
  have norm : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [ev_entry_is_power, h]
    · simp [ev_entry_is_power, h.ne']
  simpa [d.degree_coe_int_eq hS] using d.d_upper_bound hS one_pos norm

theorem valuation_degree_difference_bound (h₀ : E.twisted_all_steps_in_complement (0, 1)) (e : ℕ) : A.galois_action_hom (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1)) ≤
    d.deg (E.step_infimum_submodule e) - d.deg (E.step_infimum_submodule (e + 1)) + 4 * entropy_bound_m (2 * e + 2) := by
  have word := mass_le_height_of_z_bound E.tomatrix_step_function_data_structure E.fin
  have h₁ := valuation_bound_at_ev_zero d (word (e + 1))
  have h₂ := degree_bound_after_transformation d (word e)
  have h₃ := d.nonpos _ (vanishing_map_forward (matrix_map_int_to_ring ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : entropy_bound_m (e + 1 + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  have h₅ : entropy_bound_m (2 * e + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  rw [entropy_structure.atom_2, eval_degree_shift E h₀] at h₁
  linarith

theorem height_at_least_one_height_and_prime_bounds (hR : 1 ≤ E.total_rank_sum) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.degree_shifted_map v = 0 := by
    ext i j
    have : (E.degree_shifted_map v i j).natAbs ≤ matrix_max_abs_entry (E.degree_shifted_map v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.degree_shifted_map v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem two_r_times_five_phi_bound {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * entropy_bound_m (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_apply_2 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_apply_2
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [entropy_bound_m]
  push_cast at this ⊢
  linarith

def prime_sum_coefficient (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.total_rank_sum), A.local_relative_measure ℓ (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1))

theorem prime_sum_coefficient_nonneg (ℓ : Nat.Primes) : 0 ≤ prime_sum_coefficient E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem prime_log_sum_upper_bound (h₀ : E.twisted_all_steps_in_complement (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, prime_sum_coefficient E ℓ * Real.log ℓ ≤ -d.deg (E.step_infimum_submodule (2 * E.total_rank_sum)) + 2 * E.total_rank_sum * (4 * entropy_bound_m (4 * E.total_rank_sum)) := by
  have word := mass_le_height_of_z_bound E.tomatrix_step_function_data_structure E.fin
  have one : ∀ e ∈ Finset.range (2 * E.total_rank_sum), ∑ ℓ ∈ s, A.local_relative_measure ℓ (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1)) * Real.log ℓ ≤
      d.deg (E.step_infimum_submodule e) - d.deg (E.step_infimum_submodule (e + 1)) + 4 * entropy_bound_m (4 * E.total_rank_sum) := fun e he => by
    have part := (summable_log_adic_invariant (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have error_term_def : entropy_bound_m (2 * e + 2) ≤ entropy_bound_m (4 * E.total_rank_sum) := scaled_c0_times_lambda_sq_is_monotone (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((valuation_degree_difference_bound d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.step_infimum_submodule e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [prime_sum_coefficient, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem prime_log_sum_refined_bound {C₀ C : ℝ} (hC₀ : d.sieve_decomposition_property C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.twisted_all_steps_in_complement (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, prime_sum_coefficient E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by
  rcases Nat.eq_zero_or_pos E.total_rank_sum with hR | hR
  · simpa [prime_sum_coefficient, hR] using Finset.sum_nonneg fun v _ => d.depth_nonnegative (E.fin v)
  have indicator_nnreal_module_map_teichmuller := (hC₀ E (2 * E.total_rank_sum) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.total_rank_sum) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.total_rank_sum)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.total_rank_sum : ℝ)) log)
  rw [Finset.sum_neg_distrib] at indicator_nnreal_module_map_teichmuller
  linarith [prime_log_sum_upper_bound d E h₀ s, two_r_times_five_phi_bound hR (height_at_least_one_height_and_prime_bounds E hR)]

end entropy_decomposition_determinant.padic_matrix_height_bounds
