import Proofs.monic_splitting_finite_place
import Proofs.split_poly_discriminant

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

namespace mobius_lift_polynomial

def lift (n : ℕ) (t : ℂ) : ℂ[X] := X ^ n * (1 + X) - C t * (1 - X)

def mobius_transform_mobius_lift_polynomial (z : ℂ) : ℂ := (1 + z ^ 2) / (1 - z ^ 2)

theorem lift_splits {n : ℕ} (hn : 0 < n) (t : ℂ) :
    ∃ z : Fin (n + 1) → ℂ, lift n t = ∏ i, (X - C (z i)) := by
  have h : lift n t = X ^ (n + 1) + (X ^ n - C t * (1 - X)) := by unfold lift; ring
  have hlt : (X ^ n - C t * (1 - X) : ℂ[X]).degree < (n + 1 : ℕ) := by
    have : (X ^ n - C t * (1 - X) : ℂ[X]).natDegree ≤ n := by
      compute_degree
      omega
    exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  refine monic_splits_factors (h ▸ monic_X_pow_add hlt) (IsAlgClosed.splits _) ?_
  rw [h, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem lift_eval_as_product (hz : lift n t = ∏ i, (X - C (z i))) (x : ℂ) :
    ∏ i, (x - z i) = x ^ n * (1 + x) - t * (1 - x) := by
  simpa [lift, eval_prod] using (congrArg (eval x) hz).symm

theorem option_equiv_eval_vanishes (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    z i ^ n * (1 + z i) = t * (1 - z i) := by
  rw [← sub_eq_zero, ← lift_eval_as_product hz]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem product_of_root_norms_eq_t_norm (hn : 0 < n) (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖z i‖ = ‖t‖ := by
  simpa [hn.ne'] using congrArg norm (lift_eval_as_product hz 0)

theorem product_one_minus_roots_eq_two (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 - z i‖ = 2 := by
  have h := congrArg norm (lift_eval_as_product hz 1)
  rw [norm_prod] at h
  rw [h]
  norm_num

theorem product_one_plus_roots_eq_two_t_norm (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 + z i‖ = 2 * ‖t‖ := by
  have h := congrArg norm (lift_eval_as_product hz (-1))
  rw [norm_prod] at h
  rw [Finset.prod_congr rfl fun i _ => (norm_neg (1 + z i)).symm]
  simp only [neg_add', h]
  norm_num [mul_comm]

theorem product_one_minus_roots_squared_eq_four_t_norm (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 - z i ^ 2‖ = 4 * ‖t‖ := by
  rw [Finset.prod_congr rfl fun i _ => (show ‖1 - z i ^ 2‖ = ‖1 - z i‖ * ‖1 + z i‖ by
    rw [← norm_mul]; congr 1; ring), Finset.prod_mul_distrib, product_one_minus_roots_eq_two hz, product_one_plus_roots_eq_two_t_norm hz]
  ring

theorem one_minus_root_squared_nonzero (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    1 - z i ^ 2 ≠ 0 := by
  intro h
  have h0 := product_one_minus_roots_squared_eq_four_t_norm hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, norm_zero])] at h0
  exact ht (by simpa using h0.symm)

theorem nonzero_beta_nonzero_root (hn : 0 < n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    z i ≠ 0 := by
  intro h
  have h0 := option_equiv_eval_vanishes hz i
  rw [h, zero_pow hn.ne'] at h0
  exact ht (by simpa using h0.symm)

theorem derivative_at_root_even_degree (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i)))
    (i : Fin (n + 1)) : ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i + z j‖ = 2 * ‖t‖ := by
  have h := lift_eval_as_product hz (-z i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he.neg_pow] at h
  have h1 : (1 + z i) * ∏ j ∈ Finset.univ.erase i, (-z i - z j) = 2 * t := by
    apply mul_left_cancel₀ (nonzero_beta_nonzero_root hn ht hz i)
    linear_combination (-(1 + z i) / 2) * h - ((1 - z i) / 2) * option_equiv_eval_vanishes hz i
  have h2 := congrArg norm h1
  rw [norm_mul, norm_prod, norm_mul, Complex.norm_ofNat] at h2
  rw [← h2]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [← norm_neg, neg_add']

theorem derivative_at_root_general (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    ‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ = ‖t‖ * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := resultant_vandermonde_product.eval_derivative_of_split_polynomial z i
  rw [← hz] at h
  have hx : (X : ℂ[X]) * derivative (lift n t) = C (n : ℂ) * X ^ n * (1 + X) + X ^ n * X + C t * X := by
    rcases n with _ | n
    · simp [lift, mul_add]
    · simp only [lift, derivative_sub, derivative_mul, derivative_X_pow, derivative_add, derivative_one,
        derivative_X, derivative_C, Nat.add_sub_cancel]
      ring
  have h1 := congrArg (eval (z i)) hx
  simp only [eval_mul, eval_add, eval_X, eval_C, eval_pow, eval_one, h] at h1
  rw [← norm_prod, ← norm_mul, ← norm_mul, ← norm_mul]
  congr 1
  linear_combination (1 + z i) * h1 + (n * (1 + z i) + z i) * option_equiv_eval_vanishes hz i

end mobius_lift_polynomial

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
