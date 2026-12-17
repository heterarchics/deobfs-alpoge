import Proofs.monic_splitting_finite_place
import Proofs.split_poly_discriminant

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

namespace schwarz_lemma_polynomial

variable {K : Type} [Field K]

theorem polynomial_degree_bound_schwarz_lemma_polynomial (n : ℕ) (u : K) : ((C ((n : K) ^ n) + C u * X) ^ n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have h : ((C ((n : K) ^ n) + C u * X) ^ n).natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have : (C ((n : K) ^ n) + C u * X).natDegree ≤ 1 := by
      rw [add_comm]
      exact natDegree_linear_le
    simpa using Nat.mul_le_mul_left n this
  exact (degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast n.lt_succ_self)

theorem polynomial_eval_formula (n : ℕ) (u x : K) : (combined_field_map n u).eval x = x ^ (n + 1) + ((n : K) ^ n + u * x) ^ n := by
  simp [combined_field_map]

theorem derivative_eval_identity_schwarz_lemma_polynomial {n : ℕ} (hn : 0 < n) (u x : K) (hx : (combined_field_map n u).eval x = 0) :
    ((n : K) ^ n + u * x) * (derivative (combined_field_map n u)).eval x = x ^ n * ((n + 1) * (n : K) ^ n + u * x) := by
  rw [polynomial_eval_formula] at hx
  have hd : (derivative (combined_field_map n u)).eval x = (n + 1) * x ^ n + n * ((n : K) ^ n + u * x) ^ (n - 1) * u := by
    simp [combined_field_map, derivative_pow]
  have hp : ((n : K) ^ n + u * x) * ((n : K) ^ n + u * x) ^ (n - 1) = ((n : K) ^ n + u * x) ^ n :=
    mul_pow_sub_one hn.ne' _
  rw [hd]
  linear_combination (n : K) * u * hp + (n : K) * u * hx

variable {n : ℕ} {u : K} {α : Fin (n + 1) → K}

theorem product_over_roots_formula (h : combined_field_map n u = ∏ i, (X - C (α i))) (c : K) :
    ∏ i, (c + u * α i) = c ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - c) ^ n := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have he := polynomial_eval_formula n u (-c / u)
  have h₁ : u * (-c / u) = -c := by field_simp
  have h₂ : ∀ i, c + u * α i = -u * (-c / u - α i) := fun i => by linear_combination h₁
  have h₃ : c ^ (n + 1) = (-u) ^ (n + 1) * (-c / u) ^ (n + 1) := by rw [← mul_pow, neg_mul, h₁, neg_neg]
  rw [h, eval_prod, h₁, ← sub_eq_add_neg] at he
  simp only [eval_sub, eval_X, eval_C] at he
  simp only [h₂]
  rw [Finset.prod_mul_distrib, he, h₃]
  simp [mul_add]

theorem product_of_roots_squared (h : combined_field_map n u = ∏ i, (X - C (α i))) : (∏ i, α i) ^ 2 = (((n : K) ^ n) ^ n) ^ 2 := by
  have he := polynomial_eval_formula n u 0
  rw [h, eval_prod] at he
  simp only [eval_sub, eval_X, eval_C, zero_sub, mul_zero, add_zero, zero_pow n.succ_ne_zero, zero_add] at he
  rw [← he, ← Finset.prod_pow, ← Finset.prod_pow]
  simp

theorem prod_pairs_squared_equals_pow [CharZero K] (hn : 0 < n) (h : combined_field_map n u = ∏ i, (X - C (α i))) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
  have ha : ((n : K) ^ n) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne'))
  have bounded_integral_power_and_root : ∀ i, (combined_field_map n u).eval (α i) = 0 := fun i => by
    rw [h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have key : ∏ i, (((n : K) ^ n + u * α i) * ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ i, (α i ^ n * ((n + 1) * (n : K) ^ n + u * α i)) := Finset.prod_congr rfl fun i _ => by
    rw [← derivative_eval_identity_schwarz_lemma_polynomial hn u _ (bounded_integral_power_and_root i), h, resultant_vandermonde_product.eval_derivative_of_split_polynomial]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, product_over_roots_formula h, product_over_roots_formula h, Finset.prod_pow,
    resultant_vandermonde_product.vandermonde_product_simplification, sub_self, zero_pow hn.ne', mul_zero, add_zero] at key
  have hs : ((n + 1) * (n : K) ^ n) ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - (n + 1) * (n : K) ^ n) ^ n =
      ((n : K) ^ n) ^ (n + 1) * ((n + 1) ^ (n + 1) - u ^ (n + 1)) := by
    have h₁ : (n : K) ^ n - (n + 1) * (n : K) ^ n = -(n * (n : K) ^ n) := by ring
    rw [h₁, pow_succ (-u), mul_right_comm, ← mul_pow, neg_mul_neg, mul_pow, mul_pow, mul_pow]
    ring
  rw [hs, mul_left_comm ((∏ i, α i) ^ n)] at key
  have key₂ := congrArg (· ^ 2) (mul_left_cancel₀ ha key)
  simp only [mul_pow] at key₂
  rw [← pow_mul (-1 : K), mul_comm _ 2, pow_mul (-1 : K), neg_one_sq, one_pow, one_mul, ← pow_mul (∏ i, α i),
    mul_comm n 2, pow_mul (∏ i, α i), product_of_roots_squared h] at key₂
  rw [key₂]
  ring

end schwarz_lemma_polynomial

theorem main_result_instance_schannuel_implication_chain : implication_schanuel_to_trinomial_properties := by
  intro hD n F _ _ u hn
  have hm : (combined_field_map n u).Monic := monic_X_pow_add (schwarz_lemma_polynomial.polynomial_degree_bound_schwarz_lemma_polynomial n u)
  have hd : (combined_field_map n u).natDegree = n + 1 := by
    rw [combined_field_map, natDegree_add_eq_left_of_degree_lt (by simpa using schwarz_lemma_polynomial.polynomial_degree_bound_schwarz_lemma_polynomial n u), natDegree_X_pow]
  let E := (combined_field_map n u).SplittingField
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨α, hα⟩ := monic_splits_factors (hm.map (algebraMap F E)) (SplittingField.splits (combined_field_map n u))
    (by rw [hm.natDegree_map, hd])
  have hdisc := (hD F E (combined_field_map n u) (n + 1) α hm.ne_zero (monic_splits_over_extension_field hm hα)).2
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
  rw [valuation_map_compat] at hα
  have hsq : (combined_field_map n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
    apply (algebraMap F E).injective
    rw [map_pow, hdisc, schwarz_lemma_polynomial.prod_pairs_squared_equals_pow hn hα]
    simp
  refine ⟨hm, hd, hsq, fun hu => ⟨E, inferInstance, inferInstance, inferInstance, α, ?_, hα⟩⟩
  have kernel_nonzero : algebraMap F E (combined_field_map n u).discr ≠ 0 := by
    rw [_root_.map_ne_zero, ← sq_eq_zero_iff.ne, hsq]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')) (sub_ne_zero.2 hu))
  rw [hdisc] at kernel_nonzero
  refine Function.Injective.of_lt_imp_ne fun i j hij he => kernel_nonzero ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 hij) (by simp [he]))

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
