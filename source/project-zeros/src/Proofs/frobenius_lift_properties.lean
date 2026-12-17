module
public import Proofs.frobenius_operator_estimate
public import Proofs.prime_field_specialization

@[expose] public section

noncomputable section

open scoped NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.main_existence_theorem

variable {P : Nat.Primes} {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)} (j : ℕ)

theorem property_2 {ξ : martingale_type_via_monotone_linear_growth (prime_field_construction P) M} (hξ : ξ.martingale_integrable) :
    ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction P) (M := M))^[j] ξ).martingale_integrable := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact iterate_preserves_property_frobenius_operator_energy_estimate (K := algebraic_closure_zmod P) (p := (P : ℕ)) j hξ

theorem support_pair (ξ : martingale_type_via_monotone_linear_growth (prime_field_construction P) M) (s : OnePoint (algebraic_closure_zmod P)) :
    ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction P) (M := M))^[j] ξ).support_pair s = ξ.support_pair ((prime_field_construction P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact pull_map_point (K := algebraic_closure_zmod P) (p := (P : ℕ)) j ξ s

theorem eq_norm_x (ξ : martingale_type_via_monotone_linear_growth (prime_field_construction P) M) : norm_from_origin ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction P) (M := M))^[j] ξ) = norm_from_origin ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact invariant_under_frobenius_iterate_frobenius_operator_energy_estimate_3 (K := algebraic_closure_zmod P) (p := (P : ℕ)) j ξ

theorem frobenius_preserves_pairing (ξ : martingale_type_via_monotone_linear_growth (prime_field_construction P) M) (y : M.F) :
    inner_product_form ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction P) (M := M))^[j] ξ) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction P) y) = inner_product_form ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact invariant_under_frobenius_iterate_frobenius_operator_energy_estimate_2 (K := algebraic_closure_zmod P) (p := (P : ℕ)) j ξ y

theorem frame_value_subtraction (ξ : martingale_type_via_monotone_linear_growth (prime_field_construction P) M) (s : OnePoint (algebraic_closure_zmod P)) (z : M.F) (r : ℝ≥0) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s (r • z) ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * martingale_type_via_monotone_linear_growth.lipschitz_extension ((prime_field_construction P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := iterate_frobenius_inner_product (K := algebraic_closure_zmod P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [q_of_constructed_operator] at h
  exact h

theorem scale_zero_id : (prime_field_construction P).up j ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := frobenius_up_frobenius_power (K := algebraic_closure_zmod P) (p := (P : ℕ)) j (0 : algebraic_closure_zmod P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem frobenius_lift_formula (a : algebraic_closure_zmod P) :
    (prime_field_construction P).up j (a : OnePoint (algebraic_closure_zmod P)) = ((a ^ ((P : ℕ) ^ j) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_up_frobenius_power (K := algebraic_closure_zmod P) (p := (P : ℕ)) j a

theorem up_map_fixes_infinity : (prime_field_construction P).up j (OnePoint.infty : OnePoint (algebraic_closure_zmod P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_up_fixes_infinity (K := algebraic_closure_zmod P) (p := (P : ℕ)) j

theorem as_sup {ξ : martingale_type_via_monotone_linear_growth (prime_field_construction P) M} (hξ : ξ.martingale_integrable) :
    ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction P) (M := M))^[j] ξ).sup_value = (P : ℝ) ^ j * ξ.sup_value := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := pull_scales_by_q (K := algebraic_closure_zmod P) (p := (P : ℕ)) j hξ
  rw [q_of_constructed_operator] at h
  exact h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties
