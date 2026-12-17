module
public import Proofs.valuation_module_bounded_set_eval
public import Proofs.valuation_shift_bounds
public import Proofs.inseparable_nonvanishing
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : dual_separation_condition k x) {n M : ℕ}
  (hM : M + p = p * n + 1) {α β : place_type_measure_minkowski_constructions k F → F}
include hx hM

theorem equal_coefficients_implies_power_equal (hα : α ∈ valuation_module k F) (hβ : β ∈ valuation_module k F)
    (h : ∀ f ∈ def_zsmul_submodule k x n, eval_finite_support_sum k x (f • α) = eval_finite_support_sum k x (f • β)) :
    ∀ f ∈ def_zsmul_submodule k x M, eval_finite_support_sum k x (f • α ^ p) = eval_finite_support_sum k x (f • β ^ p) := by
  intro f hf
  have hW : finsupp_valuation k x - (1 - (n : ℤ)) • finsupp_valuation k x = (n : ℤ) • finsupp_valuation k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨pair_zero_eq_encode_decode_state, hb⟩ := derivation_approximation_mod_basis hx ((1 - (n : ℤ)) • finsupp_valuation k x)
    (sub_mem hα hβ) (fun g hg => by
      have hg' : g ∈ def_zsmul_submodule k x n := by
        show g ∈ bounded_element_submodule _
        rw [← hW]
        exact hg
      rw [smul_sub, derivation_sub_linear_recurrence_and_polynomial_bounds hx ((valuation_module k F).smul_mem g hα) ((valuation_module k F).smul_mem g hβ), h g hg',
        sub_self])
  set b := α - β - fun _ => pair_zero_eq_encode_decode_state with b_def_3
  have house_pow_le_pow_house : α ^ p = β ^ p + (fun _ => pair_zero_eq_encode_decode_state ^ p) + b ^ p := by
    funext P
    simp only [Pi.pow_apply, Pi.add_apply, b_def_3, Pi.sub_apply]
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    ring
  have hM' : (M : ℤ) + (p : ℤ) * (1 - n) = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at this
    linarith
  have uniform_height_bound_for_large_k : f • b ^ p ∈ bounded_functional_submodule (finsupp_valuation k x) := by
    have hb' : b ^ p ∈ bounded_functional_submodule (((p : ℤ) * (1 - n)) • finsupp_valuation k x) := by
      intro P
      have h1 := hb P
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [Pi.pow_apply, map_pow]
      calc P.1 (b P) ^ p ≤ (WithZero.exp ((1 - (n : ℤ)) * finsupp_valuation k x P)) ^ p := by gcongr
        _ = WithZero.exp ((p : ℤ) * (1 - n) * finsupp_valuation k x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_assoc]
    have := smul_bounded_by_sum_divisor hf hb'
    rwa [← add_smul, hM', one_smul] at this
  have e1 : f • α ^ p = f • β ^ p + ((fun _ => f * pair_zero_eq_encode_decode_state ^ p) + f • b ^ p) := by
    rw [house_pow_le_pow_house]
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, eval_additive_on_bounded hx ((valuation_module k F).smul_mem f (bounded_set_closed_pow hβ p))
      (add_mem (constant_function_bounded _) ⟨_, uniform_height_bound_for_large_k⟩), eval_additive_on_bounded hx (constant_function_bounded _) ⟨_, uniform_height_bound_for_large_k⟩, derivation_const_zero_linear_recurrence_and_polynomial_bounds hx,
    derivation_vanishes_on_kernel_linear_recurrence_and_polynomial_bounds hx uniform_height_bound_for_large_k, add_zero, add_zero]

theorem vanishing_power_implies_vanishing (hg : 2 ≤ genus_2 k F) (hn : 2 ≤ n) (hα : α ∈ valuation_module k F)
    (h : ∀ f ∈ def_zsmul_submodule k x M, eval_finite_support_sum k x (f • α ^ p) = 0) :
    ∀ f ∈ def_zsmul_submodule k x n, eval_finite_support_sum k x (f • α) = 0 := by
  intro f hf
  obtain ⟨total_coeff_degree, -⟩ := minimal_polynomial_degree_and_separability hx
  have hM' : (M : ℤ) + p = p * n + 1 := by exact_mod_cast hM
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hW : finsupp_valuation k x - (1 - (M : ℤ)) • finsupp_valuation k x = (M : ℤ) • finsupp_valuation k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hh, h_shifted_eval⟩ := derivation_approximation_mod_basis hx ((1 - (M : ℤ)) • finsupp_valuation k x)
    (bounded_set_closed_pow hα p) (fun g hg => h g (by
      show g ∈ bounded_element_submodule _
      rw [← hW]
      exact hg))
  have complex_sign_to_zmod2 : ∀ P : place_type_measure_minkowski_constructions k F, P.1 (α P ^ p - hh) ≤
      WithZero.exp ((p : ℤ) * ((1 - n) * finsupp_valuation k x P)) := by
    intro P
    have h1 := h_shifted_eval P
    simp only [Pi.sub_apply, Pi.pow_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    linear_combination (finsupp_valuation k x P) * hM'
  have hD : dual_derivation k x hh ∈ bounded_element_submodule (((p : ℤ) * (1 - n) + 1) • finsupp_valuation k x) := by
    refine Submodule.mem_comap.2 fun P => ?_
    have h3 := valuation_shift_prime_bound hx P p (complex_sign_to_zmod2 P)
    rw [map_sub, derivation_pth_power_zero p, zero_sub, Valuation.map_neg] at h3
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    convert h3 using 2
    ring
  have hneg : (((p : ℤ) * (1 - n) + 1) • finsupp_valuation k x).degree < 0 := by
    rw [map_zsmul, total_coeff_degree, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hA : (p : ℤ) * (1 - n) + 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hA (by omega)
  have hD0 : dual_derivation k x hh = 0 := by
    rw [negative_degree_divisor_is_bot hneg] at hD
    exact (Submodule.mem_bot k).1 hD
  obtain ⟨c, hc⟩ := purely_inseparable_is_pth_power p hx hD0
  have normalized_cross_term : (α - fun _ => c) ∈ bounded_functional_submodule ((1 - (n : ℤ)) • finsupp_valuation k x) := by
    intro P
    have h1 := complex_sign_to_zmod2 P
    rw [hc, ← sub_pow_char, map_pow] at h1
    simp only [Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (α P - c) 0 with h0 | h0
    · simp [h0]
    rw [place_type_measure_minkowski_constructions.v_as_polynomial_in_V P h0] at h1 ⊢
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at h1
    rw [WithZero.exp_le_exp]
    have hp : (0 : ℤ) < p := by omega
    nlinarith
  have bilinear_form_add_left_pointwise_product_bilinear_shift : f • (α - fun _ => c) ∈ bounded_functional_submodule (finsupp_valuation k x) := by
    have := smul_bounded_by_sum_divisor hf normalized_cross_term
    rwa [← add_smul, add_sub_cancel, one_smul] at this
  have e : f • α = f • (α - fun _ => c) + fun _ => f * c := by
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, eval_additive_on_bounded hx ⟨_, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ (constant_function_bounded _), derivation_vanishes_on_kernel_linear_recurrence_and_polynomial_bounds hx bilinear_form_add_left_pointwise_product_bilinear_shift,
    derivation_const_zero_linear_recurrence_and_polynomial_bounds hx, add_zero]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
