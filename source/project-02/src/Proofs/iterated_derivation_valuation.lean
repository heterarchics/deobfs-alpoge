module
public import Proofs.dual_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness

namespace discriminant_prime_bound

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}

private theorem iterated_derivation_additive_iterated_derivation_valuation (d : Derivation ℚ K K) (M : ℕ) (a b : K) :
    (⇑d)^[M] (a + b) = (⇑d)^[M] a + (⇑d)^[M] b := by
  induction M generalizing a b with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_add, ih]

private theorem iterated_derivation_rational_vanishes (d : Derivation ℚ K K) (q : ℚ) (k : ℕ) : (⇑d)^[k + 1] (q : K) = 0 := by
  rw [Function.iterate_succ_apply, ← eq_ratCast (algebraMap ℚ K) q, d.map_algebraMap]
  exact Function.iterate_fixed (map_zero d) k

private theorem nonzero_rational_valuation_one (hq : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (h : q ≠ 0) : O.valuation (q : K) = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff _).2 (hq q))
  have := (O.valuation_le_one_iff _).2 (hq q⁻¹)
  rwa [Rat.cast_inv, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Rat.cast_ne_zero.2 h))] at this

private theorem iterated_derivation_sum_in_subring {d : Derivation ℚ K K} {M : ℕ} {a b : K} (ha : ∀ k ≤ M, (⇑d)^[k] a ∈ O)
    (hb : ∀ k ≤ M, (⇑d)^[k] b ∈ O) : ∀ k ≤ M, (⇑d)^[k] (a + b) ∈ O := fun k hk => by
  rw [iterated_derivation_additive_iterated_derivation_valuation]; exact add_mem (ha k hk) (hb k hk)

private theorem iterated_derivation_product_in_subring {d : Derivation ℚ K K} : ∀ (M : ℕ) {a b : K}, (∀ k ≤ M, (⇑d)^[k] a ∈ O) →
    (∀ k ≤ M, (⇑d)^[k] b ∈ O) → ∀ k ≤ M, (⇑d)^[k] (a * b) ∈ O
  | 0, a, b, ha, hb, k, hk => by
    obtain rfl : k = 0 := by omega
    exact mul_mem (ha 0 le_rfl) (hb 0 le_rfl)
  | M + 1, a, b, ha, hb, k, hk => by
    cases k with
    | zero => exact mul_mem (ha 0 (Nat.zero_le _)) (hb 0 (Nat.zero_le _))
    | succ k =>
      have ha' : ∀ k ≤ M, (⇑d)^[k] a ∈ O := fun k hk => ha k (by omega)
      have hb' : ∀ k ≤ M, (⇑d)^[k] b ∈ O := fun k hk => hb k (by omega)
      have hda : ∀ k ≤ M, (⇑d)^[k] (d a) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact ha (k + 1) (by omega)
      have hdb : ∀ k ≤ M, (⇑d)^[k] (d b) ∈ O := fun k hk => by
        rw [← Function.iterate_succ_apply]; exact hb (k + 1) (by omega)
      rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact iterated_derivation_sum_in_subring (iterated_derivation_product_in_subring M ha' hdb) (iterated_derivation_product_in_subring M hb' hda) k (by omega)

private theorem adjoin_element_iterated_derivation_in_subring {n M : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n} {y : K}
    (hq : ∀ q : ℚ, (q : K) ∈ O) (hz : ∀ l, z l ∈ O) (hD : dual_derivations_lift_preservation_main_theorems D z) (hy : ∀ k ≤ M, (⇑(D i))^[k] y ∈ O)
    {c : K} (hc : c ∈ Algebra.adjoin ℚ (insert y (Set.range z))) : ∀ k ≤ M, (⇑(D i))^[k] c ∈ O := by
  have log_height_rational_bound : ∀ (q : ℚ) (k : ℕ), (⇑(D i))^[k] (q : K) ∈ O := fun q k => by
    cases k with
    | zero => exact hq q
    | succ k => rw [iterated_derivation_rational_vanishes]; exact zero_mem O
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨l, rfl⟩
    · exact hy
    · intro k _
      cases k with
      | zero => exact hz l
      | succ k =>
        rw [Function.iterate_succ_apply, hD i l]
        split_ifs
        · simpa using log_height_rational_bound 1 k
        · simpa using log_height_rational_bound 0 k
  | algebraMap q => intro k _; rw [eq_ratCast]; exact log_height_rational_bound q k
  | add x x' _ _ hx hx' => exact iterated_derivation_sum_in_subring hx hx'
  | mul x x' _ _ hx hx' => exact iterated_derivation_product_in_subring M hx hx'

variable {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

private theorem valuation_multiplicative_formula (hS : approximation_condition_weighted_triple_approximation) (hO : l_function_analytic) (hL : derivation_valuation_transfer_lift_preservation_main_theorems) (ht : IsTranscendenceBasis ℚ z)
    (hD : dual_derivations_lift_preservation_main_theorems D z) (hA : uniformly_small_element_all O z i) {a : K} (ha : a ≠ 0) (hlt : O.valuation a < 1) :
    O.valuation a = O.valuation (z i) * O.valuation (D i a) := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  obtain ⟨e, c, he, hc, valued_unique_under_divisibility⟩ := (hO K O n h z i a ht.1 (hA h) hh ha).2 hlt
  obtain ⟨⟨hq, -⟩, -, -⟩ := hA 0
  have norm_nonneg_z : z i ≠ 0 := ht.1.ne_zero i
  have h_valuation_ne_zero : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 norm_nonneg_z
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  set η := a ^ (e + 1) / z i ^ (c + 1) with hη
  have h_cc_nonzero : η ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ norm_nonneg_z)
  have valuation_eq_one_2 : O.valuation η = 1 := by
    rw [hη, map_div₀, map_pow, map_pow, valued_unique_under_divisibility, div_self (pow_ne_zero _ h_valuation_ne_zero)]
  have nonvanishing_log_representation := hL K O n z D i ht hD hA
  obtain ⟨zero_lin_term_eq_one, -⟩ := nonvanishing_log_representation a |>.1
  obtain ⟨-, card_sum_bound⟩ := nonvanishing_log_representation η |>.1
  replace card_sum_bound := card_sum_bound trivial valuation_eq_one_2
  simp only [Derivation.smul_apply, smul_eq_mul] at zero_lin_term_eq_one card_sum_bound
  have h_eta_minus_inv_ne_zero : η * z i ^ (c + 1) = a ^ (e + 1) := div_mul_cancel₀ _ (pow_ne_zero _ norm_nonneg_z)
  have det_nonzero_2 : D i (z i) = 1 := by simpa using hD i i
  have h1 : D i (a ^ (e + 1)) = D i (η * z i ^ (c + 1)) := by rw [h_eta_minus_inv_ne_zero]
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, det_nonzero_2] at h1
  simp only [nsmul_eq_mul, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h1
  push_cast at h1
  set w := z i * D i η / η
  set u := z i * D i a / a with hu'
  have hw : w * η = z i * D i η := div_mul_cancel₀ _ h_cc_nonzero
  have hu : u * a = z i * D i a := div_mul_cancel₀ _ ha
  have fiber_product_construction : (((c + 1 : ℕ) : ℚ) : K) = ((e : K) + 1) * u - w := by
    have kernel_nonzero : η * a * z i ^ (c + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h_cc_nonzero ha) (pow_ne_zero _ norm_nonneg_z)
    apply mul_right_cancel₀ kernel_nonzero
    push_cast
    linear_combination (a * z i ^ (c + 1)) * hw - ((e + 1) * η * z i ^ (c + 1)) * hu - (z i * a) * h1 -
      ((e + 1) * z i * D i a) * h_eta_minus_inv_ne_zero
  have hu1 : O.valuation u = 1 := by
    by_contra kernel_nonzero
    have hlt' : O.valuation u < 1 := lt_of_le_of_ne zero_lin_term_eq_one kernel_nonzero
    have he1 : O.valuation ((e : K) + 1) = 1 := by
      have := nonzero_rational_valuation_one hq (q := ((e + 1 : ℕ) : ℚ)) (by positivity)
      simpa using this
    have hsum : O.valuation (((e : K) + 1) * u - w) < 1 :=
      Valuation.map_sub_lt _ (by rw [map_mul, he1, one_mul]; exact hlt') card_sum_bound
    rw [← fiber_product_construction, nonzero_rational_valuation_one hq (by positivity)] at hsum
    exact lt_irrefl _ hsum
  rw [hu', map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 ha), map_mul] at hu1
  exact hu1.symm

private theorem valuation_power_from_iterated_derivatives (hS : approximation_condition_weighted_triple_approximation) (hO : l_function_analytic) (hL : derivation_valuation_transfer_lift_preservation_main_theorems) (ht : IsTranscendenceBasis ℚ z)
    (hD : dual_derivations_lift_preservation_main_theorems D z) (hA : uniformly_small_element_all O z i) (k : ℕ) : ∀ a : K, (∀ j ≤ k, (⇑(D i))^[j] a ∈ O) →
    a / z i ^ k ∉ O → ∃ j : ℕ, O.valuation a = O.valuation (z i) ^ j := by
  have h_valuation_ne_zero : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ht.1.ne_zero i)
  induction k with
  | zero => intro a ha hn; exact absurd (by simpa using ha 0 le_rfl) hn
  | succ k ih =>
    intro a ha hn
    have ha0 : a ∈ O := ha 0 (Nat.zero_le _)
    have kernel_nonzero : a ≠ 0 := by rintro rfl; exact hn (by simpa using zero_mem O)
    rcases lt_or_eq_of_le ((O.valuation_le_one_iff a).2 ha0) with hlt | heq
    · have hva := valuation_multiplicative_formula hS hO hL ht hD hA kernel_nonzero hlt
      have gauss_valuation_on_polynomials : O.valuation (a / z i ^ (k + 1)) = O.valuation (D i a / z i ^ k) := by
        rw [map_div₀, map_div₀, map_pow, map_pow, hva, pow_succ, mul_comm (O.valuation (z i) ^ k),
          mul_div_mul_left _ _ h_valuation_ne_zero]
      obtain ⟨j, hj⟩ := ih (D i a)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact ha (j + 1) (by omega))
        (fun hm => hn ((O.valuation_le_one_iff _).1 (gauss_valuation_on_polynomials ▸ (O.valuation_le_one_iff _).2 hm)))
      exact ⟨j + 1, by rw [hva, hj, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [heq, pow_zero]⟩

private theorem valuation_division_by_basis_element {N : ℕ} {y : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)} (hS : approximation_condition_weighted_triple_approximation)
    (hF : integral_criterion_valuation) (hO : l_function_analytic) (hL : derivation_valuation_transfer_lift_preservation_main_theorems) (hC : integral_closure_via_monic_poly) (ht : IsTranscendenceBasis ℚ z)
    (hD : dual_derivations_lift_preservation_main_theorems D z) (hA : uniformly_small_element_all O z i) (hW : monic_root_nondeg_deriv z y W)
    (hN : z i ^ N / eval_poly_at_point_lift_preservation_main_theorems z y W.derivative ∈ O) (hy : ∀ k ≤ N + 1, (⇑(D i))^[k] y ∈ O) {a : K}
    (hlt : O.valuation a < 1) : a / z i ∈ O := by
  obtain ⟨h, hh⟩ := (hS K n z).2 ht a
  have h_aeval_integral : a ∈ O := (O.valuation_le_one_iff a).1 hlt.le
  obtain ⟨b, -, h_wronskian, hb1⟩ := hF K O n h z i a ht.1 (hA h) hh h_aeval_integral
  obtain ⟨⟨hq, h_xj_in_o⟩, h_val_bound_6, -⟩ := hA 0
  have norm_nonneg_z : z i ≠ 0 := ht.1.ne_zero i
  have h_valuation_ne_zero : O.valuation (z i) ≠ 0 := (Valuation.ne_zero_iff _).2 norm_nonneg_z
  have h_rat_between_2 : eval_poly_at_point_lift_preservation_main_theorems z y W.derivative ≠ 0 := by obtain ⟨-, -, hd, -⟩ := hW; exact hd
  have corollary_Q : b ≠ 0 := by rintro rfl; simp at hb1
  have hβ := adjoin_element_iterated_derivation_in_subring hq h_xj_in_o hD hy (hC K n z y W ht.1 hW (b * a) h_wronskian)
  have hd := adjoin_element_iterated_derivation_in_subring hq h_xj_in_o hD hy (hC K n z y W ht.1 hW 1 isIntegral_one)
  rw [mul_one] at hd
  suffices hm : b * a / z i ∈ O by
    have h_valuation_subring_6 : b⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hb1, inv_one])
    have he : a / z i = b⁻¹ * (b * a / z i) := by field_simp
    rw [he]; exact mul_mem h_valuation_subring_6 hm
  by_contra hm
  have h1 : eval_poly_at_point_lift_preservation_main_theorems z y W.derivative * (b * a) / z i ^ (N + 1) ∉ O := fun h' => hm (by
    have he : b * a / z i = (z i ^ N / eval_poly_at_point_lift_preservation_main_theorems z y W.derivative) *
        (eval_poly_at_point_lift_preservation_main_theorems z y W.derivative * (b * a) / z i ^ (N + 1)) := by field_simp; ring
    rw [he]; exact mul_mem hN h')
  have h2 : eval_poly_at_point_lift_preservation_main_theorems z y W.derivative / z i ^ (N + 1) ∉ O := fun h' => by
    have he : (z i)⁻¹ = (z i ^ N / eval_poly_at_point_lift_preservation_main_theorems z y W.derivative) * (eval_poly_at_point_lift_preservation_main_theorems z y W.derivative / z i ^ (N + 1)) := by
      field_simp; ring
    have frame_derivative_formula := (O.valuation_le_one_iff _).2 (he ▸ mul_mem hN h')
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 norm_nonneg_z)] at frame_derivative_formula
    exact absurd h_val_bound_6 (not_lt.2 frame_derivative_formula)
  obtain ⟨j, hj⟩ := valuation_power_from_iterated_derivatives hS hO hL ht hD hA (N + 1) _ hβ h1
  obtain ⟨j', hj'⟩ := valuation_power_from_iterated_derivatives hS hO hL ht hD hA (N + 1) _ hd h2
  rw [map_mul, hj', map_mul, hb1, one_mul] at hj
  apply hm
  rw [← O.valuation_le_one_iff, map_div₀, map_mul, hb1, one_mul, div_le_one₀ ((Valuation.pos_iff _).2 norm_nonneg_z)]
  rcases le_or_gt j j' with j_eq_j_prime | j_eq_j_prime
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le j_eq_j_prime
    rw [pow_add, mul_assoc] at hj
    have he : O.valuation (z i) ^ m * O.valuation a = 1 :=
      mul_left_cancel₀ (pow_ne_zero j h_valuation_ne_zero) (hj.trans (mul_one _).symm)
    have hl : O.valuation (z i) ^ m * O.valuation a < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le' h_val_bound_6.le)) hlt
    exact hl.ne he
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt j_eq_j_prime
    rw [pow_add, pow_add, mul_assoc] at hj
    rw [mul_left_cancel₀ (pow_ne_zero j' h_valuation_ne_zero) hj, pow_one]
    exact mul_le_of_le_one_left' (pow_le_one₀ zero_le' h_val_bound_6.le)

end discriminant_prime_bound

open discriminant_prime_bound in
public theorem main_result_115 : discriminant_prime_bound := by
  intro hS hF hO hL hC K _ _ O n N z D i y W ht hD hA hW hN hy j x hx
  have nonvanishing_log_representation := hL K O n z D i ht hD hA x
  have norm_nonneg_z : z i ≠ 0 := ht.1.ne_zero i
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  by_cases hji : j = i
  · rw [hji]
    obtain ⟨h1, h2⟩ := nonvanishing_log_representation.1
    replace h2 := h2 trivial
    simp only [Derivation.smul_apply, smul_eq_mul] at h1 h2
    have main_result_with_hypotheses_padic_matrix_lie_algebra : O.valuation (z i * D i x) < 1 := by
      rcases lt_or_eq_of_le ((O.valuation_le_one_iff x).2 hx) with hlt | heq
      · rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hx0)] at h1
        exact lt_of_le_of_lt h1 hlt
      · have := h2 heq
        rwa [map_div₀, heq, div_one] at this
    have he : D i x = z i * D i x / z i := by field_simp
    rw [he]
    exact valuation_division_by_basis_element hS hF hO hL hC ht hD hA hW hN hy main_result_with_hypotheses_padic_matrix_lie_algebra
  · obtain ⟨h1, -⟩ := nonvanishing_log_representation.2 j hji
    have he : D j x = x * (D j x / x) := by field_simp
    rw [he]
    exact mul_mem hx ((O.valuation_le_one_iff _).1 h1)

end bounded_height_framework.height_bound_valuation_framework
