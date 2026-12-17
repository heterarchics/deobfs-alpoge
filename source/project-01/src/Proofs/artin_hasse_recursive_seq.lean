module
public import Proofs.trunc_witt_polys_divisibility

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def cross_rel (m : ℕ) : ℚ_[p] := (artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def recursive_sequence_def : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), recursive_sequence_def i * cross_rel p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem recursive_seq_zero_eq_one : recursive_sequence_def p 0 = 1 := by rw [recursive_sequence_def]

theorem artin_hasse_coeff_zero_eq_zero : cross_rel p 0 = 0 := trunc_coeff_zero_eq_zero hp.out.ne_zero _ _

theorem artin_hasse_coeff_one_eq_one : cross_rel p 1 = 1 := by simp [cross_rel, artin_hasse_polynomial]

theorem recursive_seq_one_eq_one : recursive_sequence_def p 1 = 1 := by
  rw [recursive_sequence_def]
  simp [recursive_seq_zero_eq_one, artin_hasse_coeff_one_eq_one]

theorem coeff_below_p_pow_J_equals_artin_hasse {m J : ℕ} (h : m < p ^ J) : (artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) J).coeff m = cross_rel p m := by
  have := X_pow_dvd_iff.1 (trunc_diff_divisible_by_X_pow_N (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)) m (Nat.lt_succ_self m)
  rwa [coeff_sub, sub_eq_zero] at this

theorem convolution_identity_artin_hasse_witt_product_2 (m : ℕ) : m * recursive_sequence_def p m = ∑ i ∈ Finset.range (m + 1), recursive_sequence_def p i * cross_rel p (m - i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, artin_hasse_coeff_zero_eq_zero, mul_zero, add_zero]
  cases m with
  | zero => simp
  | succ n =>
    rw [recursive_sequence_def, Finset.sum_range (fun i => recursive_sequence_def p i * cross_rel p (n + 1 - i))]
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

theorem truncated_series_approximation {N J : ℕ} (h : N ≤ p ^ J) : divisibility_condition_artin_hasse_witt_product N (step_indicator_diff_orthogonal_pair_lattice_steps (recursive_sequence_def p) N) (artin_hasse_polynomial p (fun _ => 1) J) := by
  refine trunc_poly_has_trunc_witt_polys fun m hm => ?_
  rw [convolution_identity_artin_hasse_witt_product_2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => recursive_sequence_def p i * (artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) J).coeff j)]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_below_p_pow_J_equals_artin_hasse (by omega)]

theorem exp_series_valuation_bound (N : ℕ) :
    divisibility_condition_artin_hasse_witt_product N (step_indicator_diff_orthogonal_pair_lattice_steps (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine trunc_poly_has_trunc_witt_polys fun m _ => ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single (m, 1)]
    · have h1 : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2 : (m : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Nat.factorial_succ, coeff_natCast_mul, coeff_X_one]
      push_cast
      field_simp
      ring
    · rintro ⟨i, j⟩ hij kernel_nonzero
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      have h2 : 1 ≠ j := by
        rintro rfl
        exact kernel_nonzero (by simp at h1 ⊢; omega)
      simp [coeff_natCast_mul, coeff_X, h2]
    · simp

theorem exp_term_in_integers (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h1 : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have h2 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3 := padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero n h2) (inv_ne_zero h1),
    Padic.valuation_pow, Padic.valuation_inv, Padic.valuation_p, Padic.valuation_natCast]
  simp only [Nat.succ_eq_add_one] at h3
  omega

theorem exp_partial_sum_congruent_one (N : ℕ) : ∃ E : ℤ_[p][X],
    step_indicator_diff_orthogonal_pair_lattice_steps (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) = 1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction N with
  | zero => exact ⟨0, by simp [step_indicator_diff_orthogonal_pair_lattice_steps]⟩
  | succ N ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨e, he⟩ := exp_term_in_integers (p := p) N
    refine ⟨E + C e * X ^ (N + 1), ?_⟩
    have h1 : (p : ℚ_[p]) ^ (N + 1) / (N + 1).factorial = p * e := by rw [he]; ring
    rw [trunc_poly_succ, hE, h1]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, map_natCast,
      PadicInt.algebraMap_apply]
    ring

theorem frobenius_expansion_divisibility_artin_hasse_witt_product_2 (N : ℕ) : X ^ (N + 1) ∣ step_indicator_diff_orthogonal_pair_lattice_steps (recursive_sequence_def p) (N + 1) ^ p -
    expand ℚ_[p] p (step_indicator_diff_orthogonal_pair_lattice_steps (recursive_sequence_def p) (N + 1)) * step_indicator_diff_orthogonal_pair_lattice_steps (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have hN : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have hN' : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have h1 := (truncated_series_approximation hN').pow p
  have h2 := ((truncated_series_approximation hN).comp 1 hp.out.ne_zero).mul (exp_series_valuation_bound (p := p) (N + 1))
  have e : (p : ℚ_[p][X]) * (artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) + (p : ℚ_[p][X]) * X =
      (p : ℚ_[p][X]) * artin_hasse_polynomial p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [artin_hasse_polynomial, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp, ← pow_mul, ← pow_succ',
      pow_zero, pow_one, mul_add]
  rw [e, map_one, one_mul, ← expand_eq_comp_X_pow] at h2
  refine h1.unique_2 h2 ?_ ?_
  · rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    simp [coeff_expand hp.out.pos, trunc_poly_coeff, recursive_seq_zero_eq_one]
  · rw [coeff_natCast_mul, trunc_coeff_zero_eq_zero hp.out.ne_zero, mul_zero]

theorem frobenius_expansion_mod_p_artin_hasse_witt_product (B : ℤ_[p][X]) : ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  have h : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]
  obtain ⟨D, hD⟩ := h
  exact ⟨D, by rw [← map_natCast C, ← hD]; ring⟩

theorem wilson_quotient_integrality_inductive (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = recursive_sequence_def p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = recursive_sequence_def p (n + 1) := by
  obtain ⟨E, hE⟩ := exp_partial_sum_congruent_one (p := p) (n + 1)
  obtain ⟨D, hD⟩ := frobenius_expansion_mod_p_artin_hasse_witt_product (step_indicator_diff_orthogonal_pair_lattice_steps b (n + 1))
  set B : ℚ_[p][X] := step_indicator_diff_orthogonal_pair_lattice_steps (recursive_sequence_def p) (n + 1) with hB
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (step_indicator_diff_orthogonal_pair_lattice_steps b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [trunc_poly_map]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hD' : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    have := congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, map_expand,
      map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] using this
  set a := recursive_sequence_def p (n + 1)
  have h1 : X ^ (n + 2) ∣ (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_sub, ← constantCoeff_apply, map_pow, constantCoeff_apply, hB,
        trunc_poly_coeff _ (Nat.succ_pos n), recursive_seq_zero_eq_one, one_pow, coeff_one_zero, sub_self]
    refine ⟨(p : ℚ_[p][X]) * B' * C a + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have h2 : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow X (by have := hp.out.two_le; nlinarith)) _
  have h3 := frobenius_expansion_divisibility_artin_hasse_witt_product_2 (p := p) (n + 1)
  rw [hE, trunc_poly_succ, map_add, ← hB] at h3
  have h4 : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (step_indicator_diff_orthogonal_pair_lattice_steps b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert dvd_add (dvd_sub h3 h1)
      (h2.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap ℤ_[p] ℚ_[p]))) using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hD']
    ring
  have h5 := X_pow_dvd_iff.1 h4 (n + 1) (Nat.lt_succ_self _)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one, mul_eq_zero] at h5
  refine ⟨_, (sub_eq_zero.1 (h5.resolve_left ?_)).symm⟩
  exact_mod_cast hp.out.ne_zero

theorem wilson_quotient_integrality (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = recursive_sequence_def p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1, by simp [recursive_seq_zero_eq_one]⟩
    | succ n =>
      choose! b hb using ih
      exact wilson_quotient_integrality_inductive n b hb

variable (p) in
theorem wilson_fermat_quotient_construction : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, divisibility_condition_artin_hasse_witt_product (p ^ J) (step_indicator_diff_orthogonal_pair_lattice_steps b (p ^ J)) (artin_hasse_polynomial p (fun _ => 1) J) := by
  choose b hb using wilson_quotient_integrality (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans recursive_seq_zero_eq_one), Subtype.ext ((hb 1).trans recursive_seq_one_eq_one), fun J => ?_⟩
  refine divisibility_condition_artin_hasse_witt_product.independence_descend (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [trunc_poly_map, artin_hasse_map, map_one, PadicInt.algebraMap_apply, hb] using truncated_series_approximation (le_refl (p ^ J))

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
