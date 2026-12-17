module
public import Proofs.dual_derivations_valuation
public import Proofs.mv_poly_l1_norm
public import Proofs.growth_function_integral

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace homogeneous_vanishing_height

section Size
variable {σ : Type}

theorem height_bound_preserved_under_X_mul {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc : bounded_height_number_field_structure h (X i * c)) :
    bounded_height_number_field_structure h c :=
  polynomial_l1_norm_height.gheight_injective_reindex (fun b => b + Finsupp.single i 1) (add_left_injective _)
    (fun b => by rw [mul_comm, coeff_mul_X]) (fun b => by rw [map_add]; exact Nat.le_add_right _ _) hc

theorem height_bound_preserved_under_X_pow_mul {h : ℕ} (i : σ) :
    ∀ (a : ℕ) {c : MvPolynomial σ ℤ}, bounded_height_number_field_structure h (X i ^ a * c) → bounded_height_number_field_structure h c
  | 0, c, hc => by simpa using hc
  | a + 1, c, hc => height_bound_preserved_under_X_pow_mul i a (height_bound_preserved_under_X_mul i (by rwa [pow_succ', mul_assoc] at hc))

theorem power_of_X_divisor_bounded_by_height {h a : ℕ} {i : σ} {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : bounded_height_number_field_structure h c)
    (hd : X i ^ a ∣ c) : a ≤ h := by
  obtain ⟨d, rfl⟩ := hd
  have moller_character_formula : d ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have := hc.1
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) moller_character_formula, totalDegree_X_pow] at this
  omega

theorem factor_out_max_power_of_X {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : bounded_height_number_field_structure h c) :
    ∃ a c', a ≤ h ∧ c = X i ^ a * c' ∧ bounded_height_number_field_structure h c' ∧ ¬ X i ∣ c' := by
  classical
  have hex : ∃ a, ¬ X i ^ (a + 1) ∣ c := ⟨h, fun hd => by have := power_of_X_divisor_bounded_by_height hc0 hc hd; omega⟩
  set a := Nat.find hex with ha
  have hdvd : X i ^ a ∣ c := by
    rcases Nat.eq_zero_or_eq_succ_pred a with h0 | h1
    · rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨c', hc'⟩ := hdvd
  refine ⟨a, c', power_of_X_divisor_bounded_by_height hc0 hc ⟨c', hc'⟩, hc', height_bound_preserved_under_X_pow_mul i a (hc' ▸ hc), ?_⟩
  rintro ⟨e, rfl⟩
  exact Nat.find_spec hex ⟨e, by rw [pow_succ, mul_assoc]; exact hc'⟩

end Size

section Field
variable {K : Type} [Field K] {n : ℕ}

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {S : Subring K} {z : Fin n → K} (hz : ∀ j, z j ∈ S) (c : MvPolynomial (Fin n) ℤ) :
    aeval z c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C m => simpa using S.intCast_mem m
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

theorem bounded_height_nonvanishing_derivative [CharZero K] {h : ℕ} {z : Fin n → K} (i : Fin n) {a : K}
    (hz : AlgebraicIndependent ℚ z) (ha : bounded_dependence_with_constant h z a) :
    ∃ p : Polynomial (MvPolynomial (Fin n) ℤ), (p.map (aeval z).toRingHom).eval a = 0 ∧
      (∀ l, bounded_height_number_field_structure h (p.coeff l)) ∧ ∃ l, ¬ X i ∣ p.coeff l := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_analytic_on_nhd⟩ := ha
  set q := optionEquivLeft ℤ (Fin n) H with hq
  have hqb := (polynomial_l1_norm_height.g_tightness_option_equiv h_second_component_16).2
  have zero_character_bounded_denominator : q ≠ 0 := by
    rw [hq]; exact fun h0 => h_alg_indep_apply ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  obtain ⟨l₀, hl₀⟩ : ∃ l, q.coeff l ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn; push_neg at cubic_diophantine_bound_for_helper_fn; exact zero_character_bounded_denominator (Polynomial.ext fun l => by simp [cubic_diophantine_bound_for_helper_fn l])
  have hex : ∃ a, ¬ ∀ l, X i ^ (a + 1) ∣ q.coeff l :=
    ⟨h, fun hd => by have := power_of_X_divisor_bounded_by_height hl₀ (hqb l₀) (hd l₀); omega⟩
  set e := Nat.find hex with he
  have hdvd : ∀ l, X i ^ e ∣ q.coeff l := by
    rcases Nat.eq_zero_or_eq_succ_pred e with h0 | h1
    · intro l; rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨p, hp⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd
  have hcoeff : ∀ l, q.coeff l = X i ^ e * p.coeff l := fun l => by
    rw [hp, Polynomial.coeff_C_mul]
  refine ⟨p, ?_, fun l => height_bound_preserved_under_X_pow_mul i e ((hcoeff l) ▸ hqb l), ?_⟩
  · have h1 := bounded_height_framework.V.height_bound_framework_2.weighted_family.auxiliary_transfer_statement.optionEquivLeft_eval_aeval_growth_function_integral_condition z a H
    rw [h_analytic_on_nhd, ← hq, hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    simpa using pow_ne_zero e (hz.ne_zero i)
  · obtain ⟨l, hl⟩ := not_forall.mp (Nat.find_spec hex)
    refine ⟨l, fun ⟨d, hd⟩ => hl ⟨d, ?_⟩⟩
    rw [pow_succ, mul_assoc, ← hd]; exact hcoeff l

end Field

end homogeneous_vanishing_height

end bounded_height_framework.height_bound_valuation_framework
