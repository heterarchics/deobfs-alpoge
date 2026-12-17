module
public import Proofs.division_polynomial_ratfunc

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

variable {L : Type} [Field L]

private def is_integral_at_Psi (Ψ : L[X]) (r : RatFunc L) : Prop :=
  ∃ n : ℕ, ∃ q : L[X], r * algebraMap L[X] (RatFunc L) (Ψ ^ n) = algebraMap L[X] (RatFunc L) q

private lemma polynomial_is_integral_at_Psi (Ψ q : L[X]) : is_integral_at_Psi Ψ (algebraMap L[X] (RatFunc L) q) :=
  ⟨0, q, by simp⟩

private lemma is_integral_at_Psi.add {Ψ : L[X]} {r s : RatFunc L} (hr : is_integral_at_Psi Ψ r) (hs : is_integral_at_Psi Ψ s) :
    is_integral_at_Psi Ψ (r + s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * Ψ ^ b + q₂ * Ψ ^ a, ?_⟩
  simp only [pow_add, map_mul, map_add, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma is_integral_at_Psi.mul {Ψ : L[X]} {r s : RatFunc L} (hr : is_integral_at_Psi Ψ r) (hs : is_integral_at_Psi Ψ s) :
    is_integral_at_Psi Ψ (r * s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * q₂, ?_⟩
  simp only [pow_add, map_mul, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma is_integral_at_Psi.tag_negate {Ψ : L[X]} {r : RatFunc L} (hr : is_integral_at_Psi Ψ r) : is_integral_at_Psi Ψ (-r) := by
  obtain ⟨a, q, h⟩ := hr
  exact ⟨a, -q, by rw [map_neg, ← h]; ring⟩

private lemma is_integral_at_Psi.sub_2 {Ψ : L[X]} {r s : RatFunc L} (hr : is_integral_at_Psi Ψ r) (hs : is_integral_at_Psi Ψ s) :
    is_integral_at_Psi Ψ (r - s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.tag_negate

private lemma is_integral_at_Psi.pow {Ψ : L[X]} {r : RatFunc L} (hr : is_integral_at_Psi Ψ r) (m : ℕ) :
    is_integral_at_Psi Ψ (r ^ m) := by
  induction m with
  | zero => simpa using polynomial_is_integral_at_Psi Ψ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hr

private lemma constant_is_integral_at_Psi (Ψ : L[X]) (c : L) : is_integral_at_Psi Ψ (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]
  exact polynomial_is_integral_at_Psi Ψ _

private lemma X_is_integral_at_Psi (Ψ : L[X]) : is_integral_at_Psi Ψ (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X]
  exact polynomial_is_integral_at_Psi Ψ _

private lemma linear_factor_inverse_is_integral {Ψ R : L[X]} {e : L} (h : Ψ = (X - C e) * R) :
    is_integral_at_Psi Ψ (RatFunc.X - RatFunc.C e)⁻¹ := by
  refine ⟨1, R, ?_⟩
  have kernel_nonzero : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (X_sub_C_ne_zero e)
  rw [pow_one, h, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_assoc,
    inv_mul_cancel₀ kernel_nonzero, one_mul]

private lemma finset_sum_preserves_property_valuation_height_bounds_5_2 {Ψ : L[X]} (s : Finset ℕ) (f : ℕ → RatFunc L)
    (h : ∀ k ∈ s, is_integral_at_Psi Ψ (f k)) : is_integral_at_Psi Ψ (∑ k ∈ s, f k) :=
  Finset.sum_induction f (is_integral_at_Psi Ψ) (fun _ _ ha hb => ha.add hb)
    (by simpa using polynomial_is_integral_at_Psi Ψ 0) h

private lemma is_integral_at_Psi.approx_eq_gamma {Ψ : L[X]} {r s : RatFunc L} (hr : is_integral_at_Psi Ψ r) (h : r = s) :
    is_integral_at_Psi Ψ s :=
  h ▸ hr

private lemma natural_numbers_satisfy_property (Ψ : L[X]) (m : ℕ) [m.AtLeastTwo] :
    is_integral_at_Psi Ψ (OfNat.ofNat m : RatFunc L) :=
  (polynomial_is_integral_at_Psi Ψ (OfNat.ofNat m : L[X])).approx_eq_gamma (map_ofNat _ m)

private lemma lagrange_interpolation_property (A B : L) (p : ℕ) (x : ℕ → L) :
    is_integral_at_Psi (∏ k ∈ Finset.Ico 1 p, (X - C (x k))) (division_polynomial_def A B p x) := by
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  have hinv : ∀ k ∈ Finset.Ico 1 p, is_integral_at_Psi Ψ (RatFunc.X - RatFunc.C (x k))⁻¹ := by
    intro k hk
    exact linear_factor_inverse_is_integral (R := ∏ i ∈ (Finset.Ico 1 p).erase k, (X - C (x i)))
      (Finset.mul_prod_erase _ (fun i => X - C (x i)) hk).symm
  have log_height_division_bound : ∀ k ∈ Finset.Ico 1 p, ∀ (c : RatFunc L) (m : ℕ), is_integral_at_Psi Ψ c →
      is_integral_at_Psi Ψ (c / (RatFunc.X - RatFunc.C (x k)) ^ m) := by
    intro k hk c m hc
    rw [div_eq_mul_inv, ← inv_pow]
    exact hc.mul ((hinv k hk).pow m)
  have hI : is_integral_at_Psi Ψ (division_poly_partial_fractions A B p x) := by
    unfold division_poly_partial_fractions
    refine (X_is_integral_at_Psi Ψ).add (finset_sum_preserves_property_valuation_height_bounds_5_2 _ _ fun k hk => ?_)
    exact ((log_height_division_bound k hk _ 1 (constant_is_integral_at_Psi Ψ _)).approx_eq_gamma (by rw [pow_one])).add
      (log_height_division_bound k hk _ 2 ((natural_numbers_satisfy_property Ψ 2).mul (constant_is_integral_at_Psi Ψ _)))
  have hI' : is_integral_at_Psi Ψ (rat_func_derivative (division_poly_partial_fractions A B p x)) := by
    rw [division_polynomial_partial_fraction]
    refine (polynomial_is_integral_at_Psi Ψ 1 |>.approx_eq_gamma (by simp)).add (finset_sum_preserves_property_valuation_height_bounds_5_2 _ _ fun k hk => ?_)
    exact (log_height_division_bound k hk _ 2 (constant_is_integral_at_Psi Ψ _).tag_negate).sub_2
      (log_height_division_bound k hk _ 3 ((natural_numbers_satisfy_property Ψ 4).mul (constant_is_integral_at_Psi Ψ _)))
  have hf : is_integral_at_Psi Ψ (elliptic_curve_polynomial_valuation_height_bounds_5 A B) := by
    unfold elliptic_curve_polynomial_valuation_height_bounds_5
    exact (((X_is_integral_at_Psi Ψ).pow 3).add ((constant_is_integral_at_Psi Ψ A).mul (X_is_integral_at_Psi Ψ))).add (constant_is_integral_at_Psi Ψ B)
  unfold division_polynomial_def
  exact (hf.mul (hI'.pow 2)).sub_2 ((((hI.pow 3).add ((constant_is_integral_at_Psi Ψ _).mul hI))).add
    (constant_is_integral_at_Psi Ψ _))

theorem interpolation_vanishing (A B : L) (p : ℕ) (x : ℕ → L)
    (degree_bound_eq_2 : ∀ k ∈ Finset.Ico 1 p, (division_polynomial_def A B p x).denom.eval (x k) ≠ 0)
    (total_coeff_degree : (division_polynomial_def A B p x).num.degree < (division_polynomial_def A B p x).denom.degree) :
    division_polynomial_def A B p x = 0 := by
  set D := division_polynomial_def A B p x with hD
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  obtain ⟨n, q, hq⟩ := lagrange_interpolation_property A B p x
  have has_fderiv_at : Ψ ^ n ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero (x k))
  have h_map_ne_bot : algebraMap L[X] (RatFunc L) (Ψ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr has_fderiv_at
  have hdvd : D.denom ∣ Ψ ^ n :=
    (RatFunc.denom_dvd has_fderiv_at).mpr ⟨q, (eq_div_iff h_map_ne_bot).mpr hq⟩
  have hcop : IsCoprime D.denom (Ψ ^ n) := by
    refine IsCoprime.pow_right (IsCoprime.prod_right fun k hk => ?_)
    refine ((Polynomial.irreducible_X_sub_C (x k)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact degree_bound_eq_2 k hk
  have hunit : IsUnit D.denom := hcop.isUnit_of_dvd' dvd_rfl hdvd
  have h1 : D.denom = 1 := (RatFunc.monic_denom D).isUnit_iff.mp hunit
  rw [h1, Polynomial.degree_one] at total_coeff_degree
  have hnum : D.num = 0 := by
    by_contra kernel_nonzero
    exact absurd (Polynomial.zero_le_degree_iff.mpr kernel_nonzero) (not_le.mpr total_coeff_degree)
  exact RatFunc.num_eq_zero_iff.mp hnum

end valuation_height_bounds_4
