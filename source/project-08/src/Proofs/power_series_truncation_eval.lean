module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

variable {R : Type*} [CommRing R]

theorem trunc_eval_divisibility (P : Polynomial R) (t₀ : R) (n : ℕ) :
    t₀ ^ n ∣ P.eval t₀ - (trunc n (P : R⟦X⟧)).eval t₀ := by
  have h : (Polynomial.X : Polynomial R) ^ n ∣ P - trunc n (P : R⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd]
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q.eval t₀, ?_⟩
  rw [← Polynomial.eval_sub, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

noncomputable def power_series_eval_mod_tn (t₀ : R) (n : ℕ) : R⟦X⟧ →+* R ⧸ Ideal.span {t₀ ^ n} where
  toFun φ := Ideal.Quotient.mk _ ((trunc n φ).eval t₀)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton, ← dvd_neg, neg_sub]
    simpa using trunc_eval_divisibility (1 : Polynomial R) t₀ n
  map_mul' φ ψ := by
    rw [← map_mul, ← Polynomial.eval_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ← dvd_neg, neg_sub]
    exact trunc_eval_divisibility _ t₀ n
  map_zero' := by simp
  map_add' φ ψ := by simp [map_add]

theorem power_series_eval_mod_tn_unfold (t₀ : R) (n : ℕ) (φ : R⟦X⟧) :
    power_series_eval_mod_tn t₀ n φ = Ideal.Quotient.mk _ ((trunc n φ).eval t₀) :=
  rfl

theorem power_series_eval_mod_tn_polynomial (t₀ : R) (n : ℕ) (P : Polynomial R) :
    power_series_eval_mod_tn t₀ n (P : R⟦X⟧) = Ideal.Quotient.mk _ (P.eval t₀) := by
  rw [power_series_eval_mod_tn_unfold, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact trunc_eval_divisibility P t₀ n

theorem power_series_eval_mod_tn_constant (t₀ : R) (n : ℕ) (r : R) :
    power_series_eval_mod_tn t₀ n (C r) = Ideal.Quotient.mk _ r := by
  simpa using power_series_eval_mod_tn_polynomial t₀ n (Polynomial.C r)

theorem power_series_eval_mod_tn_X (t₀ : R) (n : ℕ) : power_series_eval_mod_tn t₀ n X = Ideal.Quotient.mk _ t₀ := by
  simpa using power_series_eval_mod_tn_polynomial t₀ n Polynomial.X

theorem quotient_eq_implies_dvd {t₀ x y : R} {n : ℕ}
    (h : Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y) : t₀ ^ n ∣ x - y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h

theorem dvd_implies_quotient_eq {t₀ x y : R} {n : ℕ} (h : t₀ ^ n ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton]

end valuation_height_bounds_4
