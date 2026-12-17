module
public import Proofs.power_series_valuation_2
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
open NumberField IsDedekindDomain
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ}

def sum_elim_scaled (c : L) : MvPolynomial (Fin g) L →ₐ[L] MvPolynomial (Fin g) L :=
  MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i

theorem scale_algebra_map_monomial (c : L) (α : Fin g →₀ ℕ) (a : L) :
    sum_elim_scaled c (MvPolynomial.monomial α a) = MvPolynomial.monomial α (c ^ α.degree * a) := by
  rw [sum_elim_scaled, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.degree_eq_sum]
  simp only [mul_pow, Finsupp.prod_mul, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_pow α fun _ => MvPolynomial.C c, Finset.prod_pow_eq_pow_sum, map_mul, map_pow]
  ring

theorem scale_algebra_map_injective {c : L} (hc : c ≠ 0) : Function.Injective (sum_elim_scaled (g := g) c) := by
  have h : (sum_elim_scaled c⁻¹).comp (sum_elim_scaled c) = AlgHom.id L (MvPolynomial (Fin g) L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [sum_elim_scaled, ← mul_assoc, ← MvPolynomial.C_mul, hc]
  exact Function.LeftInverse.injective (g := sum_elim_scaled c⁻¹) fun P => by simpa using AlgHom.congr_fun h P

theorem valuation_polynomial_approximable (v : Valuation L ℤᵐ⁰) (P : MvPolynomial (Fin g) L) :
    ∃ a, valuation_max_attained_valuation_power_series_derivations v (P : MvPowerSeries (Fin g) L) a := by
  classical
  obtain ⟨α, -, hα⟩ := Finset.exists_max_image (insert 0 P.support) (fun β => v (P.coeff β))
    ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨v (P.coeff α), fun β => ?_, α, by rw [MvPolynomial.coeff_coe]⟩
  rw [MvPolynomial.coeff_coe]
  by_cases hβ : β ∈ P.support
  · exact hα β (Finset.mem_insert_of_mem hβ)
  · have : P.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hβ
    rw [this, map_zero]
    exact zero_le'

theorem valuation_divisibility_by_power (v : Valuation L ℤᵐ⁰) {π c : L} (hπ : v π < 1) (hc : c ≠ 0)
    (P : MvPolynomial (Fin g) L) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ Q : MvPolynomial (Fin g) v.integer,
      sum_elim_scaled c (Q.map v.integer.subtype) = MvPolynomial.C (π ^ k) * P := by
  classical
  have key : ∀ α, ∃ n : ℕ, ∀ k ≥ n, v (π ^ k * (P.coeff α / c ^ α.degree)) ≤ 1 := by
    intro α
    by_cases h0 : P.coeff α / c ^ α.degree = 0
    · exact ⟨0, fun k _ => by simp [h0]⟩
    · have kernel_nonzero : v (P.coeff α / c ^ α.degree) ≠ 0 := (Valuation.ne_zero_iff v).2 h0
      obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ (Units.mk0 _ kernel_nonzero)⁻¹
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0] at hn
      refine ⟨n, fun k hk => ?_⟩
      rw [map_mul, map_pow]
      calc v π ^ k * v (P.coeff α / c ^ α.degree) ≤ v π ^ n * v (P.coeff α / c ^ α.degree) :=
            mul_le_mul' (pow_le_pow_right_of_le_one' hπ.le hk) le_rfl
        _ ≤ (v (P.coeff α / c ^ α.degree))⁻¹ * v (P.coeff α / c ^ α.degree) :=
            mul_le_mul' hn.le le_rfl
        _ = 1 := inv_mul_cancel₀ kernel_nonzero
  choose n hn using key
  refine ⟨∑ α ∈ P.support, n α, fun k hk => ?_⟩
  have hint : ∀ α, v (π ^ k * (P.coeff α / c ^ α.degree)) ≤ 1 := fun α => by
    by_cases hα : α ∈ P.support
    · exact hn α k ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα).trans hk)
    · have : P.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hα
      simp [this]
  refine ⟨∑ α ∈ P.support, MvPolynomial.monomial α ⟨_, hint α⟩, ?_⟩
  rw [map_sum, map_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.map_monomial, scale_algebra_map_monomial, MvPolynomial.C_mul_monomial]
  congr 1
  simp only [Subring.subtype_apply]
  field_simp

variable {K : Type} [Field K] [Algebra L K]

def valuation_ring_hom_valuation_power_series_derivations (R : Subring K) (v : Valuation L ℤᵐ⁰) (hR : ∀ c : L, v c ≤ 1 → algebraMap L K c ∈ R) :
    v.integer →+* R :=
  ((algebraMap L K).comp v.integer.subtype).codRestrict R fun c => hR c c.2

variable (R : Subring K) (v : Valuation L ℤᵐ⁰) (hR : ∀ c : L, v c ≤ 1 → algebraMap L K c ∈ R) (U : Fin g → R)

theorem eval2_hom_scale_compat (τ : R →+* MvPowerSeries (Fin g) L)
    (div_mul_cancel_2 : ∀ (a : L) (h : algebraMap L K a ∈ R), v a ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C a) (c : L)
    (h_first_2 : ∀ i, τ (U i) = MvPowerSeries.C c * MvPowerSeries.X i) (Q : MvPolynomial (Fin g) v.integer) :
    τ (MvPolynomial.eval₂Hom (valuation_ring_hom_valuation_power_series_derivations R v hR) U Q) =
      (sum_elim_scaled c (Q.map v.integer.subtype) : MvPowerSeries (Fin g) L) := by
  have h : τ.comp (MvPolynomial.eval₂Hom (valuation_ring_hom_valuation_power_series_derivations R v hR) U) = MvPolynomial.coeToMvPowerSeries.ringHom.comp
      ((sum_elim_scaled c).toRingHom.comp (MvPolynomial.map v.integer.subtype)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : valuation_ring_hom_valuation_power_series_derivations R v hR a = ⟨algebraMap L K a, hR a a.2⟩ := rfl
      simp [this, div_mul_cancel_2 _ _ a.2, sum_elim_scaled]
    · intro i
      simp [sum_elim_scaled, h_first_2]
  exact RingHom.congr_fun h Q

theorem coe_eval₂Hom (c : L) (T : Fin g → K) (hT : ∀ i, (U i : K) = algebraMap L K c * T i)
    (Q : MvPolynomial (Fin g) v.integer) :
    (MvPolynomial.eval₂Hom (valuation_ring_hom_valuation_power_series_derivations R v hR) U Q : K) =
      MvPolynomial.aeval T (sum_elim_scaled c (Q.map v.integer.subtype)) := by
  have h : R.subtype.comp (MvPolynomial.eval₂Hom (valuation_ring_hom_valuation_power_series_derivations R v hR) U) = (MvPolynomial.aeval T).toRingHom.comp
      ((sum_elim_scaled c).toRingHom.comp (MvPolynomial.map v.integer.subtype)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [valuation_ring_hom_valuation_power_series_derivations, sum_elim_scaled]
      rfl
    · intro i
      simp [sum_elim_scaled, hT]
  exact RingHom.congr_fun h Q

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
