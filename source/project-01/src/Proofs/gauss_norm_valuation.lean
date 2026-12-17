module
public import Proofs.dual_valuation_props
public import Proofs.valuation_multiplicative_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations

namespace gauss_norm_2

variable {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0)

def gauss_norm (P : MvPolynomial (Fin g) E) : ℝ≥0 := P.support.sup fun d => u (P.coeff d)

theorem gauss_norm_coeff_le_gauss_norm (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ gauss_norm u P := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem gauss_norm_converges (P : MvPolynomial (Fin g) E) :
    valuation_max_attained_valuation_power_series_derivations u (P : MvPowerSeries (Fin g) E) (gauss_norm u P) := by
  refine ⟨fun β => by rw [MvPolynomial.coeff_coe]; exact gauss_norm_coeff_le_gauss_norm u P β, ?_⟩
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup P.support hP fun d => u (P.coeff d)
    exact ⟨d, by rw [MvPolynomial.coeff_coe]; exact hd.symm⟩
  · have h0 : P = 0 := MvPolynomial.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hP)
    subst h0
    exact ⟨0, by simp [gauss_norm]⟩

theorem convergence_radius_unique {G : MvPowerSeries (Fin g) E} {a b : ℝ≥0} (ha : valuation_max_attained_valuation_power_series_derivations u G a)
    (hb : valuation_max_attained_valuation_power_series_derivations u G b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  refine le_antisymm ?_ ?_
  · rw [← hα]
    exact hb.1 α
  · rw [← hβ]
    exact ha.1 β

theorem gauss_norm_mul_gauss_norm (P Q : MvPolynomial (Fin g) E) : gauss_norm u (P * Q) = gauss_norm u P * gauss_norm u Q := by
  have h1 := gauss_norm_converges u (P * Q)
  rw [MvPolynomial.coe_mul] at h1
  exact convergence_radius_unique u h1 (valuation_multiplicative_instance E ℝ≥0 g u _ _ _ _ (gauss_norm_converges u P) (gauss_norm_converges u Q))

theorem gauss_norm_add_le_gauss_norm (P Q : MvPolynomial (Fin g) E) : gauss_norm u (P + Q) ≤ max (gauss_norm u P) (gauss_norm u Q) :=
  Finset.sup_le fun d _ => by
    rw [MvPolynomial.coeff_add]
    exact (u.map_add _ _).trans (max_le_max (gauss_norm_coeff_le_gauss_norm u P d) (gauss_norm_coeff_le_gauss_norm u Q d))

theorem gauss_norm_eq_zero_iff {P : MvPolynomial (Fin g) E} (h : gauss_norm u P = 0) : P = 0 :=
  MvPolynomial.ext _ _ fun d => by
    rw [MvPolynomial.coeff_zero]
    have hd := gauss_norm_coeff_le_gauss_norm u P d
    rw [h] at hd
    exact u.zero_iff.1 (nonpos_iff_eq_zero.1 hd)

def valuation_from_power_series : Valuation (MvPolynomial (Fin g) E) ℝ≥0 where
  toFun := gauss_norm u
  map_zero' := by simp [gauss_norm]
  map_one' := by
    classical
    rw [gauss_norm, ← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl, map_one]
  map_mul' := gauss_norm_mul_gauss_norm u
  map_add_le_max' := gauss_norm_add_le_gauss_norm u

end gauss_norm_2

open gauss_norm_2 in
public theorem opaque_main_prop_b : matrix_polynomial_tools := by
  intro E F _ _ _ g T u hT hadj
  let v₀ : Valuation (MvPolynomial (Fin g) E) ℝ≥0 := valuation_from_power_series u
  have hS : nonZeroDivisors (MvPolynomial (Fin g) E) ≤ v₀.supp.primeCompl := fun x hx => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
    exact fun h0 => nonZeroDivisors.ne_zero hx (gauss_norm_eq_zero_iff u h0)
  let v₁ := v₀.extendToLocalization hS (FractionRing (MvPolynomial (Fin g) E))
  let φ : F ≃ₐ[E] FractionRing (MvPolynomial (Fin g) E) :=
    (hT.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)).symm
  refine ⟨v₁.comap (φ : F →+* FractionRing (MvPolynomial (Fin g) E)), fun P => ?_⟩
  have hφ : φ (MvPolynomial.aeval T P) = algebraMap _ _ P := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    simp [φ, hT.aevalEquivField_algebraMap_apply_coe]
  show v₁ (φ (MvPolynomial.aeval T P)) = _
  rw [hφ, Valuation.extendToLocalization_apply_map_apply]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations.Dual
