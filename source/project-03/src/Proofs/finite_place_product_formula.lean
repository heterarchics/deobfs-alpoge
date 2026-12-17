module
public import Proofs.adelic_height_formula
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField IsDedekindDomain

private lemma unzero_toAdd_eq_log_valuation_height_bounds_5_2 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma finite_place_log_norm_eq {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) :
    Real.log ‖FinitePlace.embedding w c‖ =
      -((valuation_log_gaussian_theta_transformations w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have boolean_component_weight : w.valuation L c ≠ 0 := (w.valuation L).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow,
    Real.log_zpow, unzero_toAdd_eq_log_valuation_height_bounds_5_2 boolean_component_weight, valuation_log_gaussian_theta_transformations]
  push_cast
  ring

private lemma finite_place_norm_pos_gaussian_theta_transformations {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) :
    0 < ‖FinitePlace.embedding w c‖ :=
  norm_pos_iff.mpr ((map_ne_zero _).mpr hc)

private lemma finite_place_prod_eq_inv_norm {L : Type} [Field L] [NumberField L] {c : L} (hc : c ≠ 0) :
    (Function.mulSupport fun w : HeightOneSpectrum (𝓞 L) => ‖FinitePlace.embedding w c‖).Finite ∧
      ∏ᶠ w : HeightOneSpectrum (𝓞 L), ‖FinitePlace.embedding w c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun w : HeightOneSpectrum (𝓞 L) => ‖FinitePlace.embedding w c‖) =
      (fun v : FinitePlace L => v c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext w
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply w c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => v c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ w, f w) key

theorem height_one_spectrum_product_formula : product_formula_for_nonzero_element_gaussian_theta_transformations := by
  intro L _ _ c hc
  obtain ⟨hfin, H_product_rule⟩ := finite_place_prod_eq_inv_norm hc
  have h_sum_elim_eq : (fun w : HeightOneSpectrum (𝓞 L) =>
      (valuation_log_gaussian_theta_transformations w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) =
      fun w => -Real.log ‖FinitePlace.embedding w c‖ := by
    funext w
    rw [finite_place_log_norm_eq w hc, neg_neg]
  rw [h_sum_elim_eq]
  refine ⟨hfin.subset fun w hw => ?_, ?_⟩
  · intro h1
    apply hw
    simp [show ‖FinitePlace.embedding w c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun w => finite_place_norm_pos_gaussian_theta_transformations w hc, H_product_rule,
      Real.log_inv, neg_neg]
