import Proofs.formally_smooth_stalk_basis
import Proofs.valuation_height_estimates
import Proofs.scheme_valuation_chain
import Proofs.scheme_height_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

open Polynomial in
theorem minimal_prime_valuation_bound_consequence (k : scheme_data_bundle) (c : conjecture_bundle_reduced_basis_valuation) (hS : full_equivalence_data.formally_smooth_derivation_equiv) : minimal_prime_valuation_bound := by
  intro F K _ _ _ _ _ _ C j h_p_bound_3 X l μ q v hg ⟨t, ht⟩ frame_derivative_formula q0 q_bracket_bound hq hM
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra F K := ((algebraMap dual_algebraic_closure_Q K).comp (algebraMap F dual_algebraic_closure_Q)).toAlgebra
  have _ : IsScalarTower F C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_p_bound_3.1 a).symm
  have _ : IsScalarTower F dual_algebraic_closure_Q K := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hj : ∀ a, algebraMap C.field K a = j a := fun a => rfl
  let δ : Derivation F C.field K := (X.D.restrictScalars F).compAlgebraMap C.field
  have hδ : ∀ a, δ a = X.D (j a) := fun a => rfl
  have h_delta_le_t : δ t = 1 := by rw [hδ, ht, X.hD]
  have pred_trace : Transcendental F t := by
    intro halg
    have hint : IsIntegral F t := halg.isIntegral
    have hsep : (minpoly F t).Separable := (minpoly.irreducible hint).separable
    have h0 := congrArg δ (minpoly.aeval F t)
    rw [Derivation.map_aeval, map_zero, h_delta_le_t] at h0
    have h1 : aeval t (derivative (minpoly F t)) = 0 := by
      have h2 : j (aeval t (derivative (minpoly F t))) = 0 := by
        rw [← hj, ← mul_one (algebraMap C.field K _), ← Algebra.smul_def]; exact h0
      exact (map_eq_zero_iff j j.injective).1 h2
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F t) h1
  obtain ⟨d, hdt, h_finrank_pos, -⟩ := differential_form_properties k F C t pred_trace
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    have h := congrArg δ.liftKaehlerDifferential (h_finrank_pos a)
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h_delta_le_t, Algebra.smul_def, mul_one] at h
    rw [hj, ← hδ]; exact h
  set O := (l.maximalIdeal.valuation F).valuationSubring with hO
  have mem_o_iff_le_one : ∀ a, a ∈ O ↔ l a ≤ 1 := by
    intro a
    rw [hO, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
      FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff 
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  have h_cover_11 : O ≠ ⊤ := by
    intro hT
    obtain ⟨π, hπ⟩ := (l.maximalIdeal).valuation_exists_uniformizer F
    have hmem : π⁻¹ ∈ O := hT ▸ ValuationSubring.mem_top _
    rw [hO, Valuation.mem_valuationSubring_iff, map_inv₀, hπ] at hmem
    exact absurd hmem (by simp)
  have hd : d ≠ 0 := by
    intro h0; rw [h0, Derivation.zero_apply] at hdt; exact zero_ne_one hdt
  have := (valuation_subring_dvr F O h_cover_11).1
  obtain ⟨n, B, θ, hA, hN⟩ :=
    torsor_construction k (scheme_valuation_derivation_chain k valuation_subring_dvr (scheme_main_implication_scheme_theoretic_main_3 k) (scheme_implication_theorem k) dvr_generic_point (scheme_section_main_result k)) hS h_cover_11 hd hM
  exact valuation_ring_height_estimate valuation_subring_dvr (scheme_final_consequence k valuation_subring_dvr) (closure_and_parts k c).frame_span_basis
    (scheme_main_result_scheme_theoretic_main_3 valuation_subring_dvr localization_dvr (scheme_prop_j_theorem k) scheme_main_theorem) F C.field (k.feasible_set_def F C).1 K X d h_p_bound_3.2 ⟨t, ht⟩ hXD l O n B θ μ q v
    h_cover_11 hd hg mem_o_iff_le_one frame_derivative_formula q0 q_bracket_bound hq hA hN

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
