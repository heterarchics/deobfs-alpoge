import Proofs.dvr_approximation_property

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

open Polynomial in
theorem scheme_valuation_approximation_implication_chain : scheme_data_bundle → dvr_residue_field_finite → transcendental_derivation_structure → dvring_approximation_existence → finite_place_approximation_property → bounded_symbol_existence_property := by
  intro h_bound_39 d_is_integral h_intro_var_34 h_module_ext hCA F K _ _ _ _ _ _ C j h_p_bound_3 n P X l ν hg h_intro_var_49 hx h_extra_hypothesis_9
  obtain ⟨t, ht⟩ := (h_intro_var_49 X.x).1 hx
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
  obtain ⟨d, hdt, h_finrank_pos, -⟩ := h_intro_var_34 F C t pred_trace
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
  have := (d_is_integral F O h_cover_11).1
  obtain ⟨n', B, θ, ch, hA⟩ := h_module_ext F C O ν d h_cover_11 hd h_extra_hypothesis_9
  have h_le_hi := (h_bound_39.feasible_set_def F C).1
  exact hCA F C.field h_le_hi K X d h_p_bound_3.2 ⟨t, ht⟩ hXD n P l O n' B θ ch ν h_cover_11 hd hg mem_o_iff_le_one h_intro_var_49 hA

end bounded_height_framework.scheme_height_bounds.Scheme
