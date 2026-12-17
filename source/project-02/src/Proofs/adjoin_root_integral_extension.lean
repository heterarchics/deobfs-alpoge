import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace adjoin_root_integral_extension

open Polynomial IsLocalRing

variable {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F]

lemma irreducible_of_monic_mod_maximal {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) : Irreducible h :=
  hm.irreducible_of_irreducible_map (residue O) h hr

lemma monic_mod_irreducible_degree_ne_zero {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) :
    h.degree ≠ 0 := by
  have := Polynomial.degree_pos_of_irreducible hr
  rw [hm.degree_map] at this
  exact this.ne'

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma to_function_integral {h : O[X]} (hm : h.Monic) : Algebra.IsIntegral O (AdjoinRoot h) := by
  have := (AdjoinRoot.powerBasis' hm).finite
  infer_instance

def derivation_quotient_rule_derivation_quotient_extension (h : O[X]) :
    AdjoinRoot h ⧸ (maximalIdeal O).map (AdjoinRoot.of h) ≃+* AdjoinRoot (h.map (residue O)) :=
  AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (maximalIdeal O) h

lemma image_maximal_ideal_is_maximal {h : O[X]} (hr : Irreducible (h.map (residue O))) :
    ((maximalIdeal O).map (AdjoinRoot.of h)).IsMaximal := by
  have : Fact (Irreducible (h.map (residue O))) := ⟨hr⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField _) (derivation_quotient_rule_derivation_quotient_extension h).toMulEquiv

lemma unique_2 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O)))
    (M : Ideal (AdjoinRoot h)) (hM : M.IsMaximal) :
    M = (maximalIdeal O).map (AdjoinRoot.of h) := by
  have := to_function_integral hm
  have hc : (M.comap (algebraMap O (AdjoinRoot h))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (Algebra.IsIntegral.isIntegral) M
  have he := IsLocalRing.eq_maximalIdeal hc
  have hle : (maximalIdeal O).map (AdjoinRoot.of h) ≤ M := by
    rw [Ideal.map_le_iff_le_comap, ← AdjoinRoot.algebraMap_eq, he]
  exact ((image_maximal_ideal_is_maximal hr).eq_of_le hM.ne_top hle).symm

end adjoin_root_integral_extension

theorem adjoin_root_integral_extension : derivation_integral_closure := by
  intro O F _ _ _ _ _ _ h hm hr
  have hI := adjoin_root_integral_extension.irreducible_of_monic_mod_maximal hm hr
  refine ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hI, ?_⟩
  have hdom : IsDomain (AdjoinRoot h) := AdjoinRoot.isDomain_of_prime hI.prime
  set J := (IsLocalRing.maximalIdeal O).map (AdjoinRoot.of h) with left_kernel_of_one_minus_eps
  have h_in_restrict_support : J.IsMaximal := adjoin_root_integral_extension.image_maximal_ideal_is_maximal hr
  have hloc : IsLocalRing (AdjoinRoot h) :=
    IsLocalRing.of_unique_max_ideal ⟨J, h_in_restrict_support, fun M hM => adjoin_root_integral_extension.unique_2 hm hr M hM⟩
  have det_bounds_eq : J = IsLocalRing.maximalIdeal (AdjoinRoot h) := IsLocalRing.eq_maximalIdeal h_in_restrict_support
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (adjoin_root_integral_extension.monic_mod_irreducible_degree_ne_zero hm hr)
  have hmem : AdjoinRoot.of h ϖ ∈ J := Ideal.mem_map_of_mem _ hϖ.not_isUnit
  have bounded_integer_matrix_span : ¬IsField (AdjoinRoot h) := by
    intro hf
    have kernel_nonzero : AdjoinRoot.of h ϖ ≠ 0 := by
      rw [← map_zero (AdjoinRoot.of h)]
      exact hinj.ne hϖ.ne_zero
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel kernel_nonzero
    exact h_in_restrict_support.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsUnit.of_mul_eq_one _ hy))
  have assoc_prime_loc : (IsLocalRing.maximalIdeal (AdjoinRoot h)).IsPrincipal := by
    rw [← det_bounds_eq, left_kernel_of_one_minus_eps, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have h_discrete_val_ring : IsDiscreteValuationRing (AdjoinRoot h) :=
    ((IsDiscreteValuationRing.TFAE (AdjoinRoot h) bounded_integer_matrix_span).out 5 1).1 assoc_prime_loc
  refine ⟨hdom, h_discrete_val_ring, det_bounds_eq, fun hp => ?_⟩
  have : Fact (Irreducible (h.map (IsLocalRing.residue O))) := ⟨hr⟩
  have := (AdjoinRoot.powerBasis hr.ne_zero).finite
  have : PerfectField (AdjoinRoot (h.map (IsLocalRing.residue O))) :=
    Algebra.IsAlgebraic.perfectField (IsLocalRing.ResidueField O)
  exact PerfectField.of_ringEquiv
    ((adjoin_root_integral_extension.derivation_quotient_rule_derivation_quotient_extension h).symm.trans (Ideal.quotEquivOfEq det_bounds_eq))

end bounded_height_framework.smooth_proper_integral_curve
