module
public import Proofs.valuation_subring_residue_3
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open IsLocalRing Polynomial bounded_height_framework_2.gaussian_theta_transformations.Dual valuation_residue_field_properties
open scoped NNReal

public theorem main_implication_chain_valuation_extension_main_theorems_2 : verification_structure_A → valuation_algebraic_independence_characterization → valuation_comap_generator_property → valuation_adjoin_integral_property := by
  intro k all_evals_vanish h_subalgebra_le _ K _ J _ s w theta_shifted_by_characteristic E M h_continuous_on_5 hE h_e_le_m hM F _ _ g x₀ ζ hx₀ hζ h_extra_hypothesis_9
  classical
  obtain ⟨complex_sign_to_zmod2, T, hB, hG⟩ := h_subalgebra_le K J s w theta_shifted_by_characteristic E M h_continuous_on_5 hE h_e_le_m hM F g x₀ ζ hx₀ hζ h_extra_hypothesis_9
  set v : Valuation F ℝ≥0 := w.comap ζ with v_def_2
  set u : Valuation K ℝ≥0 := v.comap (algebraMap K F) with hu_def
  have hc : ∀ c, v (algebraMap K F c) = u c := fun _ => rfl
  have hwc : ∀ c, w (algebraMap dual_algebraic_closure_Q ℂ c) = s.v c := ((all_evals_vanish s J).2 w theta_shifted_by_characteristic h_continuous_on_5).2.1
  have hu : ∀ c, u c = s.v (algebraMap K dual_algebraic_closure_Q c) := fun c => by
    rw [← hwc]
    exact congrArg w (RingHom.congr_fun hζ c)
  have hlt : v (s.p : F) < 1 := by
    rw [← map_natCast (algebraMap K F), hc, hu, map_natCast]
    exact s.lt
  have hfix : ∀ c, u c ≤ 1 → ∃ n : ℕ, 0 < n ∧ u (c ^ s.p ^ n - c) < 1 := fun c hc1 => by
    rw [hu] at hc1
    obtain ⟨n, hn, h⟩ := (k.dual_valuation_axioms_dual_height_bound_instances s).2.1 _ hc1
    exact ⟨n, hn, by rwa [hu, map_sub, map_pow]⟩
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  have := perfect_field_result u v hc s.prime hlt hfix
  have := residue_field_char_p_valuation_residue_field v s.prime hlt
  have hind := good_condition_of_alg_indep u v hc T hT hG
  have := residue_field_finite_dim u v hc T hT hB hG
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis (residue_subfield u v hc) (residue_tuple v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have : Algebra.EssFiniteType (residue_subfield u v hc) (ResidueField v.valuationSubring) := by
    have : Algebra.EssFiniteType (residue_subfield u v hc)
        (IntermediateField.adjoin (residue_subfield u v hc) (Set.range (residue_tuple v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (residue_tuple v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (residue_subfield u v hc)
      (IntermediateField.adjoin (residue_subfield u v hc) (Set.range (residue_tuple v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (residue_subfield u v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq product_valuation_bound_relation_valuation_construction
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : residue_tuple v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have aeval_injective : AlgebraicIndependent (residue_subfield u v hc) (residue_tuple v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := alg_indep_of_good_tuple u v hc T' hT' aeval_injective
  have hAI : AlgebraicIndependent K T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra kernel_nonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 kernel_nonzero
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => u (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff u).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K T' := ((k.dual_frame_determinant_characterization_dual_height_bound_instances K F g T).2.2 hB).2.1 T' hAI
  have hsub : Subfield.closure (Set.range T') ≤ (IntermediateField.adjoin K (Set.range T')).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)
  refine ⟨T', hB', hG', fun x => ⟨?_, fun hx => ?_⟩⟩
  · obtain ⟨c, hcx⟩ := complex_sign_to_zmod2 x
    exact ⟨algebraMap K F c, IntermediateField.algebraMap_mem _ c, hcx⟩
  obtain ⟨y, h_y_def_5⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (residue_tuple v T' hT'))
  have : CharP A s.p := subfield_char_p_valuation_residue_field v s.prime hlt A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (residue_subfield u v hc) (ResidueField v.valuationSubring)))
  have hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := fixed_point_frobenius_power u v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (residue_subfield u v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (residue_subfield u v hc)
      (S : Set (ResidueField v.valuationSubring))).toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le (t := B.toSubfield)).2 ?_ ha'
    rintro w (⟨u, rfl⟩ | hw)
    · exact IntermediateField.subset_adjoin A _ ⟨u, rfl⟩
    · have hw' : w = residue_tuple v T' hT' (e.symm ⟨w, hw⟩) := by
        rw [hres]
        simp
      rw [hw']
      exact B.algebraMap_mem ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  have hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    separability_transfer ((algebraMap (IntermediateField.adjoin (residue_subfield u v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  have : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ h_ell_le_bound ell_r_le_ell_r using fun i : ℕ => lift_subfield_closure_element v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let q_maps_into_valuation_subring : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have coeff_characterization : ∀ n, q_maps_into_valuation_subring.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [q_maps_into_valuation_subring, Polynomial.coeff_monomial]
  have h_lifts_degree : q_maps_into_valuation_subring.map (residue v.valuationSubring) = (minpoly A y).map (algebraMap A _) := by
    ext n
    rw [coeff_map, coeff_map, coeff_characterization]
    split_ifs with h
    · exact ell_r_le_ell_r n
    · rw [map_zero, Polynomial.notMem_support_iff.1 h, map_zero]
  have aeval_homogeneous_scaling_independence_valuation : ∀ p : (v.valuationSubring)[X], residue v.valuationSubring (p.eval ⟨x, hx⟩) =
      (p.map (residue v.valuationSubring)).eval y := fun p => by
    rw [eval_map, ← h_y_def_5, eval₂_at_apply]
  have hcoe : ∀ p : (v.valuationSubring)[X], (p.map v.valuationSubring.subtype).eval x =
      ((p.eval ⟨x, hx⟩ : v.valuationSubring) : F) := fun p => by
    rw [eval_map]
    exact eval₂_at_apply v.valuationSubring.subtype (⟨x, hx⟩ : v.valuationSubring)
  refine ⟨q_maps_into_valuation_subring.map v.valuationSubring.subtype, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map, coeff_characterization]
    split_ifs
    · exact hsub (h_ell_le_bound i)
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (q_maps_into_valuation_subring.coeff i).2
  · rw [hcoe, ← valuation_residue_field_properties.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, aeval_homogeneous_scaling_independence_valuation, h_lifts_degree, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine nonzero_residue_implies_val_eq_one v _ ?_
    rw [aeval_homogeneous_scaling_independence_valuation, ← derivative_map, h_lifts_degree, derivative_map, eval_map_algebraMap]
    exact hm1


end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
