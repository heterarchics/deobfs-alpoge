module
public import Proofs.valuation_subring_residue

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open _root_.bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal

namespace valuation_subring_residue_algebraic_independence
variable [Algebra dual_algebraic_closure_Q ℂ] {s : ultrametric_data} {w : Valuation ℂ ℝ≥0} {J : Type} {T : J → ℂ}

theorem evaluation_on_constants (hG : valuation_formula_valuation_extension_main_theorems s w T) (c : dual_algebraic_closure_Q) : w (algebraMap dual_algebraic_closure_Q ℂ c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem valuation_of_eval2 (hG : valuation_formula_valuation_extension_main_theorems s w T) (K : intermediate_field_Q_abelian_variety_classification) (P : MvPolynomial J K) :
    w (MvPolynomial.eval₂ (lift_to_extended_index K) T P) = P.support.sup fun d => w (lift_to_extended_index K (P.coeff d)) := by
  classical
  have h := hG (P.map (algebraMap K dual_algebraic_closure_Q))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
  refine h.trans ?_
  rw [MvPolynomial.support_map_of_injective _ (algebraMap K dual_algebraic_closure_Q).injective]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_map, ← evaluation_on_constants hG]
  rfl

theorem valuation_surjection_onto_coefficients (hG : valuation_formula_valuation_extension_main_theorems s w T) {K : intermediate_field_Q_abelian_variety_classification} {E : Subfield ℂ}
    (hE : E = Subfield.closure (Set.range (lift_to_extended_index K) ∪ Set.range T)) {z : ℂ} (hz : z ∈ E) :
    ∃ c : K, w z = w (lift_to_extended_index K c) := by
  classical
  let _ : Algebra K ℂ := (lift_to_extended_index K).toAlgebra
  have key : ∀ P : MvPolynomial J K, ∃ c : K, w (MvPolynomial.aeval T P) = w (lift_to_extended_index K c) := fun P => by
    have h : w (MvPolynomial.aeval T P) = P.support.sup fun d => w (lift_to_extended_index K (P.coeff d)) :=
      valuation_of_eval2 hG K P
    rcases P.support.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, by rw [h, h0]; simp⟩
    · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h0 fun d => w (lift_to_extended_index K (P.coeff d))
      exact ⟨P.coeff d, h.trans hd⟩
  have hz' : z ∈ IntermediateField.adjoin K (Set.range T) := by
    rw [hE] at hz
    exact hz
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  obtain ⟨a, ha⟩ := key P
  obtain ⟨b, hb⟩ := key Q
  exact ⟨a / b, by simp only [map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

omit [Algebra dual_algebraic_closure_Q ℂ] in
theorem algebraic_descends_along_ring_hom {Ω A B : Type} [Field Ω] [Field A] [Field B] [Algebra A B] (j : B →+* Ω)
    {E : Subfield Ω} (hE : E ≤ (j.comp (algebraMap A B)).fieldRange) {y : B} (hy : IsAlgebraic E (j y)) :
    IsAlgebraic A y := by
  let _ : Algebra E (j.comp (algebraMap A B)).fieldRange := (Subfield.inclusion hE).toAlgebra
  have _ : IsScalarTower E (j.comp (algebraMap A B)).fieldRange Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hS : IsAlgebraic (j.comp (algebraMap A B)).fieldRange (j y) :=
    hy.extendScalars (Subfield.inclusion hE).injective
  exact hS.of_ringHom_of_comp_eq (j.comp (algebraMap A B)).rangeRestrictField j
    (RingHom.rangeRestrictField_bijective _).2 j.injective (RingHom.ext fun _ => rfl)

end valuation_subring_residue_algebraic_independence

open valuation_subring_residue_algebraic_independence in
public theorem main_implication_chain_valuation_extension_main_theorems_3 : verification_structure_A → valuation_algebraic_independence_characterization → valuation_comap_generator_property := by
  intro k _ _ K _ J _ s w T E M hG hE h_e_le_m hM F _ _ g x ζ hx hζ h_extra_hypothesis_9
  have h_valuation_bound_24 : ∀ c : K, ζ (algebraMap K F c) = lift_to_extended_index K c := fun c => RingHom.congr_fun hζ c
  constructor
  · intro y
    obtain ⟨c, h_ce_upper, hc⟩ := (hM (ζ y) (h_extra_hypothesis_9 y)).2.1
    obtain ⟨a, ha⟩ := valuation_surjection_onto_coefficients hG hE h_ce_upper
    exact ⟨a, by rw [Valuation.comap_apply, Valuation.comap_apply, hc, ha, h_valuation_bound_24]⟩
  let ζ' : F →+* M := ζ.codRestrict M h_extra_hypothesis_9
  let _ : Algebra F M := ζ'.toAlgebra
  let _ : Algebra K M := (ζ'.comp (algebraMap K F)).toAlgebra
  have _ : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hKM : ∀ c : K, (algebraMap K M c : ℂ) = lift_to_extended_index K c := h_valuation_bound_24
  have h_30 : ∀ j, T j ∈ E := fun j => hE ▸ Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
  let TM : J → M := fun j => ⟨T j, h_e_le_m (h_30 j)⟩
  have h_comap_aeval : ∀ P : MvPolynomial J K, w.comap M.subtype (MvPolynomial.aeval TM P) =
      P.support.sup fun d => w.comap M.subtype (algebraMap K M (P.coeff d)) := fun P => by
    have hsub : M.subtype.comp (algebraMap K M) = lift_to_extended_index K := RingHom.ext hKM
    rw [Valuation.comap_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hsub]
    exact (valuation_of_eval2 hG K P).trans (Finset.sup_congr rfl fun d _ => congrArg w (hKM (P.coeff d)).symm)
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range TM)) M := by
    refine ⟨fun y => algebraic_descends_along_ring_hom M.subtype ?_ (hM y y.2).1⟩
    rw [hE, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact RingHom.mem_fieldRange.2 ⟨algebraMap K _ c, hKM c⟩
    · exact RingHom.mem_fieldRange.2 ⟨⟨TM j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩, rfl⟩
  have hN : Algebra.trdeg K M ≤ Cardinal.mk J := by
    have _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range TM)) M :=
      IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range TM)).trans Cardinal.mk_range_le
  have hF : Algebra.trdeg K F = g := by
    have hB : IsTranscendenceBasis K x := by
      refine hx.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
      have _ := hx.2
      infer_instance
    rw [← hB.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  obtain ⟨T', hind, height_one_integral_cond⟩ := transcendence_degree_witness (w.comap M.subtype) TM h_comap_aeval hN hF
  exact ⟨T', ((k.dual_frame_determinant_characterization_dual_height_bound_instances K F g x).2.2 hx).2.1 T' hind, height_one_integral_cond⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
