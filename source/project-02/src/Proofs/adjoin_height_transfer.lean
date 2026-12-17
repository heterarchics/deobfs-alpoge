import Proofs.algebraic_transitivity_height

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height
open bounded_height_framework.schneider_transcendence_height.finite_place_height_valuation bounded_height_framework.schneider_transcendence_height.valuation_height_transcendence

namespace bounded_height_framework.height_valuation_transfer

theorem algebraic_independent_adjoin_is_algebraic_height_valuation_transfer {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (E : IntermediateField L K)
    (τ : Fin p → E) (hE : has_transcendence_basis L E p) (hτ : AlgebraicIndependent L fun a => (τ a : K)) (a : E) :
    IsAlgebraic (IntermediateField.adjoin L (Set.range fun a => (τ a : K))) (a : K) := by
  obtain ⟨s, hs⟩ := hE
  have e_le_tau_pow : AlgebraicIndependent L τ := AlgebraicIndependent.of_comp E.val hτ
  have hb : IsTranscendenceBasis L τ :=
    e_le_tau_pow.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have halg := hb.isAlgebraic_field.isAlgebraic a
  set B := IntermediateField.adjoin L (Set.range fun a => (τ a : K))
  have hmem : ∀ x : IntermediateField.adjoin L (Set.range τ), ((x : E) : K) ∈ B := fun x => by
    have h1 := (IntermediateField.map_mem_map (S := IntermediateField.adjoin L (Set.range τ)) (f := E.val)).2 x.2
    rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  let φ : IntermediateField.adjoin L (Set.range τ) →+* B :=
    (E.val.toRingHom.comp (algebraMap _ E)).codRestrict B hmem
  exact halg.ringHom_of_comp_eq φ E.val.toRingHom φ.injective (by ext; rfl)

theorem adjoin_transfer_implies_height_bound : valuation_aeval_commutes → height_bound_over_extension := by
  classical
  intro h_range_membership L K _ _ _ _ X Δ p m E τ f T₀ hE last_component_3
  set h_pre : Fin p → K := fun a => (τ a : K) with h_quaternion_member
  set exponential_growth_bound_height_bound_thue_siegel : Fin (p + 1) → K := fun i => (f i : K) with hfK
  have h_fl_result : Δ.repackage_diophantine_tuple.delta_solution_property m h_pre exponential_growth_bound_height_bound_thue_siegel := last_component_3
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have upper_bound_expression := schneider_transcendence_height.namespace_schneider_transcendence_height schneider_transcendence_height.valuation_wronskian_bound_main_schneider_transcendence_height schneider_transcendence_height.wronskian_linear_map_proof
  have h_upper_bound_3 := schneider_transcendence_height.trivial_implication_chain_holds schneider_transcendence_height.ax_finite_valuation_cover_proved schneider_transcendence_height.main_result_212 upper_bound_expression
  obtain ⟨hτ, -, -⟩ := upper_bound_expression L K X Δ.repackage_diophantine_tuple p m h_pre exponential_growth_bound_height_bound_thue_siegel h_fl_result
  obtain ⟨D, r', u, G, product_triple_construction, S, C₁, hD, hu, h_min_spec, h_intro_121⟩ := h_upper_bound_3 L K X Δ.repackage_diophantine_tuple p m h_pre exponential_growth_bound_height_bound_thue_siegel h_fl_result
  obtain ⟨rational_in_zmultiples_implies_zero, hg⟩ := delta_implies_algebraic_independence Δ.repackage_diophantine_tuple h_fl_result
  have hsub : IntermediateField.adjoin L (Set.range h_pre ∪ Set.range exponential_growth_bound_height_bound_thue_siegel) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  let T₁ : Finset K := Finset.univ.image exponential_growth_bound_height_bound_thue_siegel ∪ T₀.image (fun a : E => (a : K)) ∪ product_triple_construction
  obtain ⟨A₁, hA₁⟩ := h_range_membership L K (Set.range h_pre) T₁
  obtain ⟨A₂, hA₂⟩ := h_range_membership L K (Set.range h_pre ∪ Set.range exponential_growth_bound_height_bound_thue_siegel) product_triple_construction
  set kf : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((A₁ ∪ A₂ ∪ S : Finset L) : Set L) with hkf
  haveI : CharZero kf := charZero_of_injective_algebraMap (algebraMap ℚ kf).injective
  have hk : (⊤ : IntermediateField ℚ kf).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset _))
  have subset_adjoin_kf : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ kf := fun a ha => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 ha)
  have hrange : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ Set.range (algebraMap kf L) := fun a ha => ⟨⟨a, subset_adjoin_kf a ha⟩, rfl⟩
  have range_membership := hA₁ kf fun a ha => hrange a (by simp [ha])
  have h_range_2 := hA₂ kf fun a ha => hrange a (by simp [ha])
  obtain ⟨r, t, ht⟩ := schneider_transcendence_height.transcendence_basis_valuation_composition.exists_transcendence_basis_of_fg hk
  have hinj : Function.Injective (algebraMap kf L) := (algebraMap kf L).injective
  have forall_omega : ∀ a : E, IsAlgebraic (IntermediateField.adjoin L (Set.range h_pre)) (a : K) :=
    algebraic_independent_adjoin_is_algebraic_height_valuation_transfer E τ hE hτ
  have h_subset_3 : ∀ a ∈ T₁, a ∈ E := by
    intro a ha
    simp only [T₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨b, -, rfl⟩) | ha
    · exact (f i).2
    · exact b.2
    · exact hsub (h_min_spec a ha)
  have h_adjoin_algebraic : ∀ a ∈ T₁, IsAlgebraic (IntermediateField.adjoin kf (Set.range h_pre)) a := fun a ha =>
    (range_membership a ha).2 (forall_omega ⟨a, h_subset_3 a ha⟩)
  let D' : Fin p → Derivation kf K K := fun a => (D a).restrictScalars kf
  let S' : Finset kf := S.subtype (· ∈ kf)
  let union_finset : Finset K := T₀.image (fun a : E => (a : K)) ∪ product_triple_construction
  have h_subset_t1 : union_finset ⊆ T₁ := by
    intro a ha
    simp only [union_finset, T₁, Finset.mem_union] at ha ⊢
    tauto
  obtain ⟨G₀', h_height_bound_25, deriv_bound_2, hFH⟩ := height_bound_with_derivations_main kf K p m r r' h_pre exponential_growth_bound_height_bound_thue_siegel t D' u S' union_finset hk ht
    (hτ.restrictScalars hinj) rational_in_zmultiples_implies_zero (hg.restrictScalars hinj)
    (fun i => h_adjoin_algebraic _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun a i => hD a i)
    (fun b => ⟨(hu b).1, fun i => (h_range_2 _ ((hu b).2 i)).1 (h_min_spec _ ((hu b).2 i))⟩)
    (fun a ha => h_adjoin_algebraic a (h_subset_t1 ha))
  have h_det_bound_7 : IntermediateField.adjoin kf (Set.range h_pre ∪ Set.range exponential_growth_bound_height_bound_thue_siegel) ≤ E.restrictScalars kf := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  have h_subset_4 : ∀ a ∈ G₀', a ∈ E := fun a ha =>
    (deriv_bound_2 a ha).elim (fun h => h_subset_3 a (h_subset_t1 h)) fun h => h_det_bound_7 h
  refine ⟨r, fun i => (t i : L), G, G₀'.subtype (· ∈ E), ht.1.map' (f := kf.val) Subtype.val_injective,
    fun a ha => Finset.mem_subtype.2 (h_height_bound_25 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))),
    fun d => ?_⟩
  obtain ⟨C, hC⟩ := hFH C₁ d
  refine ⟨C, fun F _ _ z T hd h_frobenius_defect_eq h_cover_20 hq cone_satisfaction a ha => ?_⟩
  have hz : ∀ a ∈ G₀', a ∈ z.A := fun a ha => h_cover_20 ⟨a, h_subset_4 a ha⟩ (Finset.mem_subtype.2 ha)
  have hB : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have h_finite_support_7 : ∑ c ∈ S', logHeight₁ (z.val (algebraMap kf K c)) =
      ∑ c ∈ S, logHeight₁ (z.val (algebraMap L K c)) :=
    Finset.sum_subtype_of_mem (fun c => logHeight₁ (z.val (algebraMap L K c))) fun c hc => subset_adjoin_kf c (by simp [hc])
  obtain ⟨a', b', hab⟩ := h_intro_121 F z T h_frobenius_defect_eq (fun a ha => hz a (h_height_bound_25 (Finset.mem_union_right _ ha))) cone_satisfaction
  exact hC F z _ hd hB hz hq ⟨a', b', by rw [h_finite_support_7]; exact hab⟩ a (Finset.mem_subtype.1 ha)

end bounded_height_framework.height_valuation_transfer
