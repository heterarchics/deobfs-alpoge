module
public import Proofs.integral_valuation_decomposition
public import Proofs.adjoin_transfer_2
public import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation
open NumberField smooth_frame_approximation_height_bounds Dual adjoin_map_transfer

public theorem coefficient_decomposition_statement_integrality_criterion_valuation_2 : coefficient_decomposition_statement_integrality_criterion_valuation_3 := by
  intro hF L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m O hcov effective_transfer_hyp
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, homogeneous_poly_norm_bound_variety_ideal_tools⟩ := hF.error_term_basic_properties L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨L₁, hL₁, supported_by_k, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L (fun j => (m.coord j : K)) := ((hF.dual_module_height_product_formula_statement L K g).1 m).1
  have hab : (algebraMap L₁ dual_algebraic_closure_Q).comp a₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨K', _, _, _, hK'⟩ := (homogeneous_poly_norm_bound_variety_ideal_tools L₁ a₁ (algebraMap L₁ dual_algebraic_closure_Q) hab).1
  obtain ⟨ψ', h_psi_prop_2, diophantine_bound_2, hrange⟩ := (homogeneous_poly_norm_bound_variety_ideal_tools L₁ a₁ (algebraMap L₁ dual_algebraic_closure_Q) hab).2 K' hK'
  have h_not_mem_2 : c ∈ L₁ := supported_by_k (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have h_compact_support_2 : ψ' (algebraMap L₁ K' ⟨c, h_not_mem_2⟩) = algebraMap dual_algebraic_closure_Q F c := by
    rw [← RingHom.comp_apply, h_psi_prop_2.1]; rfl
  have h_psi_compat : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, diophantine_bound_2]
  have h_in_field_range : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S comap_membership z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap dual_algebraic_closure_Q F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, comap_membership, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ).exists_le_valuationSubring
  have psi_maps_into_b : ∀ y ∈ O, ψ y ∈ B := fun y hy => by
    have := hB.1 (show ψ y ∈ (O.toLocalSubring.map ψ).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨y, hy, rfl⟩)
    exact this
  have q_diagonal_mul_b : ∀ q : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q F q ∈ B := by
    intro q
    letI := a.toAlgebra
    have hq : IsIntegral L q := ((ring_hom_into_algebraic_closure_is_algebraic a).isAlgebraic q).isIntegral
    let φ : L →+* B := (ψ.comp (algebraMap L K)).codRestrict B fun l => psi_maps_into_b _ (effective_transfer_hyp l)
    have hφ : (algebraMap B F).comp φ = (algebraMap dual_algebraic_closure_Q F).comp (algebraMap L dual_algebraic_closure_Q) := by
      ext l; exact RingHom.congr_fun nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1 l
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq φ (algebraMap dual_algebraic_closure_Q F) hφ hq)
    rw [← hy]; exact y.2
  let O' : ValuationSubring K' := B.comap ψ'
  have h_comap_eq_3 : O'.comap (algebraMap K K') = O := by
    ext y
    show ψ' (algebraMap K K' y) ∈ B ↔ y ∈ O
    rw [h_psi_compat]
    exact ⟨fun h => valuation_subring_preimage ψ O B hB h, psi_maps_into_b y⟩
  have h_maps_into : ∀ l : L₁, algebraMap L₁ K' l ∈ O' := fun l => by
    show ψ' (algebraMap L₁ K' l) ∈ B
    rw [← RingHom.comp_apply, h_psi_prop_2.1]; exact q_diagonal_mul_b _
  have halg : Algebra.IsAlgebraic K K' := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) :=
      hK'.2.2 ▸ Subfield.mem_top z
    rw [← mem_algebraicClosure_iff]
    refine (Subfield.closure_le (t := (algebraicClosure K K').toSubfield)).2 ?_ hz
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · show algebraMap L₁ K' l ∈ algebraicClosure K K'
      rw [mem_algebraicClosure_iff]
      have h_lift_mem_span : (letI := a.toAlgebra; IsAlgebraic L (l : dual_algebraic_closure_Q)) := (ring_hom_into_algebraic_closure_is_algebraic a).isAlgebraic _
      obtain ⟨p, hp0, hp⟩ := h_lift_mem_span
      have h1 : p.eval₂ a₁ l = 0 := (algebraMap L₁ dual_algebraic_closure_Q).injective (by
        rw [Polynomial.hom_eval₂, hab, map_zero]; exact hp)
      refine ⟨p.map (algebraMap L K), (Polynomial.map_ne_zero_iff (algebraMap L K).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hK'.1, ← Polynomial.hom_eval₂, h1, map_zero]
    · exact (algebraicClosure K K').algebraMap_mem k
  obtain ⟨S, comap_membership, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_in_field_range S comap_membership z hz)
    exact ⟨y, hSB _ hz, rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S comap_membership
  choose A' hA' h_choice_9 using fun j => hpre _ (hmem j).1
  choose f' hf' h_preimage_bound using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨L₁, K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a₁, O', ⟨c, h_not_mem_2⟩,
    n, A', f', hK', halg, h_comap_eq_3, h_maps_into, fun h => hc0 (congrArg Subtype.val h), fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hF.dual_wronskian_transfer_dual_height_bound_instances L₁ K' dual_algebraic_closure_Q F (algebraMap L₁ dual_algebraic_closure_Q) ψ' g (n + 1)
    (Fin.cons (algebraMap L₁ K' ⟨c, h_not_mem_2⟩ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_psi_prop_2.1).2 (ring_hom_into_algebraic_closure_is_algebraic _)
    ⟨_, linear_independence_preservation_adjoin_map_transfer hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [eval_2, neg_smul, neg_neg] at hsum
    rw [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, h_compact_support_2, h_psi_compat, h_choice_9]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => h_psi_compat _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (h_preimage_bound j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [eval_2, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation
