module
public import Proofs.dual_valuation_props
public import Proofs.alg_indep_monomial
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

open NumberField IsDedekindDomain smooth_frame_approximation_height_bounds IntermediateField

namespace adjoin_map_transfer

section number_field_compositum

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
  {b : L →+* L'} {g : ℕ} {x : Fin g → K}

theorem adjoin_range_union_mem (hK : commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) {c : K}
    (hc : c ∈ adjoin L (Set.range x)) : algebraMap K K' c ∈ adjoin L' (Set.range (algebraMap K K' ∘ x)) := by
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap L' K').comp b).toAlgebra
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let alg_hom_3 : K →ₐ[L] K' := { algebraMap K K' with commutes' := fun l => RingHom.congr_fun hK.1 l }
  have h1 : alg_hom_3 c ∈ (adjoin L (Set.range x)).map alg_hom_3 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (alg_hom_3 '' Set.range x) ≤ (adjoin L' (Set.range (algebraMap K K' ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
  exact h2 h1

theorem finite_dimensional_adjoin_transfer (hK : commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin L' (Set.range (algebraMap K K' ∘ x))) K' := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin L' (Set.range (algebraMap K K' ∘ x))
  let e := Module.finBasis K₀ K
  let f : K₀ →+* M := ((algebraMap K K').comp (algebraMap K₀ K)).codRestrict M fun c => adjoin_range_union_mem hK c.2
  have hint : ∀ i, IsIntegral M (algebraMap K K' (e i)) := fun i =>
    IsIntegral.map_of_comp_eq f (algebraMap K K') (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (e i))
  let N := adjoin M (Set.range (algebraMap K K' ∘ e))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap L' K' q, M.algebraMap_mem q⟩
    · rw [← e.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (e.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem linear_independence_preservation_adjoin_map_transfer (hK : commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x) :
    dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L' (algebraMap K K' ∘ x) := by
  letI : Algebra L L' := b.toAlgebra
  exact ⟨formally_smooth_valuation_extension.algebraic_independence_preserved_instance L K L' K' x hK hx.1, finite_dimensional_adjoin_transfer hK hx.2⟩

end number_field_compositum

theorem ring_hom_into_algebraic_closure_is_algebraic {L : Type} [Field L] [NumberField L] (a : L →+* dual_algebraic_closure_Q) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L dual_algebraic_closure_Q) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ dual_algebraic_closure_Q) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

theorem valuation_subring_preimage {K' F : Type} [Field K'] [Field F] (ψ : K' →+* F) (O : ValuationSubring K')
    (B : ValuationSubring F) (hB : O.toLocalSubring.map ψ ≤ B.toLocalSubring) {y : K'} (hy : ψ y ∈ B) : y ∈ O := by
  by_contra h_key_input
  have hy0 : y ≠ 0 := fun h => h_key_input (h ▸ O.zero_mem)
  have hinv : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left h_key_input
  obtain ⟨hle, hloc⟩ := hB
  have h_z_in_analytic : ψ y⁻¹ ∈ (O.toLocalSubring.map ψ).toSubring := by
    rw [LocalSubring.map_toSubring]
    exact ⟨y⁻¹, hinv, rfl⟩
  let z : (O.toLocalSubring.map ψ).toSubring := ⟨ψ y⁻¹, h_z_in_analytic⟩
  have hunit : IsUnit (Subring.inclusion hle z) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ψ y, hy⟩, Subtype.ext ?_⟩
    change ψ y⁻¹ * ψ y = 1
    rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
  haveI := hloc
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (isUnit_of_map_unit (Subring.inclusion hle) z hunit)
  obtain ⟨o, ho, h_mem_map_2⟩ := Subring.mem_map.1 (show (w : F) ∈ O.toLocalSubring.toSubring.map ψ from w.2)
  have h1 : ψ (y⁻¹ * o) = ψ 1 := by
    rw [map_mul, h_mem_map_2, map_one]
    exact congrArg Subtype.val hw
  have h2 := ψ.injective h1
  rw [inv_mul_eq_one₀ hy0] at h2
  exact h_key_input (h2 ▸ ho)

end adjoin_map_transfer

open adjoin_map_transfer in
public theorem dual_main_theorem_dual_space_heights_7 : dual_prop_five_hypotheses_conjunction := by
  intro _ adjoin_le_sup a_jl_decomposition sl_condition frobenius_twist_evaluation L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, homogeneous_poly_norm_bound_variety_ideal_tools⟩ := frobenius_twist_evaluation L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨L₁, hL₁, supported_by_k, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L (fun j => (m.coord j : K)) := ((a_jl_decomposition L K g).1 m).1
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hK' => ?_⟩
  obtain ⟨a', ha'⟩ := (sl_condition L₁ (algebraMap L₁ dual_algebraic_closure_Q)).2.2.2 L' b
  have hab : a'.comp (b.comp a₁) = a := by rw [← RingHom.comp_assoc, ha']; rfl
  obtain ⟨ψ', h_psi_prop_2, diophantine_bound_2, hrange⟩ := (homogeneous_poly_norm_bound_variety_ideal_tools L' (b.comp a₁) a' hab).2 K' hK'
  have h_not_mem_2 : c ∈ L₁ := supported_by_k (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hc' : a' (b ⟨c, h_not_mem_2⟩) = c := RingHom.congr_fun ha' ⟨c, h_not_mem_2⟩
  have h_compact_support_2 : ψ' (algebraMap L' K' (b ⟨c, h_not_mem_2⟩)) = algebraMap dual_algebraic_closure_Q F c := by
    rw [← RingHom.comp_apply, h_psi_prop_2.1, RingHom.comp_apply, hc']
  have h_psi_compat : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, diophantine_bound_2]
  have h_in_field_range : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S comap_membership z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap dual_algebraic_closure_Q F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, comap_membership, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨b ⟨q, hq⟩, RingHom.congr_fun ha' ⟨q, hq⟩⟩, rfl⟩
  refine ⟨b ⟨c, h_not_mem_2⟩, fun O' h_comap_bound _ => ?_, (map_ne_zero b).2 fun h => hc0 (congrArg Subtype.val h)⟩
  let CompatibleResidueMapClass : ValuationSubring K' := { O'.toSubring with mem_or_inv_mem' := h_comap_bound.1 }
  obtain ⟨B, hB⟩ := (CompatibleResidueMapClass.toLocalSubring.map ψ').exists_le_valuationSubring
  obtain ⟨S, comap_membership, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_in_field_range S comap_membership z hz)
    exact ⟨y, valuation_subring_preimage ψ' CompatibleResidueMapClass B hB (hSB _ hz), rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S comap_membership
  choose A' hA' h_choice_9 using fun j => hpre _ (hmem j).1
  choose f' hf' h_preimage_bound using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨n, A', f', fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((adjoin_le_sup L' K' dual_algebraic_closure_Q F a' ψ' g (n + 1)
    (Fin.cons (algebraMap L' K' (b ⟨c, h_not_mem_2⟩) * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_psi_prop_2.1).2 (ring_hom_into_algebraic_closure_is_algebraic a')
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

end bounded_height_framework_2.gaussian_theta_transformations.Dual
