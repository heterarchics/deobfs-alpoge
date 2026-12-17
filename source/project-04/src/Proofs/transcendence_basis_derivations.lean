import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_is_equivalence

variable {n : ℕ}

theorem transcendence_basis_is_transcendence_basis_of_bot {F : Type} [Field F] [CharZero F] {T : Fin n → F}
    (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis (⊥ : IntermediateField ℚ F) T := by
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ F) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT

theorem differentiation_commutes_with_ring_hom (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (X Y : transcendence_cone_data n) (ι : X.K →+* Y.K)
    (h : ι ∘ X.τ = Y.τ) (j : Fin n) (a : X.K) : ι (X.D j a) = Y.D j (ι a) := by
  let _ : Algebra X.K Y.K := ι.toAlgebra
  have : IsScalarTower ℚ X.K Y.K := IsScalarTower.of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra, map_ratCast]
  let d₁ : Derivation ℚ X.K Y.K := (Algebra.linearMap X.K Y.K).compDer (X.D j)
  let d₂ : Derivation ℚ X.K Y.K := (Y.D j).compAlgebraMap X.K
  have hd₁ : ∀ x, d₁ x = ι (X.D j x) := fun x => rfl
  have hd₂ : ∀ x, d₂ x = Y.D j (ι x) := fun x => rfl
  have key := ext X.K ⊥ Y.K (Fin n) X.τ (transcendence_basis_is_transcendence_basis_of_bot X.basis) (d₁ - d₂) ?_ ?_
  · have h' := congrArg (fun d : Derivation ℚ X.K Y.K => d a) key
    simp only [Derivation.sub_apply, hd₁, hd₂, Derivation.zero_apply] at h'
    exact sub_eq_zero.mp h'
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    rw [Derivation.map_algebraMap]
  · intro i
    have hi : ι (X.τ i) = Y.τ i := congrFun h i
    rw [Derivation.sub_apply, hd₁, hd₂, hi, X.dual, Y.dual]
    split_ifs <;> simp

theorem derivation_basis_map_compat (X Y : transcendence_cone_data n) (ι : X.K →+* Y.K)
    (hD : ∀ j a, ι (X.D j a) = Y.D j (ι a)) (u : Fin n → X.K) :
    ι (multiplicity_limsup X.D u) = multiplicity_limsup Y.D (ι ∘ u) := by
  unfold multiplicity_limsup
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [RingHom.mapMatrix_apply, map_div₀, hD]

theorem valuation_preserved_under_cone_morphism (X Y : transcendence_cone_data n) (ι : X.K →+* Y.K) (h : ι ∘ X.τ = Y.τ) (s : ℕ) (a : X.K) :
    bounded_dependence_with_constant s Y.τ (ι a) ↔ bounded_dependence_with_constant s X.τ a := by
  have hf : (fun o : Option (Fin n) => o.elim (ι a) Y.τ) = ι ∘ fun o => o.elim a X.τ := by
    funext o
    cases o with
    | none => rfl
    | some l => exact (congrFun h l).symm
  have fatou_component : ∀ H : MvPolynomial (Option (Fin n)) ℤ,
      aeval (fun o : Option (Fin n) => o.elim (ι a) Y.τ) H =
        ι (aeval (fun o : Option (Fin n) => o.elim a X.τ) H) := by
    intro H
    rw [hf, MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (ι.comp (algebraMap ℤ X.K)) (algebraMap ℤ Y.K)]
    rfl
  unfold bounded_dependence_with_constant bounded_algebraic_dependence
  simp only [fatou_component, map_eq_zero_iff ι ι.injective]

theorem valuation_subring_comap_exists_cone_morphism_valuation_basis (X Y : transcendence_cone_data n) (ι : X.K →+* Y.K) (O : ValuationSubring X.K) :
    ∃ O' : ValuationSubring Y.K, O'.comap ι = O := by
  obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.map ι O.toLocalSubring)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hV
  have height_invariance_under_field_embedding : ∀ z, z ∈ O → ι z ∈ (LocalSubring.map ι O.toLocalSubring).toSubring := by
    intro z hz
    rw [LocalSubring.map_toSubring]
    exact ⟨z, hz, rfl⟩
  refine ⟨V, le_antisymm ?_ fun z hz => ValuationSubring.mem_comap.2 (hle (height_invariance_under_field_embedding z hz))⟩
  intro x hx
  rw [ValuationSubring.mem_comap] at hx
  by_contra h_x_ne_zero
  have hx0 : x ≠ 0 := fun h => h_x_ne_zero (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_x_ne_zero
  have h_coord_eq : ι x ≠ 0 := (map_ne_zero ι).2 hx0
  have hunit : IsUnit (Subring.inclusion hle ⟨ι x⁻¹, height_invariance_under_field_embedding _ hinv⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ι x, hx⟩, ?_⟩
    apply Subtype.ext
    show ι x⁻¹ * ι x = 1
    rw [map_inv₀, inv_mul_cancel₀ h_coord_eq]
  have hu := isUnit_of_map_unit (Subring.inclusion hle) _ hunit
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hb' : (b : Y.K) = ι x := by
    have h1 := congrArg Subtype.val hb
    change ι x⁻¹ * (b : Y.K) = 1 at h1
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀, inv_inv]
  have main_result_assembled_ultrametric_germ_davenport : (b : Y.K) ∈ Subring.map ι O.toLocalSubring.toSubring := by
    rw [← LocalSubring.map_toSubring]
    exact b.2
  obtain ⟨z, hz, hzb⟩ := main_result_assembled_ultrametric_germ_davenport
  exact h_x_ne_zero (ι.injective (hzb.trans hb') ▸ hz)

theorem exists_wronskian_pair_injective (dual : derivation_logarithmic_matrix.existence_dual_derivations) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    {F : Type} [Field F] [CharZero F] (τ : Fin n → F) (hb : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) F (Derivation ℚ F F), dual_derivations_lift_preservation_main_theorems D τ := by
  obtain ⟨D', -, h_matrix_identity_2⟩ := dual F ⊥ (Fin n) τ (transcendence_basis_is_transcendence_basis_of_bot hb)
  have h_deformation : ∀ d : Derivation ℚ F F, d = ∑ i, d (τ i) • D' i := by
    intro d
    have h := ext F ⊥ F (Fin n) τ (transcendence_basis_is_transcendence_basis_of_bot hb) (d - ∑ i, d (τ i) • D' i) ?_ ?_
    · exact sub_eq_zero.mp h
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      rw [Derivation.sub_apply, Derivation.map_algebraMap, Derivation.map_algebraMap, sub_zero]
    · intro i
      simp [Derivation.smul_apply, h_matrix_identity_2]
  have hli : LinearIndependent F D' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h' := congrArg (fun d : Derivation ℚ F F => d (τ j)) hg
    simpa [Derivation.smul_apply, h_matrix_identity_2] using h'
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span F (Set.range D') := by
    intro d _
    rw [h_deformation d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli homogeneous_submodule_as_span, fun i j => ?_⟩
  rw [Basis.coe_mk]
  exact h_matrix_identity_2 i j

theorem intermediate_field_containing_tau_is_finitely_generated (Y : transcendence_cone_data n) (K : IntermediateField ℚ Y.K) (hK : ∀ l, Y.τ l ∈ K) : K.FG := by
  let F₀ := IntermediateField.adjoin ℚ (Set.range Y.τ)
  have f0_le_k : F₀ ≤ K := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hK)
  have : Algebra.EssFiniteType ℚ Y.K := IntermediateField.fg_top_iff.1 Y.fg
  have : Algebra.EssFiniteType F₀ Y.K := Algebra.EssFiniteType.of_comp ℚ F₀ Y.K
  have : Algebra.IsAlgebraic F₀ Y.K := Y.basis.isAlgebraic_field
  have : Module.Finite F₀ Y.K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨t, ht⟩ := IntermediateField.fg_of_noetherian (IntermediateField.extendScalars f0_le_k)
  have contrapositive_vanishing_witt_vector : K = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ ↑t) := by
    rw [← IntermediateField.adjoin_adjoin_left, ht, IntermediateField.extendScalars_restrictScalars]
  rw [contrapositive_vanishing_witt_vector]
  exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range _).union t.finite_toSet)

theorem exists_cone_object_with_range_K (dual : derivation_logarithmic_matrix.existence_dual_derivations) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (Y : transcendence_cone_data n)
    (K : IntermediateField ℚ Y.K) (hK : ∀ l, Y.τ l ∈ K) :
    ∃ (X : transcendence_cone_data n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K := by
  let τ' : Fin n → K := fun l => ⟨Y.τ l, hK l⟩
  have hb : IsTranscendenceBasis ℚ τ' :=
    IsTranscendenceBasis.of_comp K.val Subtype.val_injective Y.basis
  obtain ⟨D, hD⟩ := exists_wronskian_pair_injective dual ext τ' hb
  have hfg : (⊤ : IntermediateField ℚ K).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (intermediate_field_containing_tau_is_finitely_generated Y K hK))
  exact ⟨{ K := K, τ := τ', D := D, basis := hb, dual := hD, fg := hfg }, algebraMap K Y.K, rfl,
    Subtype.range_coe⟩

end cone_is_equivalence

theorem cone_is_equivalence : cone_implication_chain_1 := by
  intro dual ext n Y
  refine ⟨fun X ι h => ?_, fun K hK => cone_is_equivalence.exists_cone_object_with_range_K dual ext Y K hK⟩
  have hD := cone_is_equivalence.differentiation_commutes_with_ring_hom ext X Y ι h
  exact ⟨hD, cone_is_equivalence.derivation_basis_map_compat X Y ι hD, cone_is_equivalence.valuation_preserved_under_cone_morphism X Y ι h,
    cone_is_equivalence.valuation_subring_comap_exists_cone_morphism_valuation_basis X Y ι⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
