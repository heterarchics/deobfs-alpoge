module
public import Proofs.specialization_transcendence
public import Proofs.twisted_derivation_descent

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.chart_compatible_derivations
open MvPolynomial

variable (S : number_field_setup) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

def derivation_condition_closure (Y : S.G.pointed_stalk_hom K) (D : Derivation S.E K₀ K₀) (δ : S.G.pointed_stalk_hom K₀) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D', S.derivation_component D' Y = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∑ a, lam a • S.derivation_component D δ a = 0


theorem derivation_dependence_iff_all_derivations {Y : S.G.pointed_stalk_hom K} {δ : S.G.pointed_stalk_hom K₀} : S.structure_equivalence_section_bundle_quotient Y δ ↔ ∀ D, derivation_condition_closure S Y D δ :=
  ⟨fun h D lam is_homogeneous_2 => h lam is_homogeneous_2 D, fun h lam is_homogeneous_2 D => h D lam is_homogeneous_2⟩

theorem extended_derivation_additive (D : Derivation S.E K₀ K₀) (A B : S.G.pointed_stalk_hom K₀) :
    S.derivation_component D (A + B) = S.derivation_component D A + S.derivation_component D B := by
  funext a
  simp only [number_field_setup.derivation_component, map_add, Pi.add_apply]

theorem derivation_negation (D : Derivation S.E K₀ K₀) (A : S.G.pointed_stalk_hom K₀) : S.derivation_component D (-A) = -S.derivation_component D A := by
  funext a
  simp only [number_field_setup.derivation_component, map_neg, Pi.neg_apply]

namespace derivation_condition_closure
variable {S} {Y : S.G.pointed_stalk_hom K} {D : Derivation S.E K₀ K₀}

theorem add {A B : S.G.pointed_stalk_hom K₀} (hA : derivation_condition_closure S Y D A) (hB : derivation_condition_closure S Y D B) : derivation_condition_closure S Y D (A + B) := by
  intro lam is_homogeneous_2
  rw [extended_derivation_additive]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA lam is_homogeneous_2, hB lam is_homogeneous_2, add_zero]

theorem neg_mem_2 {A : S.G.pointed_stalk_hom K₀} (hA : derivation_condition_closure S Y D A) : derivation_condition_closure S Y D (-A) := by
  intro lam is_homogeneous_2
  rw [derivation_negation]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hA lam is_homogeneous_2, neg_zero]

theorem sub_2 {A B : S.G.pointed_stalk_hom K₀} (hA : derivation_condition_closure S Y D A) (hB : derivation_condition_closure S Y D B) : derivation_condition_closure S Y D (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg_mem_2

theorem const (c : S.G.pointed_stalk_hom S.E) : derivation_condition_closure S Y D (S.const K₀ c) := by
  intro lam _
  simp [S.derivation_const_is_zero_transcendence_setup]

end derivation_condition_closure

theorem equiv_preserves_relation_chart_compatible_derivations {Y : S.G.pointed_stalk_hom K} {δ : S.G.pointed_stalk_hom K₀} (h : S.structure_equivalence_section_bundle_quotient Y δ) (f : K₀ ≃ₐ[S.E] K₀) :
    S.structure_equivalence_section_bundle_quotient Y (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) := by
  rw [derivation_dependence_iff_all_derivations] at h ⊢
  intro D lam is_homogeneous_2
  have frame_derivative_formula : ∀ a, S.derivation_component D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a =
      f (S.derivation_component (twisted_derivations.twist_derivation f D) δ a) := fun a => by
    simp only [number_field_setup.derivation_component]
    refine S.G.monic_preserved_under_field_map S.homogeneous _ a _ _ (fun t => ?_) δ
    simp [twisted_derivations.twist_derivation_apply]
  have h0 := h (twisted_derivations.twist_derivation f D) lam is_homogeneous_2
  calc ∑ a, lam a • S.derivation_component D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a
      = f (∑ a, lam a • S.derivation_component (twisted_derivations.twist_derivation f D) δ a) := by
        simp only [frame_derivative_formula, map_sum, map_smul]
    _ = 0 := by rw [h0, map_zero]

theorem const_fixed_by_equiv (f : K₀ ≃ₐ[S.E] K₀) (c : S.G.pointed_stalk_hom S.E) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (S.const K₀ c) = S.const K₀ c := by
  simp only [number_field_setup.const]
  rw [gluing_data_structure_derivation_height_main.group_structure_data.map_map_composition_hahn_series_coefficients_and_embeddings]
  have h : ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
      IsScalarTower.toAlgHom S.k S.E K₀ := AlgHom.ext fun t => f.commutes t
  rw [h]

theorem equiv_action_composition (f g : K₀ ≃ₐ[S.E] K₀) (P : S.G.pointed_stalk_hom K₀) :
    S.G.map S.homogeneous (((f.trans g : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P =
      S.G.map S.homogeneous ((g : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
        (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) := by
  rw [gluing_data_structure_derivation_height_main.group_structure_data.map_map_composition_hahn_series_coefficients_and_embeddings]
  rfl

theorem symm_then_equiv_is_id (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.pointed_stalk_hom K₀) :
    S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  rw [gluing_data_structure_derivation_height_main.group_structure_data.map_map_composition_hahn_series_coefficients_and_embeddings]
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)) (by simpa using gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)

theorem map_map_symm_eq_id (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.pointed_stalk_hom K₀) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  simpa using symm_then_equiv_is_id S f.symm P

end valuation_height_bounds_3.derivation_height_main.chart_compatible_derivations
