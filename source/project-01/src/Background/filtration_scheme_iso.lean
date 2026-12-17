import Mathlib
import Background.ideal_sheaf_lifting
import Background.filtration_nontrivial_index
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace blowup_sequence

variable {X Y : Scheme.{u}}

private theorem le_of_center_equiv (s : blowup_sequence X) (t : blowup_sequence Y)
    (hlen : s.length = t.length)
    (posDef_trivial_identity : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.filtration_first_nontrivial_index a ≤ t.filtration_first_nontrivial_index a := by
  refine s.filtration_first_nontrivial_min (t.filtration_first_nontrivial_ge a) ?_
  rcases Nat.lt_or_ge (t.filtration_first_nontrivial_index a) s.length with h | h
  · refine Or.inl ?_
    have hlt : t.filtration_first_nontrivial_index a < t.length := by rw [← hlen]; exact h
    rcases t.filtration_first_nontrivial_property a with hd | hd
    · intro hc
      exact hd ((posDef_trivial_identity _ h).1 hc)
    · exact absurd hd (not_le.mpr hlt)
  · exact Or.inr h

theorem eq_of_center_equiv_filtration_transition_isomorphism_2 (s : blowup_sequence X) (t : blowup_sequence Y)
    (hlen : s.length = t.length)
    (posDef_trivial_identity : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.filtration_first_nontrivial_index a = t.filtration_first_nontrivial_index a := by
  refine le_antisymm (le_of_center_equiv s t hlen posDef_trivial_identity a) ?_
  refine le_of_center_equiv t s hlen.symm ?_ a
  intro i hi
  have hi' : i < s.length := by rw [hlen]; exact hi
  exact (posDef_trivial_identity i hi').symm

theorem eq_of_center_equiv_filtration_transition_isomorphism_3 (s : blowup_sequence X) (t : blowup_sequence Y)
    (hlen : s.length = t.length)
    (posDef_trivial_identity : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.filtration_iterated_first_nontrivial = t.filtration_iterated_first_nontrivial := by
  funext j
  induction j with
  | zero =>
      rw [boundary_zero_eq_lower, boundary_zero_eq_lower]
      exact eq_of_center_equiv_filtration_transition_isomorphism_2 s t hlen posDef_trivial_identity 0
  | succ j ih =>
      rw [boundary_succ_eq_upper_succ, boundary_succ_eq_upper_succ, ih]
      exact eq_of_center_equiv_filtration_transition_isomorphism_2 s t hlen posDef_trivial_identity _

private theorem le_of_eq_2_x (s : blowup_sequence X) (t : blowup_sequence Y)
    (hlen : s.length = t.length) (h_frobenius_prop_2 : s.filtration_iterated_first_nontrivial = t.filtration_iterated_first_nontrivial) :
    s.first_boundary_ge_length ≤ t.first_boundary_ge_length := by
  by_contra hc
  push Not at hc
  have h1 : s.filtration_iterated_first_nontrivial t.first_boundary_ge_length < s.length := s.boundary_below_length_before_critical hc
  have h2 : t.length ≤ t.filtration_iterated_first_nontrivial t.first_boundary_ge_length := t.first_boundary_ge_length_prop
  rw [← h_frobenius_prop_2, ← hlen] at h2
  exact absurd h2 (not_le.mpr h1)

theorem eq_of_center_equiv_filtration_transition_isomorphism_4 (s : blowup_sequence X) (t : blowup_sequence Y)
    (hlen : s.length = t.length)
    (posDef_trivial_identity : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.first_boundary_ge_length = t.first_boundary_ge_length := by
  have h_frobenius_prop_2 : s.filtration_iterated_first_nontrivial = t.filtration_iterated_first_nontrivial := eq_of_center_equiv_filtration_transition_isomorphism_3 s t hlen posDef_trivial_identity
  exact le_antisymm (le_of_eq_2_x s t hlen h_frobenius_prop_2)
    (le_of_eq_2_x t s hlen.symm h_frobenius_prop_2.symm)

end blowup_sequence

private theorem iso_preimage_symm {P Q : Scheme.{u}} (m : P ⟶ Q) [IsIso m] {V : Q.Opens}
    {U : P.Opens} (h : m ⁻¹ᵁ V = U) : (inv m) ⁻¹ᵁ U = V := by
  rw [← h, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem comap_subscheme_iso_induced {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (D : A.IdealSheafData) :
    ∃ m : (D.comap (e ≫ π)).subscheme ⟶ (D.comap π).subscheme,
      IsIso m ∧ m ≫ (D.comap π).subschemeι = (D.comap (e ≫ π)).subschemeι ≫ e := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.iso_induced_subscheme_iso e (D.comap π)

private theorem fiber_product_iso_induced {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (Z D : A.IdealSheafData) :
    ∃ φ : (complement_support_open_in_subscheme (e ≫ π) Z D).toScheme ⟶
        (complement_support_open_in_subscheme π Z D).toScheme,
      IsIso φ ∧ φ ≫ complement_support_inclusion_morphism π Z D
        = complement_support_inclusion_morphism (e ≫ π) Z D ≫ e := by
  obtain ⟨μ, comap_subscheme_cond, h_comap_iso⟩ := comap_subscheme_iso_induced e π D
  have := comap_subscheme_cond
  have hbase : ∀ T : Set B, ⇑μ.base ⁻¹' (⇑(D.comap π).subschemeι.base ⁻¹' T)
      = ⇑(D.comap (e ≫ π)).subschemeι.base ⁻¹' (⇑e.base ⁻¹' T) := by
    intro T
    have h := congrArg (fun m : (D.comap (e ≫ π)).subscheme ⟶ B => ⇑m.base ⁻¹' T) h_comap_iso
    simpa [Set.preimage_comp] using h
  have hsupp : (((Z.comap (e ≫ π)).support.compl : C.Opens) : Set C)
      = ⇑e.base ⁻¹' (((Z.comap π).support.compl : B.Opens) : Set B) := by
    have h1 : (((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)
        = ⇑π.base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)
        = ⇑(e ≫ π).base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    show (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)ᶜ
        = ⇑e.base ⁻¹' ((((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)ᶜ)
    rw [h1, h2, Set.preimage_compl]
    simp [Set.preimage_comp]
  have h_set_eq_singleton : ⇑μ.base ⁻¹' ((complement_support_open_in_subscheme π Z D :
        ((D.comap π).subscheme).Opens) : Set ((D.comap π).subscheme))
      = ((complement_support_open_in_subscheme (e ≫ π) Z D :
        ((D.comap (e ≫ π)).subscheme).Opens) : Set ((D.comap (e ≫ π)).subscheme)) := by
    rw [complement_support_open_carrier, complement_support_open_carrier, hbase, hsupp]
  have h_preimage_complement : μ ⁻¹ᵁ (complement_support_open_in_subscheme π Z D)
      = complement_support_open_in_subscheme (e ≫ π) Z D := TopologicalSpace.Opens.ext h_set_eq_singleton
  have h_preimage_support : (inv μ) ⁻¹ᵁ (complement_support_open_in_subscheme (e ≫ π) Z D)
      = complement_support_open_in_subscheme π Z D := iso_preimage_symm μ h_preimage_complement
  refine ⟨μ.resLE (complement_support_open_in_subscheme π Z D) (complement_support_open_in_subscheme (e ≫ π) Z D)
      h_preimage_complement.ge, ?_, ?_⟩
  · refine ⟨(inv μ).resLE (complement_support_open_in_subscheme (e ≫ π) Z D)
      (complement_support_open_in_subscheme π Z D) h_preimage_support.ge, ?_, ?_⟩
    · rw [← cancel_mono (Scheme.Opens.ι (complement_support_open_in_subscheme (e ≫ π) Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (Scheme.Opens.ι (complement_support_open_in_subscheme π Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [complement_support_inclusion_unfold, complement_support_inclusion_unfold, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, h_comap_iso, ← Category.assoc]

theorem comap_eq_constructed_comap_quasi_compact {A B : Scheme.{u}} (π : B ⟶ A) (D : A.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π ⊤ D)] :
    ideal_sheaf_data_ker_of_morphism π ⊤ D = D.comap π := by
  have hs : (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) = ∅ := by
    simp
  have hsupp : ((((⊤ : A.IdealSheafData).comap π).support :
        TopologicalSpace.Closeds B) : Set B)
      = ⇑π.base ⁻¹' (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hc : ((((⊤ : A.IdealSheafData).comap π).support.compl : B.Opens) : Set B) = Set.univ := by
    show (((((⊤ : A.IdealSheafData).comap π).support : TopologicalSpace.Closeds B) : Set B))ᶜ
        = Set.univ
    rw [hsupp, hs]
    simp
  have hU : ((complement_support_open_in_subscheme π ⊤ D : ((D.comap π).subscheme).Opens) :
      Set ((D.comap π).subscheme)) = Set.univ := by
    rw [complement_support_open_carrier, hc, Set.preimage_univ]
  have hrange : ∀ g : (D.comap π).subscheme ⟶ (D.comap π).subscheme,
      Set.range ⇑g.base
        ⊆ Set.range ⇑(Scheme.Opens.ι (complement_support_open_in_subscheme π ⊤ D)).base := by
    intro g
    rw [Scheme.Opens.range_ι, hU]
    exact Set.subset_univ _
  have : IsIso (Scheme.Opens.ι (complement_support_open_in_subscheme π ⊤ D)) := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (complement_support_open_in_subscheme π ⊤ D)) (𝟙 _)
      (hrange (𝟙 _)), ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (Scheme.Opens.ι (complement_support_open_in_subscheme π ⊤ D)), Category.assoc,
      IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  rw [ideal_sheaf_map_eq_ker_ideal_sheaf_smooth_resolution, complement_support_inclusion_unfold,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem comap_iso_compatibility {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (e : C ⟶ B) [IsIso e] (π : B ⟶ A) (Z D : A.IdealSheafData)
    (h_blowup : normalized_blowup π Z) :
    ideal_sheaf_data_ker_of_morphism (e ≫ π) Z D = (ideal_sheaf_data_ker_of_morphism π Z D).comap e := by
  have : QuasiCompact (complement_support_inclusion_morphism (e ≫ π) Z D) := inferInstance
  have : QuasiCompact (complement_support_inclusion_morphism (e ≫ π) Z D ≫ e) := inferInstance
  obtain ⟨φ, h_fiber_iso, fiber_iso_property⟩ := fiber_product_iso_induced e π Z D
  have := h_fiber_iso
  have existence_of_differentiable_determinant_function : (complement_support_inclusion_morphism (e ≫ π) Z D ≫ e).ker
      = (complement_support_inclusion_morphism π Z D).ker :=
    ker_eq_of_iso_factor _ _ φ fiber_iso_property
  have h2 := ker_comap_of_open_immersion (complement_support_inclusion_morphism (e ≫ π) Z D) e
  rw [ideal_sheaf_map_eq_ker_ideal_sheaf_smooth_resolution, ideal_sheaf_map_eq_ker_ideal_sheaf_smooth_resolution, ← h2, existence_of_differentiable_determinant_function]

end ideal_sheaf_smooth_resolution
