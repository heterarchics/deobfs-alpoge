import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter derivation_interpolation_data geometric_setup_field_extension_valuation

theorem finite_type_ring_hom_separated {A B : Type} [CommRing A] [CommRing B] {i : A →+* B} (hi : i.FiniteType) {κ : ℚ →+* A}
    (hκ : Function.Surjective κ) : ∃ s : Finset B, ∀ (L : Type) [Field L] (φ φ' : B →+* L),
      (∀ g ∈ s, φ g = φ' g) → φ = φ' := by
  let _ := i.toAlgebra
  obtain ⟨s, hs⟩ := hi.out
  refine ⟨s, fun L _ φ φ' h => RingHom.ext fun g => ?_⟩
  induction hs.ge (Algebra.mem_top (x := g)) using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap a =>
    obtain ⟨r, rfl⟩ := hκ a
    exact RingHom.congr_fun (Subsingleton.elim (φ.comp (i.comp κ)) (φ'.comp (i.comp κ))) r
  | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

theorem modular_form_axioms_imply_conclusion_b : implies_uniqueness_of_limit := by
  intro hK Φ 𝒰 E _ K _ e p he p' q h h'
  obtain ⟨V, hA, hq, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.X.isBasis_affineOpens
    (show derivative_region q ∈ (⊤ : Φ.X.Opens) from trivial)
  have hg : genericPoint Φ.X ∈ V := ((genericPoint_spec Φ.X).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq⟩
  obtain ⟨s, hs⟩ := finite_type_ring_hom_separated (HasRingHomProperty.appLE @LocallyOfFiniteType (Φ.π ≫ Φ.b) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hA⟩ le_top) (κ := (Scheme.ΓSpecIso (.of ℚ)).inv.hom)
    (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ k in 𝒰, ∀ g ∈ s, ∃ z, stalk_eval_at_point (p k) (Φ.X.presheaf.germ V _ hg g) z ∧
      stalk_eval_at_point (p' k) (Φ.X.presheaf.germ V _ hg g) z := (eventually_all_finset s).2 fun g _ => by
    obtain ⟨u, hu⟩ := ((hK.val_ring_axioms Φ.X).2.2 V hg g _ hq).1
    obtain ⟨w, hw⟩ := he.1 (Scheme.stalkClosedPointTo q u)
    exact (((h.2 _ w).1 ⟨u, hu, hw.symm⟩).and ((h'.2 _ w).1 ⟨u, hu, hw.symm⟩)).mono fun k hk => ⟨_, hk⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, (h.1 V).1 hq, (h'.1 V).1 hq] with k h1 h2 h3
  obtain ⟨φ, hφ⟩ := ((hK.quasi_theta_properties_2 _ V _).1 (p k)).1 h2
  obtain ⟨φ', hφ'⟩ := ((hK.quasi_theta_properties_2 _ V _).1 (p' k)).1 h3
  obtain rfl : φ = φ' := hs _ φ φ' fun g hgs => by
    obtain ⟨z, e1, e2⟩ := h1 g hgs
    exact (((hφ g).1 z).1 (((hK.stalk_specialization _ _ _).2.1 V hg g z h2).1 e1)).trans
      (((hφ' g).1 z).1 (((hK.stalk_specialization _ _ _).2.1 V hg g z h3).1 e2)).symm
  exact ((hK.quasi_theta_properties_2 _ V _).2 hA φ).unique (fun g => ((hφ g).1 _).2 rfl) fun g => ((hφ' g).1 _).2 rfl

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
