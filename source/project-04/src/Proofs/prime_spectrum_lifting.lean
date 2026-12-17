import Proofs.chart_morphism_lifting
import Proofs.ideal_sheaf_lifting

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : presentation_data_descent_data_frobenius_lifting k K}

theorem spec_map_composition_inclusion {A C B : Subalgebra k K} (hAC : A ≤ C) (hCB : C ≤ B) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAC).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAC.trans hCB)).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem prime_spectrum_lifting_criterion {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom) ≫ ι b = η)
    (prime_spec_base_iff : ∀ b c (q : PrimeSpectrum (Y.invert_coordinate b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) ∉ q.asIdeal)
    (G : span_structure Y) (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b)))
    (j j' : Fin (G.make_instance.M + 1)) (q : PrimeSpectrum (G.make_instance.invert_coordinate j)) :
    (∃ q', (lift_chart_to_prime hπ ι G hG j').base q' = (lift_chart_to_prime hπ ι G hG j).base q) ↔
      (⟨G.make_instance.x j' / G.make_instance.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.make_instance.invert_coordinate j) ∉
        q.asIdeal := by
  have height_of_finite_family_nonneg : G.make_instance.x j' / G.make_instance.x j ≠ 0 := div_ne_zero (G.make_instance.x_ne j') (G.make_instance.x_ne j)
  constructor
  · rintro ⟨q', hq'⟩
    have := lift_chart_is_open_immersion hπ ι hopen G hG j'
    let O := (lift_chart_to_prime hπ ι G hG j) ⁻¹ᵁ (lift_chart_to_prime hπ ι G hG j').opensRange
    have h_ratio_in_o_2 : q ∈ O := ⟨q', hq'⟩
    obtain ⟨_, ⟨s, rfl⟩, hqs, h_remainder_7⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := (O : Set (Spec (CommRingCat.of (G.make_instance.invert_coordinate j))))) h_ratio_in_o_2 O.2
    have hs : s ∉ q.asIdeal := hqs
    have hs0 : (s : K) ≠ 0 := fun h0 =>
      hs (by rw [show s = 0 from Subtype.ext h0]; exact q.asIdeal.zero_mem)
    let B : Subalgebra k K := G.make_instance.invert_coordinate j ⊔ Algebra.adjoin k {(s : K)⁻¹}
    have h_valuation_bound_15 : G.make_instance.invert_coordinate j ≤ B := le_sup_left
    have h_inv_in_b : (s : K)⁻¹ ∈ B := le_sup_right (a := G.make_instance.invert_coordinate j) (Algebra.subset_adjoin rfl)
    have hunit : ∀ P : PrimeSpectrum B, Subalgebra.inclusion h_valuation_bound_15 s ∉ P.asIdeal := by
      intro P hP
      apply P.isPrime.ne_top
      refine Ideal.eq_top_of_isUnit_mem _ hP
        (isUnit_iff_exists_inv.mpr ⟨⟨_, h_inv_in_b⟩, Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact mul_inv_cancel₀ hs0
    let h := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_valuation_bound_15).toRingHom) ≫
      lift_chart_to_prime hπ ι G hG j
    have hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h =
        Spec.map (CommRingCat.ofHom (G.make_instance.invert_coordinate 0).val.toRingHom) ≫
          lift_chart_to_prime hπ ι G hG 0 := by
      rw [← Category.assoc, ← Spec.map_comp]
      exact lift_chart_compatibility_across_charts hπ ι η hη G hG j
    have hr : ∀ Q, ∃ q'', (lift_chart_to_prime hπ ι G hG j').base q'' = h.base Q := by
      intro Q
      have hP : PrimeSpectrum.comap (Subalgebra.inclusion h_valuation_bound_15).toRingHom Q ∈
          (O : Set (Spec (CommRingCat.of (G.make_instance.invert_coordinate j)))) := h_remainder_7 (hunit Q)
      obtain ⟨q'', hq''⟩ := hP
      exact ⟨q'', hq''⟩
    obtain ⟨hAB, -⟩ := eq_of_same_error_bound (A := G.make_instance.invert_coordinate j') (B := B)
      (lift_chart_to_prime hπ ι G hG j') _ (lift_chart_compatibility_across_charts hπ ι η hη G hG j') h hh hr
    have h_smooth_scale_invariant : (G.make_instance.x j' / G.make_instance.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hAB (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := prime_spectrum_lift_localization h_valuation_bound_15 s h_inv_in_b (adjoin_inverse_saturation _ s) q hs
    intro ht
    have h_subalgebra_incl : Subalgebra.inclusion h_valuation_bound_15
        (⟨G.make_instance.x j' / G.make_instance.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.make_instance.invert_coordinate j) ∈
          Q.asIdeal := by
      have hmem : (⟨G.make_instance.x j' / G.make_instance.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ :
          G.make_instance.invert_coordinate j) ∈ Q.asIdeal.comap (Subalgebra.inclusion h_valuation_bound_15).toRingHom := hQ ▸ ht
      exact hmem
    apply Q.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ h_subalgebra_incl
      (isUnit_iff_exists_inv.mpr ⟨⟨_, h_smooth_scale_invariant⟩, Subtype.ext ?_⟩)
    simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ height_of_finite_family_nonneg
  · intro ht
    have := hopen (G.fst_component j)
    let B : Subalgebra k K := G.make_instance.invert_coordinate j ⊔ G.make_instance.invert_coordinate j'
    have h_valuation_bound_15 : G.make_instance.invert_coordinate j ≤ B := le_sup_left
    have h_teichmuller_bound : G.make_instance.invert_coordinate j' ≤ B := le_sup_right
    have h_smooth_scale_invariant : (G.make_instance.x j' / G.make_instance.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact h_teichmuller_bound (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := prime_spectrum_lift_localization h_valuation_bound_15
      ⟨G.make_instance.x j' / G.make_instance.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ h_smooth_scale_invariant
      (ratio_saturation_condition G.make_instance j j') q ht
    have teichmuller_le_b : Y.invert_coordinate (G.fst_component j) ≤ B := (G.Y_set_le_G_set j).trans h_valuation_bound_15
    have h_tich_bound : Y.invert_coordinate (G.fst_component j') ≤ B := (G.Y_set_le_G_set j').trans h_teichmuller_bound
    have h_y_b : Y.invert_coordinate (G.fst_component j) ⊔ Y.invert_coordinate (G.fst_component j') ≤ B := sup_le teichmuller_le_b h_tich_bound
    have h_locally_principal_4 : ideal_sheaf_smooth_resolution.locally_principal_ideal (J.comap
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion teichmuller_le_b).toRingHom) ≫
          ι (G.fst_component j))) := by
      refine comap_ideal_sheaf_divisibility J (ι (G.fst_component j)) (G.a (G.fst_component j)) (hG _) _
        (G.snd_component j) ?_ ?_
      · intro h0
        apply G.a_values_nonzero (G.fst_component j) (G.snd_component j)
        have := congrArg Subtype.val h0
        simpa using this
      · intro m
        refine ⟨⟨G.g m / G.g (G.snd_component j), h_valuation_bound_15 (G.ratio_in_G_set j m)⟩, Subtype.ext ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
          MulMemClass.coe_mul]
        rw [mul_comm]
        exact (G.a_ratio_property _ _ _).symm
    have e₁ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_valuation_bound_15).toRingHom) ≫
        lift_chart_to_prime hπ ι G hG j) ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion teichmuller_le_b).toRingHom) ≫
            ι (G.fst_component j) := by
      rw [Category.assoc, lift_chart_composes_to_original, rat_to_away, ← Category.assoc,
        spec_map_composition_inclusion]
    have e₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_teichmuller_bound).toRingHom) ≫
        lift_chart_to_prime hπ ι G hG j') ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion teichmuller_le_b).toRingHom) ≫
            ι (G.fst_component j) := by
      rw [Category.assoc, lift_chart_composes_to_original, rat_to_away, ← Category.assoc,
        spec_map_composition_inclusion,
        ← spec_map_composition_inclusion (le_sup_right : Y.invert_coordinate (G.fst_component j') ≤
          Y.invert_coordinate (G.fst_component j) ⊔ Y.invert_coordinate (G.fst_component j')) h_y_b, Category.assoc,
        ← spec_map_compatibility_open_immersion_and_ideal_sheaf_lifting ι hopen η hη prime_spec_base_iff, ← Category.assoc, spec_map_composition_inclusion]
    have q_exists := lifting_uniqueness_open_immersion_and_ideal_sheaf_lifting hπ h_locally_principal_4 e₁ e₂
    refine ⟨(Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_teichmuller_bound).toRingHom)).base Q, ?_⟩
    have hq : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_valuation_bound_15).toRingHom)).base Q = q :=
      PrimeSpectrum.ext hQ
    rw [← hq]
    exact (congrArg (fun f => f.base Q) q_exists).symm

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting
