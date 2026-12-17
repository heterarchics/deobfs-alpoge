import Proofs.ideal_sheaf_implication_chain
import Proofs.prime_spectrum_lifting
import Proofs.ideal_span_factorization

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

namespace bounded_height_framework.main_multivariable_approximation

theorem lift_covering_family_along_morphism (h_ideal_gen_prop : ideal_generation_property_main_multivariable_approximation) {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : presentation_data_descent_data_frobenius_lifting k K) {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (π : X' ⟶ X) (J : X.IdealSheafData)
    (hR : ∃ ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X,
      (∀ b, IsOpenImmersion (ι b) ∧
        ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.invert_coordinate b))) ∧
        Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom) ≫ ι b = η) ∧
      (∀ x : X, ∃ b q, (ι b).base q = x) ∧
      ∀ b c (q : PrimeSpectrum (Y.invert_coordinate b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
        (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) ∉ q.asIdeal)
    (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J) (kernel_nonzero : Nonempty X') :
    ∃ (Y' : presentation_data_descent_data_frobenius_lifting k K) (η' : Spec (CommRingCat.of K) ⟶ X'),
      (∃ ι' : ∀ b, Spec (CommRingCat.of (Y'.invert_coordinate b)) ⟶ X',
        (∀ b, IsOpenImmersion (ι' b) ∧
          ι' b ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y'.invert_coordinate b))) ∧
          Spec.map (CommRingCat.ofHom (Y'.invert_coordinate b).val.toRingHom) ≫ ι' b = η') ∧
        (∀ x : X', ∃ b q, (ι' b).base q = x) ∧
        ∀ b c (q : PrimeSpectrum (Y'.invert_coordinate b)), (∃ q', (ι' c).base q' = (ι' b).base q) ↔
          (⟨Y'.x c / Y'.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y'.invert_coordinate b) ∉ q.asIdeal) ∧
      η' ≫ π = η ∧ ∀ b', ∃ b, Y.invert_coordinate b ≤ Y'.invert_coordinate b' := by
  obtain ⟨ι, hι, hcov, prime_spec_base_iff⟩ := hR
  have hopen : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom) ≫ ι b = η :=
    fun b => (hι b).2.2
  obtain ⟨R, e, g, a, hga⟩ :=
    h_ideal_gen_prop k K Y (fun b => ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b)) (ideal_sheaf_section_transfer ι hopen η hη prime_spec_base_iff J)
  have hne' : ∃ l, g l ≠ 0 := by
    obtain ⟨x'⟩ := kernel_nonzero
    obtain ⟨i, q, hq⟩ := hcov (π.base x')
    have := hopen i
    have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
    obtain ⟨l, -, -, -, -, -, hl⟩ := existence_of_nonvanishing_divisor_index hπ (hga i).2 hx
    refine ⟨l, fun h => hl (Subtype.ext ?_)⟩
    rw [(hga i).1 l, h, zero_div]
    rfl
  obtain ⟨G, hG⟩ := exists_dual_optimal (fun b => ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b)) g a (fun b => (hga b).1)
    (fun b => (hga b).2) hne'
  refine ⟨G.make_instance,
    Spec.map (CommRingCat.ofHom (G.make_instance.invert_coordinate 0).val.toRingHom) ≫ lift_chart_to_prime hπ ι G hG 0,
    ⟨lift_chart_to_prime hπ ι G hG, fun j => ⟨lift_chart_is_open_immersion hπ ι hopen G hG j,
      lift_chart_structure_map_compatibility hπ ι G hG (fun b => (hι b).2.1) j,
      lift_chart_compatibility_across_charts hπ ι η hη G hG j⟩,
    lift_chart_covers_target hπ ι hopen G hG hcov, prime_spectrum_lifting_criterion hπ ι hopen η hη prime_spec_base_iff G hG⟩,
    ?_, fun j => ⟨G.fst_component j, G.Y_set_le_G_set j⟩⟩
  rw [Category.assoc, lift_chart_composes_to_original, rat_to_away, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact hη (G.fst_component 0)

theorem ideal_generation_implies_sheaf_pullback_main_multivariable_approximation_3 : ideal_generation_implies_sheaf_pullback_main_multivariable_approximation_2 := by
  intro h_ideal_gen_prop k K _ _ _ Y X X' f π J hR hπ kernel_nonzero
  obtain ⟨ι, η, hR'⟩ := hR
  obtain ⟨Y', η', ⟨ι', hR''⟩, -, -⟩ := lift_covering_family_along_morphism h_ideal_gen_prop Y f η π J ⟨ι, hR'⟩ hπ kernel_nonzero
  exact ⟨Y', ι', η', hR''⟩

end bounded_height_framework.main_multivariable_approximation
