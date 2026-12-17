import Mathlib
import Background.rees_algebra_graded

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

universe u

variable {R : Type u} [CommRing R]

private theorem rees_algebra_mk_eq_C_mul_X (I : Ideal R) (a : ↥I) :
    ((rees_algebra_of_ideal_elem I a : ↥(reesAlgebra I)) : Polynomial R) =
      Polynomial.C (a : R) * Polynomial.X := by
  rw [rees_algebra_of_ideal_elem_coe, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

private theorem localization_mk_eq_zero_iff {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

noncomputable def proj_scheme_of_ideal (I : Ideal R) : Scheme.{u} :=
  AlgebraicGeometry.Proj (reesAlgebra_degree_component I)

theorem proj_scheme_of_ideal_unfold (I : Ideal R) :
    proj_scheme_of_ideal I = AlgebraicGeometry.Proj (reesAlgebra_degree_component I) := rfl

namespace blowup_to_spec_2

noncomputable def blowup_to_spec (I : Ideal R) :
    proj_scheme_of_ideal I ⟶ AlgebraicGeometry.Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Proj.toSpecZero (reesAlgebra_degree_component I) ≫
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        ((rees_algebra_degree_zero_ring_equiv I : R ≃+* ↥(reesAlgebra_degree_component I 0)) : R →+* ↥(reesAlgebra_degree_component I 0)))

theorem blowup_to_spec_unfold (I : Ideal R) :
    blowup_to_spec I =
      AlgebraicGeometry.Proj.toSpecZero (reesAlgebra_degree_component I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((rees_algebra_degree_zero_ring_equiv I : R ≃+* ↥(reesAlgebra_degree_component I 0)) : R →+* ↥(reesAlgebra_degree_component I 0))) := rfl

end blowup_to_spec_2

noncomputable def blowup_away_open_immersion (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.Spec
        (CommRingCat.of (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a))) ⟶
      proj_scheme_of_ideal I :=
  AlgebraicGeometry.Proj.awayι (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) (rees_algebra_of_ideal_elem_degree_one I a)
    Nat.one_pos

theorem blowup_away_open_immersion_unfold (I : Ideal R) (a : ↥I) :
    blowup_away_open_immersion I a =
      AlgebraicGeometry.Proj.awayι (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) (rees_algebra_of_ideal_elem_degree_one I a)
        Nat.one_pos := rfl

instance blowup_away_is_open_immersion (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.IsOpenImmersion (blowup_away_open_immersion I a) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (AlgebraicGeometry.Proj.awayι (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) (rees_algebra_of_ideal_elem_degree_one I a)
      Nat.one_pos))

theorem blowup_away_opens_range (I : Ideal R) (a : ↥I) :
    (blowup_away_open_immersion I a).opensRange =
      AlgebraicGeometry.Proj.basicOpen (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) :=
  AlgebraicGeometry.Proj.opensRange_awayι ..

theorem blowup_basic_opens_cover (I : Ideal R) :
    (⨆ a : ↥I, AlgebraicGeometry.Proj.basicOpen (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top
  exact irrelevant_ideal_le_span_degree_one I

private theorem element_in_blowup_away_open_range (I : Ideal R) (x : ↥(proj_scheme_of_ideal I)) :
    ∃ a : ↥I, x ∈ Set.range (blowup_away_open_immersion I a).base := by
  have h2 : (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) :
          (AlgebraicGeometry.Proj (reesAlgebra_degree_component I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesAlgebra_degree_component I)))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, blowup_basic_opens_cover]
    simp
  have hx : x ∈ (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) :
          (AlgebraicGeometry.Proj (reesAlgebra_degree_component I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesAlgebra_degree_component I)))) := by
    rw [h2]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  refine ⟨a, ?_⟩
  have hs : Set.range (blowup_away_open_immersion I a).base =
      ((AlgebraicGeometry.Proj.basicOpen (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) :
          (AlgebraicGeometry.Proj (reesAlgebra_degree_component I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesAlgebra_degree_component I))) :=
    congrArg (fun U : (proj_scheme_of_ideal I).Opens => (U : Set ↥(proj_scheme_of_ideal I)))
      (blowup_away_opens_range I a)
  rw [hs]
  exact ha

noncomputable def affine_open_cover_from_ideal (I : Ideal R) : (proj_scheme_of_ideal I).AffineOpenCover where
  I₀ := ↥I
  X a := CommRingCat.of (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a))
  f a := blowup_away_open_immersion I a
  idx x := (element_in_blowup_away_open_range I x).choose
  covers x := (element_in_blowup_away_open_range I x).choose_spec
  map_prop a := blowup_away_is_open_immersion I a

noncomputable def away_localization_ring_hom (I : Ideal R) (a : ↥I) :
    R →+* HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) :=
  (HomogeneousLocalization.fromZeroRingHom (reesAlgebra_degree_component I)
      (Submonoid.powers (rees_algebra_of_ideal_elem I a))).comp
    ((rees_algebra_degree_zero_ring_equiv I : R ≃+* ↥(reesAlgebra_degree_component I 0)) : R →+* ↥(reesAlgebra_degree_component I 0))

theorem away_localization_ring_hom_eval (I : Ideal R) (a : ↥I) (r : R) :
    away_localization_ring_hom I a r =
      HomogeneousLocalization.fromZeroRingHom (reesAlgebra_degree_component I) (Submonoid.powers (rees_algebra_of_ideal_elem I a))
        (rees_algebra_degree_zero_ring_equiv I r) := rfl

private theorem val_eq_localization_mk (I : Ideal R) (a : ↥I) (r : R) :
    HomogeneousLocalization.val (away_localization_ring_hom I a r) =
      Localization.mk ((rees_algebra_degree_zero_ring_equiv I r : ↥(reesAlgebra I)))
        (1 : ↥(Submonoid.powers (rees_algebra_of_ideal_elem I a))) := rfl

noncomputable instance blowup_to_spec_2.algebra_away_localization_instance (I : Ideal R) (a : ↥I) :
    Algebra R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :=
  RingHom.toAlgebra (away_localization_ring_hom I a)

theorem algebraMap_eq_away_localization_hom (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
        (blowup_to_spec_2.algebra_away_localization_instance I a) =
      away_localization_ring_hom I a := rfl

theorem algebraMap_eval_eq_away_hom (I : Ideal R) (a : ↥I) (r : R) :
    @algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
        (blowup_to_spec_2.algebra_away_localization_instance I a) r =
      away_localization_ring_hom I a r := rfl

theorem spec_map_compatibility_ideal_sheaf_smooth_resolution (I : Ideal R) (a : ↥I) :
    blowup_away_open_immersion I a ≫ blowup_to_spec_2.blowup_to_spec I =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
            (blowup_to_spec_2.algebra_away_localization_instance I a))) := by
  show AlgebraicGeometry.Proj.awayι (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) (rees_algebra_of_ideal_elem_degree_one I a)
        Nat.one_pos ≫
      (AlgebraicGeometry.Proj.toSpecZero (reesAlgebra_degree_component I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((rees_algebra_degree_zero_ring_equiv I : R ≃+* ↥(reesAlgebra_degree_component I 0)) : R →+* ↥(reesAlgebra_degree_component I 0)))) =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
            (blowup_to_spec_2.algebra_away_localization_instance I a)))
  rw [← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← AlgebraicGeometry.Spec.map_comp]
  rfl

private theorem degree_one_element_in_rees_degree_one (I : Ideal R) (a : ↥I) :
    rees_algebra_of_ideal_elem I a ^ 1 ∈ reesAlgebra_degree_component I 1 := by
  rw [pow_one]
  exact rees_algebra_of_ideal_elem_degree_one I a

private theorem degree_one_in_powers_submonoid (I : Ideal R) (a : ↥I) :
    rees_algebra_of_ideal_elem I a ^ 1 ∈ Submonoid.powers (rees_algebra_of_ideal_elem I a) :=
  Submonoid.pow_mem _ (Submonoid.mem_powers _) 1

noncomputable def transition_fraction (I : Ideal R) (a b : ↥I) :
    HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨rees_algebra_of_ideal_elem I b, rees_algebra_of_ideal_elem_degree_one I b⟩
      den := ⟨rees_algebra_of_ideal_elem I a ^ 1, degree_one_element_in_rees_degree_one I a⟩
      den_mem := degree_one_in_powers_submonoid I a }

theorem transition_fraction_unfold (I : Ideal R) (a b : ↥I) :
    transition_fraction I a b =
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨rees_algebra_of_ideal_elem I b, rees_algebra_of_ideal_elem_degree_one I b⟩
          den := ⟨rees_algebra_of_ideal_elem I a ^ 1, degree_one_element_in_rees_degree_one I a⟩
          den_mem := degree_one_in_powers_submonoid I a } := rfl

theorem ring_hom_b_equals_transition_times_a (I : Ideal R) (a b : ↥I) :
    away_localization_ring_hom I a (b : R) = transition_fraction I a b * away_localization_ring_hom I a (a : R) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    val_eq_localization_mk, val_eq_localization_mk, transition_fraction_unfold, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  push_cast [rees_algebra_mk_eq_C_mul_X, rees_algebra_ring_equiv_to_polynomial]
  ring

theorem algebraMap_b_equals_transition_times_a (I : Ideal R) (a b : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
        (blowup_to_spec_2.algebra_away_localization_instance I a) (b : R) =
      transition_fraction I a b *
        @algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
          (blowup_to_spec_2.algebra_away_localization_instance I a) (a : R) :=
  ring_hom_b_equals_transition_times_a I a b

theorem ideal_map_is_span_of_image (I : Ideal R) (a : ↥I) :
    Ideal.map (away_localization_ring_hom I a) I = Ideal.span {away_localization_ring_hom I a (a : R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨transition_fraction I a ⟨x, hx⟩, (ring_hom_b_equals_transition_times_a I a ⟨x, hx⟩).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ a.2

theorem ideal_map_away_eq_span (I : Ideal R) (a : ↥I) :
    Ideal.map
        (@algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
          (blowup_to_spec_2.algebra_away_localization_instance I a)) I =
      Ideal.span
        {@algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
          (blowup_to_spec_2.algebra_away_localization_instance I a) (a : R)} :=
  ideal_map_is_span_of_image I a

theorem away_image_is_non_zero_divisor (I : Ideal R) (a : ↥I) :
    away_localization_ring_hom I a (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a),
      away_localization_ring_hom I a (a : R) * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (away_localization_ring_hom I a (a : R) * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul, val_eq_localization_mk,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      localization_mk_eq_zero_iff] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, rees_algebra_of_ideal_elem I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : rees_algebra_of_ideal_elem I a ^ (m + 1) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [rees_algebra_mk_eq_C_mul_X, rees_algebra_ring_equiv_to_polynomial] at h1
      push_cast [rees_algebra_mk_eq_C_mul_X]
      linear_combination (Polynomial.X : Polynomial R) * h1
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, localization_mk_eq_zero_iff]
    exact ⟨⟨rees_algebra_of_ideal_elem I a ^ (m + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (m + 1)⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (away_localization_ring_hom I a (a : R)) z).trans hz)⟩

theorem away_algebra_map_is_non_zero_divisor (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
        (blowup_to_spec_2.algebra_away_localization_instance I a) (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :=
  away_image_is_non_zero_divisor I a

end ideal_sheaf_smooth_resolution
