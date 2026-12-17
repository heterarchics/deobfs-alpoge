import Proofs.open_immersion_affine_restriction
import Proofs.index_equiv_ratio_identities

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : generating_tuple_data k K}

def lift_chart_morphism (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (G : span_structure Y)
    (j : Fin (G.phi_lattice_hom_def.M + 1)) : Spec (CommRingCat.of (G.phi_lattice_hom_def.adjoin_subalgebra j)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (G.Y_set_le_G_set j)).toRingHom) ≫ ι (G.fst_component j)

theorem covering_matrix_entry_nonzero (G : span_structure Y) (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : G.a i l ≠ 0 := fun h =>
  G.a_values_nonzero i l (by rw [h]; rfl)

theorem comap_chart_is_finite_type {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (G : span_structure Y)
    (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.phi_lattice_hom_def.M + 1)) : ideal_sheaf_smooth_resolution.locally_principal_ideal (J.comap (lift_chart_morphism ι G j)) := by
  refine comap_ideal_sheaf_divisibility J (ι (G.fst_component j)) (G.a (G.fst_component j)) (hG _) _
    (G.snd_component j) ?_ ?_
  · intro h
    apply G.a_values_nonzero (G.fst_component j) (G.snd_component j)
    have := congrArg Subtype.val h
    simpa using this
  · intro m
    refine ⟨⟨G.g m / G.g (G.snd_component j), G.ratio_in_G_set j m⟩, Subtype.ext ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
      MulMemClass.coe_mul]
    rw [mul_comm]
    exact (G.a_ratio_property _ _ _).symm

def lift_chart_to_prime {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (G : span_structure Y)
    (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.phi_lattice_hom_def.M + 1)) : Spec (CommRingCat.of (G.phi_lattice_hom_def.adjoin_subalgebra j)) ⟶ X' :=
  (hπ.2 _ (lift_chart_morphism ι G j) (comap_chart_is_finite_type ι G hG j)).exists.choose

theorem lift_chart_composes_to_original {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (G : span_structure Y)
    (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.phi_lattice_hom_def.M + 1)) : lift_chart_to_prime hπ ι G hG j ≫ π = lift_chart_morphism ι G j :=
  (hπ.2 _ (lift_chart_morphism ι G j) (comap_chart_is_finite_type ι G hG j)).exists.choose_spec

theorem lift_chart_is_open_immersion {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J) (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (G : span_structure Y)
    (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b))) (j : Fin (G.phi_lattice_hom_def.M + 1)) :
    IsOpenImmersion (lift_chart_to_prime hπ ι G hG j) := by
  have := hopen (G.fst_component j)
  exact is_open_immersion_from_conditions hπ (G.Y_set_le_G_set j) (hG _) (fun m => G.g m / G.g (G.snd_component j))
    (G.ratio_in_G_set j) (G.snd_component j) (fun m => G.a_ratio_property _ _ _) (G.G_set_in_adjoin j)
    (covering_matrix_entry_nonzero G _ _) (lift_chart_composes_to_original hπ ι G hG j)

theorem comap_eta_is_finite_type {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.adjoin_subalgebra b).val.toRingHom) ≫ ι b = η)
    (G : span_structure Y) (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b))) :
    ideal_sheaf_smooth_resolution.locally_principal_ideal (J.comap η) := by
  rw [← hη 0]
  refine comap_ideal_sheaf_divisibility J (ι 0) (G.a 0) (hG 0) _ 0 (G.a_values_nonzero 0 0) ?_
  intro m
  exact (isUnit_iff_ne_zero.mpr (G.a_values_nonzero 0 0)).dvd

theorem lift_chart_compatibility_across_charts {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.adjoin_subalgebra b).val.toRingHom) ≫ ι b = η)
    (G : span_structure Y) (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.phi_lattice_hom_def.M + 1)) :
    Spec.map (CommRingCat.ofHom (G.phi_lattice_hom_def.adjoin_subalgebra j).val.toRingHom) ≫ lift_chart_to_prime hπ ι G hG j =
      Spec.map (CommRingCat.ofHom (G.phi_lattice_hom_def.adjoin_subalgebra 0).val.toRingHom) ≫
        lift_chart_to_prime hπ ι G hG 0 := by
  have key : ∀ j, (Spec.map (CommRingCat.ofHom (G.phi_lattice_hom_def.adjoin_subalgebra j).val.toRingHom) ≫
      lift_chart_to_prime hπ ι G hG j) ≫ π = η := by
    intro j
    rw [Category.assoc, lift_chart_composes_to_original, lift_chart_morphism, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact hη (G.fst_component j)
  exact lifting_uniqueness_open_immersion_and_ideal_sheaf_lifting hπ (comap_eta_is_finite_type ι η hη G hG) (key j) (key 0)

theorem lift_chart_structure_map_compatibility {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (G : span_structure Y)
    (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b)))
    {f : X ⟶ Spec (CommRingCat.of k)}
    (hf : ∀ b, ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.adjoin_subalgebra b))))
    (j : Fin (G.phi_lattice_hom_def.M + 1)) :
    lift_chart_to_prime hπ ι G hG j ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (G.phi_lattice_hom_def.adjoin_subalgebra j))) := by
  rw [← Category.assoc, lift_chart_composes_to_original, lift_chart_morphism, Category.assoc, hf, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

theorem lift_chart_covers_target {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.adjoin_subalgebra b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (G : span_structure Y) (hG : ∀ b, ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J (ι b) = Ideal.span (Set.range (G.a b)))
    (hcov : ∀ x : X, ∃ b q, (ι b).base q = x) (x' : X') :
    ∃ j q, (lift_chart_to_prime hπ ι G hG j).base q = x' := by
  have : ∀ b, IsOpenImmersion (ι b) := hopen
  obtain ⟨i, q, hq⟩ := hcov (π.base x')
  have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
  obtain ⟨l, W, applied, hW, hxW, hC, -⟩ := existence_of_nonvanishing_divisor_index hπ (hG i) hx
  have tr : ∀ (i' : Fin (Y.M + 1)) (l' : Fin (G.R + 1)) (j : Fin (G.phi_lattice_hom_def.M + 1))
      (_ : G.fst_component j = i') (_ : G.snd_component j = l') (hW' : W ≤ π ⁻¹ᵁ (ι i' ''ᵁ ⊤)),
      divisibility_condition_on_sections π (ι i') (G.a i') l' W hW' → ∃ q, (lift_chart_to_prime hπ ι G hG j).base q = x' := by
    intro i' l' j hj1 hj2 hW' hC'
    subst hj1 hj2
    exact ⟨_, (point_lifts_through_spec_map hπ (G.Y_set_le_G_set j) (hG _) _ (G.ratio_in_G_set j) _
      (fun m => G.a_ratio_property _ _ _) (G.G_set_in_adjoin j) (covering_matrix_entry_nonzero G _ _)
      (lift_chart_composes_to_original hπ ι G hG j) applied hW' hC' hxW).choose_spec⟩
  exact ⟨_, tr i l (G.index (i, l)) (by simp) (by simp) hW hC⟩

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting
