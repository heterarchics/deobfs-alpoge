import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_structure_morphism
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.scheme_open_cover_reduced
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

structure tale_pair_structure (k : Type u) [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData)
    (H₁ H₂ : P.IdealSheafData) (pt : P) where
  W : Scheme.{u}
  f₁ : W ⟶ P
  f₂ : W ⟶ P
  w : W
  [is_affine_open_4 : IsAffine W]
  [etale_f1 : Etale f₁]
  [h_etale_4 : Etale f₂]
  [h_locally_finite_type_19 : LocallyOfFiniteType (f₁ ≫ p)]
  base_map : f₁.base w = pt
  base_map_to_pt : f₂.base w = pt
  h_comap_eq_4 : A.comap f₁ = A.comap f₂
  comap_eq_2 : H₁.comap f₁ = H₂.comap f₂
  comap_eq_3 : ∀ J ∈ N, J.comap f₁ = J.comap f₂
  comp_p : f₁ ≫ p = f₂ ≫ p
  tale_pair_field :
    (@iterate_ideal_sheaf_op k _ _ W (f₁ ≫ p) h_locally_finite_type_19 (A.comap f₁) μ).subschemeι ≫ f₁ =
      (@iterate_ideal_sheaf_op k _ _ W (f₁ ≫ p) h_locally_finite_type_19 (A.comap f₁) μ).subschemeι ≫ f₂

private theorem ideal_eq_of_map_eq_retraction {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (τ : S →+* R) (h_tau_fixes_map : τ.comp σ = RingHom.id R)
    {A B : Ideal R} (is_unit_preserved_under_ring_map : Ideal.map σ A = Ideal.map σ B) : A = B := by
  have h2 := congrArg (Ideal.map τ) is_unit_preserved_under_ring_map
  rwa [Ideal.map_map, Ideal.map_map, h_tau_fixes_map, Ideal.map_id, Ideal.map_id] at h2

theorem ideal_sheaf_local_to_global {X : Scheme.{u}} {ι : Type u} (Y : ι → Scheme.{u})
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : (⋃ i, Set.range ⇑(f i).base) = Set.univ)
    (I J : X.IdealSheafData) (h : ∀ i, I.comap (f i) = J.comap (f i)) : I = J := by
  have key : ∀ x : X, stalk_ideal I x = stalk_ideal J x := by
    intro x
    have hx : x ∈ (⋃ i, Set.range ⇑(f i).base) := by
      rw [hcov]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy⟩ := Set.mem_range.mp hi
    subst hy
    have hiso : IsIso ((f i).stalkMap y) := inferInstance
    have hinv : (inv ((f i).stalkMap y)).hom.comp ((f i).stalkMap y).hom
        = RingHom.id (X.presheaf.stalk ((f i).base y)) := by
      rw [← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id]
    have is_unit_preserved_under_ring_map : Ideal.map ((f i).stalkMap y).hom (stalk_ideal I ((f i).base y))
        = Ideal.map ((f i).stalkMap y).hom (stalk_ideal J ((f i).base y)) := by
      rw [← ideal_sheaf_comap_stalk_eq (f i) I y, ← ideal_sheaf_comap_stalk_eq (f i) J y, h i]
    exact ideal_eq_of_map_eq_retraction _ _ hinv is_unit_preserved_under_ring_map
  refine le_antisymm ?_ ?_
  · exact (ideal_sheaf_le_iff_pointwise I J).mpr fun x => le_of_eq (key x)
  · exact (ideal_sheaf_le_iff_pointwise J I).mpr fun x => le_of_eq (key x).symm

private theorem comap_equals_kernel_of_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    I.comap f = Scheme.Hom.ker (Limits.pullback.fst f I.subschemeι) := rfl

open CategoryTheory.Limits in
private theorem sigma_injections_cover_coproduct {ι : Type u} (X : ι → Scheme.{u}) :
    (⋃ i, Set.range ⇑(Sigma.ι X i).base) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk X).surjective x
  have hx' : (Sigma.ι X i).base y = x := by simpa using hx
  exact Set.mem_iUnion.mpr ⟨i, ⟨y, hx'⟩⟩

private theorem ideal_sheaf_data_well_defined_on_equal_data (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p q : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (hpq : p = q) (r : ℕ)
    (I J : X.IdealSheafData) (hIJ : I = J) :
    iterated_integral_closure k p r I = iterated_integral_closure k q r J := by
  subst hpq
  subst hIJ
  rfl

private theorem morphism_equal_on_covering_is_unique {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hcov : ∀ x : ↥X, ∃ i, x ∈ U i) {Q : Scheme.{u}} (a b : X ⟶ Q)
    (hab : ∀ i, (U i).ι ≫ a = (U i).ι ≫ b) : a = b := by
  have hc : ∀ x : ↥X, ∃ i, ∃ y : ↥((U i).toScheme), ((U i).ι).base y = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  exact Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers ι (fun i => (U i).toScheme) (fun i => (U i).ι) hc) a b
    (fun i => hab i)

open CategoryTheory.Limits in
private theorem morphism_equal_on_coproduct_covering {ι : Type u} (def_bounded_approximation_arrays_2 : ι → Scheme.{u})
    {Q : Scheme.{u}} (M : (∐ def_bounded_approximation_arrays_2).IdealSheafData) (a b : (∐ def_bounded_approximation_arrays_2) ⟶ Q)
    (h : ∀ i, (M.comap (Sigma.ι def_bounded_approximation_arrays_2 i)).subschemeι ≫ Sigma.ι def_bounded_approximation_arrays_2 i ≫ a
            = (M.comap (Sigma.ι def_bounded_approximation_arrays_2 i)).subschemeι ≫ Sigma.ι def_bounded_approximation_arrays_2 i ≫ b) :
    M.subschemeι ≫ a = M.subschemeι ≫ b := by
  refine morphism_equal_on_covering_is_unique
    (fun i => M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange) ?_ _ _ ?_
  · intro x
    have hx : M.subschemeι.base x ∈ (⋃ i, Set.range ⇑(Sigma.ι def_bounded_approximation_arrays_2 i).base) := by
      rw [sigma_injections_cover_coproduct]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  · intro i
    have hrange : Set.range ⇑((M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).ι
          ≫ M.subschemeι).base ⊆ Set.range ⇑(Sigma.ι def_bounded_approximation_arrays_2 i).base := by
      rintro y ⟨z, rfl⟩
      exact z.2
    obtain ⟨α, hα⟩ : ∃ α : (M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).toScheme ⟶ def_bounded_approximation_arrays_2 i,
        α ≫ Sigma.ι def_bounded_approximation_arrays_2 i
          = (M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).ι ≫ M.subschemeι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩
    obtain ⟨β, hβ⟩ : ∃ β : (M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).toScheme
          ⟶ pullback (Sigma.ι def_bounded_approximation_arrays_2 i) M.subschemeι,
        β ≫ pullback.fst (Sigma.ι def_bounded_approximation_arrays_2 i) M.subschemeι = α :=
      ⟨pullback.lift α ((M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).ι) hα,
        pullback.lift_fst _ _ _⟩
    have existence_of_differentiable_determinant_function : Scheme.Hom.ker ((M.comap (Sigma.ι def_bounded_approximation_arrays_2 i)).subschemeι)
        ≤ Scheme.Hom.ker (pullback.fst (Sigma.ι def_bounded_approximation_arrays_2 i) M.subschemeι) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_of_eq (comap_equals_kernel_of_pullback (Sigma.ι def_bounded_approximation_arrays_2 i) M)
    obtain ⟨u, hu⟩ : ∃ u : pullback (Sigma.ι def_bounded_approximation_arrays_2 i) M.subschemeι
          ⟶ (M.comap (Sigma.ι def_bounded_approximation_arrays_2 i)).subscheme,
        u ≫ (M.comap (Sigma.ι def_bounded_approximation_arrays_2 i)).subschemeι
          = pullback.fst (Sigma.ι def_bounded_approximation_arrays_2 i) M.subschemeι :=
      ⟨IsClosedImmersion.lift _ _ existence_of_differentiable_determinant_function, IsClosedImmersion.lift_fac _ _ existence_of_differentiable_determinant_function⟩
    have algebra_map_stalk : (M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).ι ≫ M.subschemeι
        = (β ≫ u) ≫ ((M.comap (Sigma.ι def_bounded_approximation_arrays_2 i)).subschemeι ≫ Sigma.ι def_bounded_approximation_arrays_2 i) := by
      simp only [Category.assoc]
      rw [← Category.assoc u, hu, ← Category.assoc, hβ, hα]
    have e1 : ((M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).ι ≫ M.subschemeι) ≫ a
        = ((M.subschemeι ⁻¹ᵁ (Sigma.ι def_bounded_approximation_arrays_2 i).opensRange).ι ≫ M.subschemeι) ≫ b := by
      rw [algebra_map_stalk]
      simp only [Category.assoc]
      rw [h i]
    simpa only [Category.assoc] using e1

open CategoryTheory.Limits in
private theorem local_etale_covering_with_compatible_ideal_sheaves {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    {ι : Type u} [Finite ι] (adjoin_element_of_sequence : ι → ↥P)
    (c : ∀ i, tale_pair_structure k p A μ N H₁ H₂ (adjoin_element_of_sequence i))
    (hcov : ideal_sheaf_vanishing_set A μ ⊆ ⋃ i, (Set.range ⇑(c i).f₁.base ∩ Set.range ⇑(c i).f₂.base)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_intro_135 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      ideal_sheaf_vanishing_set A μ ⊆ Set.range ⇑g₁.base ∧
      ideal_sheaf_vanishing_set A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@iterate_ideal_sheaf_op k _ _ V (g₁ ≫ p) h_intro_135 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@iterate_ideal_sheaf_op k _ _ V (g₁ ≫ p) h_intro_135 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have affine_open_image : ∀ i, IsAffine (c i).W := fun i => (c i).is_affine_open_4
  have all_etale : ∀ i, Etale (c i).f₁ := fun i => (c i).etale_f1
  have h_etale : ∀ i, Etale (c i).f₂ := fun i => (c i).h_etale_4
  have h_locally_finite_type_12 : ∀ i, LocallyOfFiniteType ((c i).f₁ ≫ p) := fun i => (c i).h_locally_finite_type_19
  have open_immersion_iso : ∀ i, IsOpenImmersion (Sigma.ι (fun j => (c j).W) i) := fun i => inferInstance
  have h_affine_open_4 : IsAffine (∐ fun i => (c i).W) := inferInstance
  have he₁ : Etale (Sigma.desc fun i => (c i).f₁) :=
    etale_sigma_desc (fun i => (c i).f₁) fun i => (c i).etale_f1
  have he₂ : Etale (Sigma.desc fun i => (c i).f₂) :=
    etale_sigma_desc (fun i => (c i).f₂) fun i => (c i).h_etale_4
  have h_intro_135 : LocallyOfFiniteType ((Sigma.desc fun i => (c i).f₁) ≫ p) := inferInstance
  have h_compact_space : CompactSpace ↥(∐ fun i => (c i).W) := inferInstance
  have hss : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hqc : QuasiCompact ((Sigma.desc fun i => (c i).f₁) ≫ p) := by
    apply AlgebraicGeometry.quasi_compact_of_subsingleton_target
  refine ⟨∐ (fun i => (c i).W), Sigma.desc (fun i => (c i).f₁), Sigma.desc (fun i => (c i).f₂),
    he₁, he₂, hqc, h_intro_135, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    simp only [← Category.assoc, Sigma.ι_desc]
    exact (c i).comp_p
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.1
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₁).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.2
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₂).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · refine ideal_sheaf_local_to_global (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (sigma_injections_cover_coproduct _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).h_comap_eq_4
  · refine ideal_sheaf_local_to_global (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (sigma_injections_cover_coproduct _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_eq_2
  · refine List.map_congr_left fun J left_kernel_of_one_minus_eps => ?_
    refine ideal_sheaf_local_to_global (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (sigma_injections_cover_coproduct _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_eq_3 J left_kernel_of_one_minus_eps
  · have combined_geometry_hyp : ∀ i, (@iterate_ideal_sheaf_op k _ _ (∐ fun j => (c j).W)
          ((Sigma.desc fun j => (c j).f₁) ≫ p) h_intro_135
          (A.comap (Sigma.desc fun j => (c j).f₁)) μ).comap (Sigma.ι (fun j => (c j).W) i)
        = @iterate_ideal_sheaf_op k _ _ (c i).W ((c i).f₁ ≫ p) (h_locally_finite_type_12 i) (A.comap (c i).f₁) μ := by
      intro i
      rw [iterate_ideal_sheaf_op_unfold, iterate_ideal_sheaf_op_unfold,
        ← smooth_rank_stratification_comap k ((Sigma.desc fun j => (c j).f₁) ≫ p)
          (Sigma.ι (fun j => (c j).W) i) (μ - 1) (A.comap (Sigma.desc fun j => (c j).f₁))]
      refine ideal_sheaf_data_well_defined_on_equal_data k _ _ ?_ (μ - 1) _ _ ?_
      · rw [← Category.assoc, Sigma.ι_desc]
      · rw [← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    refine morphism_equal_on_coproduct_covering _ _ _ _ fun i => ?_
    rw [combined_geometry_hyp i, Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).tale_pair_field

theorem global_etale_covering_with_compatible_ideal_sheaves (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (A : P.IdealSheafData) (μ : ℕ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hloc : ∀ pt ∈ ideal_sheaf_vanishing_set A μ, Nonempty (tale_pair_structure k p A μ N H₁ H₂ pt)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_intro_135 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      ideal_sheaf_vanishing_set A μ ⊆ Set.range ⇑g₁.base ∧
      ideal_sheaf_vanishing_set A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@iterate_ideal_sheaf_op k _ _ V (g₁ ≫ p) h_intro_135 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@iterate_ideal_sheaf_op k _ _ V (g₁ ≫ p) h_intro_135 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have spec_compact : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have next_witness : CompactSpace ↥P := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  have hcomp : IsCompact (ideal_sheaf_vanishing_set A μ) := (order_locus_is_closed k p A μ).isCompact
  have c : ∀ x : ↥(ideal_sheaf_vanishing_set A μ), tale_pair_structure k p A μ N H₁ H₂ x.1 :=
    fun x => Classical.choice (hloc x.1 x.2)
  have hopen : ∀ x : ↥(ideal_sheaf_vanishing_set A μ),
      IsOpen (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro x
    have := (c x).etale_f1
    have := (c x).h_etale_4
    exact (c x).f₁.isOpenMap.isOpen_range.inter (c x).f₂.isOpenMap.isOpen_range
  have h_ball_subset_7 : ideal_sheaf_vanishing_set A μ ⊆ ⋃ x : ↥(ideal_sheaf_vanishing_set A μ),
      (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).base_map⟩,
      ⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).base_map_to_pt⟩⟩⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ↥(ideal_sheaf_vanishing_set A μ) => Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base)
    hopen h_ball_subset_7
  refine local_etale_covering_with_compatible_ideal_sheaves p A μ N H₁ H₂
    (fun i : {x : ↥(ideal_sheaf_vanishing_set A μ) // x ∈ T} => (i.1 : ↥P)) (fun i => c i.1) ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨h_prod_ne_zero, hmem⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x, h_prod_ne_zero⟩, hmem⟩

end ideal_sheaf_smooth_resolution
