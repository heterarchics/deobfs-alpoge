import Mathlib
import Background.blowup_factorization
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem is_preirreducible_of_image {α : Type u} [TopologicalSpace α] {s : Set α}
    {T : Set s} (h : IsPreirreducible (Subtype.val '' T)) : IsPreirreducible T := by
  intro u v hu frame_derivative_formula h_mem_filter h_moller_condition
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp frame_derivative_formula
  obtain ⟨a, h_26, hau⟩ := h_mem_filter
  obtain ⟨b, h_ball_bound_2, hbv⟩ := h_moller_condition
  obtain ⟨w, ⟨t, htT, rfl⟩, hwu, hwv⟩ :=
    h u' v' hu' hv' ⟨(a : α), ⟨a, h_26, rfl⟩, hau⟩ ⟨(b : α), ⟨b, h_ball_bound_2, rfl⟩, hbv⟩
  exact ⟨t, htT, hwu, hwv⟩

private theorem prime_ideal_of_surjective_on_affine_open {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (P : PrimeSpectrum Γ(X, V)) :
    ∃ hz : hV.fromSpec.base P ∈ V, hV.primeIdealOf ⟨hV.fromSpec.base P, hz⟩ = P := by
  have hz : hV.fromSpec.base P ∈ V := by
    have h : hV.fromSpec.base P ∈ Set.range hV.fromSpec.base := ⟨P, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨hz, hV.fromSpec.isOpenEmbedding.injective ?_⟩
  rw [hV.fromSpec_primeIdealOf]

private theorem mem_support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution {X : Scheme.{u}} (I : X.IdealSheafData)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra ↑Γ(X, V) ↑(X.presheaf.stalk x) :=
    RingHom.toAlgebra (X.presheaf.germ V x hx).hom
  have : IsLocalization.AtPrime ↑(X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hcomap : Ideal.comap (X.presheaf.germ V x hx).hom
      (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
      = (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    have h := IsLocalization.AtPrime.under_maximalIdeal (R := ↑Γ(X, V))
      (S := ↑(X.presheaf.stalk x)) (I := (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
    exact h
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_germ_image I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I.ideal ⟨V, hV⟩ ≤ J) hcomap)

private theorem vanishing_ideal_le_prime_at_point {X : Scheme.{u}} (Z : Closeds ↥X)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) (h_is_integral_17 : x ∈ (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      = PrimeSpectrum.vanishingIdeal (hV.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
  intro f hf
  rw [heq, PrimeSpectrum.mem_vanishingIdeal] at hf
  refine hf (hV.primeIdealOf ⟨x, hx⟩) ?_
  have : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ (Z : Set ↥X)
  rw [this]
  exact h_is_integral_17

private theorem support_subset_implies_le_vanishing {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have key : ∀ U : X.affineOpens,
      I.ideal U ≤ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    intro U f hf
    have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
        = PrimeSpectrum.vanishingIdeal (U.2.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
    rw [heq, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    obtain ⟨hz, element_in_b⟩ := prime_ideal_of_surjective_on_affine_open U.2 P
    have hzs : U.2.fromSpec.base P ∈ I.support := h hP
    rw [mem_support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution I U.2 hz, element_in_b] at hzs
    exact hzs hf
  exact key

structure maximal_irreducible_in_support {X : Scheme.{u}} (D : X.IdealSheafData) (C : Set X) : Prop where
  isIrreducible : IsIrreducible C
  maximal : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C
  h_subset_support : C ⊆ (D.support : Set X)

namespace maximal_irreducible_in_support

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem is_closed_step_in_domain (hC : maximal_irreducible_in_support D C) : IsClosed C :=
  maximal_irreducible_subset_support_is_closed D hC.isIrreducible hC.h_subset_support hC.maximal

theorem maximal_irreducible_is_closure_of_generic (hC : maximal_irreducible_in_support D C) :
    closure {hC.isIrreducible.genericPoint} = C :=
  hC.isIrreducible.isGenericPoint_genericPoint hC.is_closed_step_in_domain

theorem generic_point_in_nonempty_open (hC : maximal_irreducible_in_support D C) :
    hC.isIrreducible.genericPoint ∈ C := by
  have h : hC.isIrreducible.genericPoint ∈ closure {hC.isIrreducible.genericPoint} :=
    subset_closure (Set.mem_singleton _)
  rwa [hC.maximal_irreducible_is_closure_of_generic] at h

theorem generic_point_specializes_to_member (hC : maximal_irreducible_in_support D C) {x : X} (hx : x ∈ C) :
    hC.isIrreducible.genericPoint ⤳ x := by
  refine specializes_iff_mem_closure.mpr ?_
  rw [hC.maximal_irreducible_is_closure_of_generic]
  exact hx

theorem generic_point_in_support (hC : maximal_irreducible_in_support D C) :
    hC.isIrreducible.genericPoint ∈ (D.support : Set X) :=
  hC.h_subset_support hC.generic_point_in_nonempty_open

end maximal_irreducible_in_support

theorem exists_open_covering_set_at_point {X : Scheme.{u}} (D : X.IdealSheafData) (x : X)
    (hx : x ∈ (D.support : Set X)) :
    ∃ C : Set X, maximal_irreducible_in_support D C ∧ x ∈ C := by
  have hchain : ∀ c ⊆ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)}, ∀ s ∈ c, s ⊆ ub := by
    intro c imag_lower_bound hch kernel_nonzero
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht⟩ := kernel_nonzero
      obtain ⟨y, hy⟩ := (imag_lower_bound ht).1.nonempty
      exact ⟨y, t, ht, hy⟩
    · rintro u v hu frame_derivative_formula ⟨y, ⟨q, hq, fr_implies_property⟩, h_y_le_u_sq⟩ ⟨z, ⟨r, hr, hzr⟩, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩
      rcases hch.total hq hr with h | h
      · obtain ⟨w, hw, weight_result⟩ := (imag_lower_bound hr).1.2 u v hu frame_derivative_formula ⟨y, h fr_implies_property, h_y_le_u_sq⟩ ⟨z, hzr, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩
        exact ⟨w, ⟨r, hr, hw⟩, weight_result⟩
      · obtain ⟨w, hw, weight_result⟩ := (imag_lower_bound hq).1.2 u v hu frame_derivative_formula ⟨y, fr_implies_property, h_y_le_u_sq⟩ ⟨z, h hzr, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩
        exact ⟨w, ⟨q, hq, hw⟩, weight_result⟩
    · exact Set.sUnion_subset fun t ht => (imag_lower_bound ht).2
  obtain ⟨m, hxm, hm⟩ := zorn_subset_nonempty
    {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)} hchain {x}
    ⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr hx⟩
  exact ⟨m, ⟨hm.1.1, fun C' hC' h_intro_cond h_minimality_cond =>
    Set.Subset.antisymm (hm.2 ⟨hC', h_minimality_cond⟩ h_intro_cond) h_intro_cond, hm.1.2⟩, hxm rfl⟩

theorem finite_collection_of_distinguished_sets {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace ↥X]
    (D : X.IdealSheafData) :
    {C : Set X | maximal_irreducible_in_support D C}.Finite := by
  have hfin : (irreducibleComponents ↥((D.support : Set X))).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_zero_locus_prop : ∀ C ∈ {C : Set X | maximal_irreducible_in_support D C},
      (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) ∈
        irreducibleComponents ↥((D.support : Set X)) := by
    intro C hC
    have h_c_subset_support : C ⊆ (D.support : Set X) := hC.h_subset_support
    have h_placeholder_3 :
        (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) : Set ↥X) = C :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h_c_subset_support)
    have hirr : IsIrreducible (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) := by
      obtain ⟨y, hy⟩ := hC.isIrreducible.nonempty
      refine ⟨⟨⟨y, h_c_subset_support hy⟩, hy⟩, ?_⟩
      apply is_preirreducible_of_image
      rw [h_placeholder_3]
      exact hC.isIrreducible.2
    refine ⟨hirr, ?_⟩
    intro T' hT' hle
    have h1 : IsIrreducible (Subtype.val '' T' : Set ↥X) :=
      hT'.image _ continuous_subtype_val.continuousOn
    have h2 : (Subtype.val '' T' : Set ↥X) ⊆ (D.support : Set X) := by
      rintro _ ⟨t, _, rfl⟩
      exact t.2
    have h3 : C ⊆ (Subtype.val '' T' : Set ↥X) := by
      rw [← h_placeholder_3]
      exact Set.image_mono hle
    have h4 := hC.maximal _ h1 h3 h2
    intro t ht
    have hmem : (t : ↥X) ∈ C := by rw [← h4]; exact ⟨t, ht, rfl⟩
    exact hmem
  have hsub : (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X)))) ''
      {C : Set X | maximal_irreducible_in_support D C} ⊆ irreducibleComponents ↥((D.support : Set X)) := by
    rintro _ ⟨C, hC, rfl⟩
    exact h_zero_locus_prop C hC
  have hinj : Set.InjOn (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))))
      {C : Set X | maximal_irreducible_in_support D C} := by
    intro C1 h1 galois_ring_of_integers h2 heq
    have e1 :
        (Subtype.val '' (Subtype.val ⁻¹' C1 : Set ↥((D.support : Set X))) : Set ↥X) = C1 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h1.h_subset_support)
    have e2 :
        (Subtype.val '' (Subtype.val ⁻¹' galois_ring_of_integers : Set ↥((D.support : Set X))) : Set ↥X) = galois_ring_of_integers :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h2.h_subset_support)
    rw [← e1, ← e2]
    exact congrArg (Set.image Subtype.val) heq
  exact Set.Finite.of_finite_image (hfin.subset hsub) hinj

theorem stalk_ideal_nontrivial {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : gen_generic_preservation I) (x : X) : stalk_ideal I x ≠ ⊥ := by
  intro hbot
  rw [ideal_sheaf_avoids_irreducible_components_iff] at hI
  refine hI (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x) ?_
  have h_irred_component_2 : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have h_irred_component_closed : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  have hgen : closure {h_irred_component_2.genericPoint} = irreducibleComponent x :=
    h_irred_component_2.isGenericPoint_genericPoint h_irred_component_closed
  have hspec : h_irred_component_2.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hgen]
    exact mem_irreducibleComponent
  obtain ⟨V, hxV⟩ := Scheme.exists_affine_open_containing_point_v2 x
  have h_generic_point_in_open : h_irred_component_2.genericPoint ∈ (V : X.Opens) := hspec.mem_open (V : X.Opens).isOpen hxV
  have ideal_map_stalk : CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) h_irred_component_2.genericPoint h_generic_point_in_open)
      = (CommRingCat.Hom.hom (X.presheaf.stalkSpecializes hspec)).comp
        (CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) x hxV)) := by
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have stalk_ideal_trivial : stalk_ideal I h_irred_component_2.genericPoint = ⊥ := by
    rw [stalk_ideal_eq_germ_image I h_irred_component_2.genericPoint V h_generic_point_in_open, ideal_map_stalk, ← Ideal.map_map,
      ← stalk_ideal_eq_germ_image I x V hxV, hbot, Ideal.map_bot]
  have hbt : (⊥ : Ideal ↑(X.presheaf.stalk h_irred_component_2.genericPoint)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ↑(X.presheaf.stalk h_irred_component_2.genericPoint)) ∈
        (⊥ : Ideal ↑(X.presheaf.stalk h_irred_component_2.genericPoint)) := by
      rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hmem : h_irred_component_2.genericPoint ∈ I.support :=
    (mem_support_iff_stalk_ne_top I _).mpr (by rw [stalk_ideal_trivial]; exact hbt)
  calc irreducibleComponent x = closure {h_irred_component_2.genericPoint} := hgen.symm
    _ ⊆ closure ((I.support : Set ↥X)) :=
        closure_mono (Set.singleton_subset_iff.mpr hmem)
    _ = (I.support : Set ↥X) := I.support.isClosed.closure_eq

theorem stalk_ideal_proper {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I) (x : X) : ideal_sheaf_order I x ≠ ⊤ :=
  multiplicity_ne_top_of_stalk_ne_bot I x (stalk_ideal_nontrivial I hI x)

private theorem vanishing_ideal_equals_D_on_affine_open {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (D : X.IdealSheafData) {C : Set ↥X} (h_is_closed_9 : IsClosed C)
    (h_c_subset_support : C ⊆ (D.support : Set ↥X))
    {W : X.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : tale_chart_data p W n) (S : Finset (Fin n))
    (hD : ideal_sheaf_data_restrict D W = c.pullback_ideal S)
    (h_lex_group_def : ∀ y : ↥X, y ∈ W → y ∈ (D.support : Set ↥X) → y ∈ C) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_is_closed_9⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
      = D.ideal ⟨W, hW⟩ := by
  refine le_antisymm ?_ ?_
  · have delta_bound_hypothesis : (D.ideal ⟨W, hW⟩).IsRadical :=
      radical_from_chart_condition p hW c D S hD
    have left_kernel_of_one_minus_eps : D.ideal ⟨W, hW⟩ = sInf {P : Ideal Γ(X, W) | D.ideal ⟨W, hW⟩ ≤ P ∧ P.IsPrime} := by
      rw [← Ideal.radical_eq_sInf, delta_bound_hypothesis.radical]
    rw [left_kernel_of_one_minus_eps]
    refine le_sInf ?_
    rintro P ⟨h_subset_span, hPprime⟩
    obtain ⟨hz, element_in_b⟩ := prime_ideal_of_surjective_on_affine_open hW ⟨P, hPprime⟩
    have hzs : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ D.support := by
      rw [mem_support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution D hW hz, element_in_b]
      exact h_subset_span
    have hzC : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ C := h_lex_group_def _ hz hzs
    have h_aux_7 : (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_is_closed_9⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
        ≤ (hW.primeIdealOf ⟨_, hz⟩).asIdeal :=
      vanishing_ideal_le_prime_at_point (⟨C, h_is_closed_9⟩ : Closeds ↥X) hW hz hzC
    rw [element_in_b] at h_aux_7
    exact h_aux_7
  · exact support_subset_implies_le_vanishing D (⟨C, h_is_closed_9⟩ : Closeds ↥X) h_c_subset_support ⟨W, hW⟩

namespace maximal_irreducible_in_support

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem generic_point_stalk_proper [IsLocallyNoetherian X] (hC : maximal_irreducible_in_support D C)
    (I : X.IdealSheafData) (hI : gen_generic_preservation I) :
    ideal_sheaf_order I hC.isIrreducible.genericPoint ≠ ⊤ :=
  stalk_ideal_proper I hI hC.isIrreducible.genericPoint

variable {k : Type u} [Field k]

theorem disjoint_divisor_support {C' : Set X} (hC : maximal_irreducible_in_support D C) (hC' : maximal_irreducible_in_support D C')
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    (kernel_nonzero : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro y h_c_exists_3 h_intro_var_51
  apply kernel_nonzero
  obtain ⟨V, hV, hyV, h_generic_point_in_open, n, c, j, hD, hspec, h_orthogonal_nilpotent_2, exists_orthogonal_nilpotent_element⟩ :=
    local_structure_at_generic_point p D hloc hC.isIrreducible hC.h_subset_support hC.maximal y h_c_exists_3
  have h_substitution_equiv_2 : hC'.isIrreducible.genericPoint ⤳ y := hC'.generic_point_specializes_to_member h_intro_var_51
  have h_gen_pt_mem : hC'.isIrreducible.genericPoint ∈ V := h_substitution_equiv_2.mem_open V.isOpen hyV
  have h_generic_in_support : hC'.isIrreducible.genericPoint ∈ D.support := hC'.generic_point_in_support
  have sep_poly_cond : ∀ P : Ideal Γ(X, V), P.IsPrime → c.mv_polynomial_var_image j ∈ P →
      P ≤ (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_gen_pt_mem⟩).asIdeal →
      P = (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_gen_pt_mem⟩).asIdeal := by
    intro P hP hypothesis_name hle
    obtain ⟨hz, element_in_b⟩ := prime_ideal_of_surjective_on_affine_open hV ⟨P, hP⟩
    have hzs : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ D.support := by
      rw [mem_support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution D hV hz, element_in_b]
      rw [c.ideal_sheaf_data_span hV D {j} hD, Ideal.span_le]
      rintro f ⟨i, hi, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      exact hypothesis_name
    have homogeneous_submodule_as_span : (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_gen_pt_mem⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact hle
    have h_base_specialization : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hC'.isIrreducible.genericPoint := by
      have h_submodule_map := homogeneous_submodule_as_span.map hV.fromSpec.base.hom.continuous
      rwa [hV.fromSpec_primeIdealOf] at h_submodule_map
    have hclo : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} = C' := by
      refine hC'.maximal _ isIrreducible_singleton.closure ?_ ?_
      · have h1 : {hC'.isIrreducible.genericPoint} ⊆
            closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} :=
          Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_base_specialization)
        have h2 := closure_mono h1
        rw [closure_closure] at h2
        rw [← hC'.maximal_irreducible_is_closure_of_generic]
        exact h2
      · have h3 : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))}
            ⊆ closure ((D.support : Set ↥X)) :=
          closure_mono (Set.singleton_subset_iff.mpr hzs)
        rwa [D.support.isClosed.closure_eq] at h3
    have hv_spec_in_c : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ C' := by
      rw [← hclo]; exact subset_closure (Set.mem_singleton _)
    have hzeq : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
        = hC'.isIrreducible.genericPoint :=
      (h_base_specialization.antisymm (hC'.generic_point_specializes_to_member hv_spec_in_c)).eq
    have hfin : hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_gen_pt_mem⟩
        = (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) := by
      rw [← element_in_b]
      congr 1
      exact Subtype.ext hzeq.symm
    exact (congrArg PrimeSpectrum.asIdeal hfin).symm
  have e1 := prime_ideal_eq_comap_stalk_ideal p hV c j D hD y
    hC.isIrreducible.genericPoint hyV h_generic_point_in_open hspec h_orthogonal_nilpotent_2 exists_orthogonal_nilpotent_element
  have e2 := prime_ideal_eq_comap_stalk_ideal p hV c j D hD y
    hC'.isIrreducible.genericPoint hyV h_gen_pt_mem h_substitution_equiv_2 h_generic_in_support sep_poly_cond
  have hP : hV.primeIdealOf ⟨hC.isIrreducible.genericPoint, h_generic_point_in_open⟩
      = hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_gen_pt_mem⟩ :=
    PrimeSpectrum.ext (e1.trans e2.symm)
  have h_cone_admissibility : hC.isIrreducible.genericPoint = hC'.isIrreducible.genericPoint := by
    have h := congrArg (fun q => hV.fromSpec.base q) hP
    simpa only [hV.fromSpec_primeIdealOf] using h
  rw [← hC.maximal_irreducible_is_closure_of_generic, ← hC'.maximal_irreducible_is_closure_of_generic, h_cone_admissibility]

theorem local_structure_at_point_in_distinguished_set [TopologicalSpace.NoetherianSpace ↥X] (hC : maximal_irreducible_in_support D C)
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (n : ℕ) (c : tale_chart_data p V n) (j : Fin n),
      ideal_sheaf_data_restrict D V = c.pullback_ideal {j} ∧
      (∀ y : X, y ∈ V → y ∈ (D.support : Set X) → y ∈ C) ∧
      (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X)).ideal ⟨V, hV⟩ = D.ideal ⟨V, hV⟩ ∧
      (∀ W : X.affineOpens, (↑W : X.Opens) ≤ V →
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X)).ideal W = D.ideal W) ∧
      (∀ y : X, y ∈ V →
        stalk_ideal (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X)) y = stalk_ideal D y) := by
  obtain ⟨U, hxU, n, c₀, hU⟩ := hloc x
  have hxs : x ∈ (D.support : Set X) := hC.h_subset_support hx
  have h_ideal_sheaf_6 : ∃ j : Fin n, ideal_sheaf_data_restrict D U = c₀.pullback_ideal {j} := by
    rcases hU with h | h
    · exact absurd hxs (support_avoid_open_with_trivial_ideal D U h x hxU)
    · exact h
  obtain ⟨j, h_mul_le_12⟩ := h_ideal_sheaf_6
  obtain ⟨B, b_exists_3, hxB, h_exists_7⟩ :
      ∃ B : Set ↥X, IsClosed B ∧ x ∉ B ∧
        ∀ y : ↥X, y ∈ (D.support : Set X) → y ∉ B → y ∈ C := by
    refine ⟨⋃ C'' ∈ {C'' : Set X | maximal_irreducible_in_support D C''} \ {C}, C'', ?_, ?_, ?_⟩
    · refine Set.Finite.isClosed_biUnion
        ((finite_collection_of_distinguished_sets D).subset Set.sdiff_subset) ?_
      intro C'' hC''
      exact hC''.1.is_closed_step_in_domain
    · intro hmem
      obtain ⟨C'', h_c''_mem, h_mem_proof_2⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp
        (hC.disjoint_divisor_support h_c''_mem.1 p hloc (fun h => h_c''_mem.2 h.symm)) hx h_mem_proof_2
    · intro y unique_derivation_implies_homogeneous_irreducibility h_choose_7
      obtain ⟨C'', open_cover_cond, covering_set_prop⟩ := exists_open_covering_set_at_point D y unique_derivation_implies_homogeneous_irreducibility
      by_cases h : C'' = C
      · exact h ▸ covering_set_prop
      · exact absurd (Set.mem_iUnion₂.mpr ⟨C'', ⟨open_cover_cond, h⟩, covering_set_prop⟩) h_choose_7
  have h_mem_open_set : x ∈ (⟨(U : Set ↥X) ∩ Bᶜ, U.isOpen.inter b_exists_3.isOpen_compl⟩ : X.Opens) :=
    ⟨hxU, hxB⟩
  obtain ⟨V, hxV, h_approx_bound_11⟩ := Scheme.exists_smaller_affine_open_contained_in_open h_mem_open_set
  have hVU : (V : X.Opens) ≤ U := fun y hy => (h_approx_bound_11 hy).1
  have bounded_analytic : ∀ y : ↥X, y ∈ (V : X.Opens) → y ∉ B := fun y hy => (h_approx_bound_11 hy).2
  have h_ideal_restrict_eq : ideal_sheaf_data_restrict D (V : X.Opens) = (c₀.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {j} :=
    section_restriction_compat hVU c₀ D {j} h_mul_le_12
  have h_module : ∀ y : X, y ∈ (V : X.Opens) → y ∈ (D.support : Set X) → y ∈ C :=
    fun y hy unique_derivation_implies_homogeneous_irreducibility => h_exists_7 y unique_derivation_implies_homogeneous_irreducibility (bounded_analytic y hy)
  have key : ∀ W : X.affineOpens, (W : X.Opens) ≤ (V : X.Opens) →
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.is_closed_step_in_domain⟩ : Closeds ↥X)).ideal W = D.ideal W := by
    intro W hWV
    have h_bound_14 : ideal_sheaf_data_restrict D (W : X.Opens)
        = ((c₀.restrict_embedding_to_smaller_subalgebra hVU).restrict_embedding_to_smaller_subalgebra hWV).pullback_ideal {j} :=
      section_restriction_compat hWV (c₀.restrict_embedding_to_smaller_subalgebra hVU) D {j} h_ideal_restrict_eq
    exact vanishing_ideal_equals_D_on_affine_open D hC.is_closed_step_in_domain hC.h_subset_support W.2
      ((c₀.restrict_embedding_to_smaller_subalgebra hVU).restrict_embedding_to_smaller_subalgebra hWV) {j} h_bound_14
      (fun y hy unique_derivation_implies_homogeneous_irreducibility => h_module y (hWV hy) unique_derivation_implies_homogeneous_irreducibility)
  refine ⟨(V : X.Opens), V.2, hxV, n, c₀.restrict_embedding_to_smaller_subalgebra hVU, j, h_ideal_restrict_eq, h_module, key V le_rfl, ?_, ?_⟩
  · intro W hWV
    exact key W hWV
  · intro y hy
    rw [stalk_ideal_eq_germ_image
        (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC.is_closed_step_in_domain⟩ : Closeds ↥X)) y V hy,
      stalk_ideal_eq_germ_image D y V hy, key V le_rfl]

theorem stalk_equality_on_distinguished_set [TopologicalSpace.NoetherianSpace ↥X]
    (hC : maximal_irreducible_in_support D C) (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    (x : X) (hx : x ∈ C) :
    stalk_ideal (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, hC.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X)) x = stalk_ideal D x := by
  obtain ⟨V, hV, hxV, n, c, j, -, -, -, -, h_stalk_ideal_eq⟩ := hC.local_structure_at_point_in_distinguished_set p hloc x hx
  exact h_stalk_ideal_eq x hxV

end maximal_irreducible_in_support

end ideal_sheaf_smooth_resolution
