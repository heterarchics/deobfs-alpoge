import Mathlib
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

theorem nonvanishing_stalk_is_open {X : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (J : X.IdealSheafData) :
    IsOpen {x : ↥X | stalk_ideal J x = (⊥ : Ideal (X.presheaf.stalk x))} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : stalk_ideal J x = (⊥ : Ideal (X.presheaf.stalk x)) := hx
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ (U : X.Opens) := by
    have h1 : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h1
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ : (J.ideal U).FG := IsNoetherian.noetherian (J.ideal U)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) x hxU).hom g = 0 := by
    intro g hg
    have h_sum_bound_7 : g ∈ J.ideal U := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hg)
    have hmem := germ_of_section_in_stalk_ideal J x U hxU h_sum_bound_7
    rw [hx'] at hmem
    simpa using hmem
  have exists_refinement_x : ∀ g : Γ(X, (U : X.Opens)), ∃ (W : X.Opens) (i : W ⟶ (U : X.Opens)),
      x ∈ W ∧ (g ∈ s → (X.presheaf.map i.op).hom g = 0) := by
    intro g
    by_cases hg : g ∈ s
    · obtain ⟨V, W_to_V_ring_hom, hxV, hi⟩ :=
        X.toLocallyRingedSpace.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
          (U : X.Opens) g ⟨x, hxU⟩ (house_zero_eq_zero_house_function_and_theta_polynomials g hg)
      exact ⟨V, W_to_V_ring_hom, hxV, fun _ => hi⟩
    · exact ⟨(U : X.Opens), 𝟙 _, hxU, fun h => absurd h hg⟩
  choose W i hxW hres using exists_refinement_x
  refine ⟨((U : X.Opens) : Set ↥X) ∩
      ⋂ g ∈ (s : Set Γ(X, (U : X.Opens))), ((W g : X.Opens) : Set ↥X), ?_, ?_, ?_⟩
  · rintro y ⟨hyU, hy_witness⟩
    have y_in_wg : ∀ g ∈ s, y ∈ W g := fun g hg =>
      Set.mem_iInter₂.mp hy_witness g (Finset.mem_coe.mpr hg)
    have log_bound_2 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) y hyU).hom g = 0 := by
      intro g hg
      have h3 : (X.presheaf.germ (W g) y (y_in_wg g hg)).hom
          ((X.presheaf.map (i g).op).hom g) = 0 := by
        rw [hres g hg, map_zero]
      exact (X.presheaf.germ_res_apply (i g) y (y_in_wg g hg) g).symm.trans h3
    show stalk_ideal J y = ⊥
    rw [stalk_ideal_eq_germ_image J y U hyU, ← le_bot_iff, Ideal.map_le_iff_le_comap, ← hs,
      Submodule.span_le]
    intro g hg
    have hg0 := log_bound_2 g (Finset.mem_coe.mp hg)
    have hmem : (X.presheaf.germ (U : X.Opens) y hyU).hom g ∈
        (⊥ : Ideal (X.presheaf.stalk y)) := by
      rw [hg0]
      exact Submodule.zero_mem _
    simpa using hmem
  · exact (TopologicalSpace.Opens.isOpen (U : X.Opens)).inter
      (Set.Finite.isOpen_biInter s.finite_toSet
        (fun g _ => TopologicalSpace.Opens.isOpen (W g)))
  · exact ⟨hxU, Set.mem_iInter₂.mpr (fun g _ => hxW g)⟩

private theorem locally_noetherian_of_condition (T : torsion_data.{u}) (hT : T.good_hypotheses) :
    AlgebraicGeometry.IsLocallyNoetherian T.scheme := by
  have := hT.locally_finite_type_13
  have : IsNoetherianRing T.base := inferInstance
  constructor
  intro U
  exact @noetherian_affine_section T.base _ _ T.scheme T.stratum_inclusion _ U
    (structure_morphism_algebra T.base T.stratum_inclusion U.1)
    (algebra_map_eq_structure_morphism T.base T.stratum_inclusion U.1)

private theorem stalk_ideal_nontrivial (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : T.scheme.IdealSheafData) (left_kernel_of_one_minus_eps : gen_generic_preservation J) (x : ↥T.scheme) :
    stalk_ideal J x ≠ ⊥ := by
  have := locally_noetherian_of_condition T hT
  intro hbot
  obtain ⟨y, h_c_exists_3, h_alg_map_mem_2⟩ := Set.not_subset.mp
    (left_kernel_of_one_minus_eps (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x))
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed ((J.support : Set ↥T.scheme)) := J.support.2
  obtain ⟨z, hzC, coordinate_satisfies_H, hz2⟩ :=
    hirr.2 {w : ↥T.scheme | stalk_ideal J w = ⊥} ((J.support : Set ↥T.scheme)ᶜ)
      (nonvanishing_stalk_is_open J) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isOpen_compl
      ⟨x, mem_irreducibleComponent, hbot⟩ ⟨y, h_c_exists_3, h_alg_map_mem_2⟩
  have stalk_ideal_is_bot : stalk_ideal J z = ⊥ := coordinate_satisfies_H
  have h_integrally_bounded : stalk_ideal J z = ⊤ := by
    by_contra kernel_nonzero
    exact hz2 ((mem_support_iff_stalk_ne_top J z).2 kernel_nonzero)
  have h1 : (1 : T.scheme.presheaf.stalk z) ∈ (⊥ : Ideal (T.scheme.presheaf.stalk z)) := by
    rw [← stalk_ideal_is_bot, h_integrally_bounded]
    exact Submodule.mem_top
  rw [Ideal.mem_bot] at h1
  exact one_ne_zero h1

theorem stalk_bounded_under_condition (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : T.scheme.IdealSheafData) (left_kernel_of_one_minus_eps : gen_generic_preservation J) :
    ∃ B : ℕ, ∀ x : ↥T.scheme, ideal_sheaf_order J x ≤ (B : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have := hT.locally_finite_type_13
  have := locally_noetherian_of_condition T hT
  have hfin : ∀ x : ↥T.scheme, ideal_sheaf_order J x ≠ ⊤ := fun x =>
    multiplicity_ne_top_of_stalk_ne_bot J x
      (stalk_ideal_nontrivial T hT J left_kernel_of_one_minus_eps x)
  have hclosed : ∀ m : ℕ, IsClosed (ideal_sheaf_vanishing_set J m) := fun m =>
    order_locus_is_closed T.base T.stratum_inclusion J m
  have hspec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of T.base))) := by
    simp
  have h_compact_2 : IsCompact (Set.univ : Set ↥T.scheme) := by
    have h := hT.quasi_compact_hyp.isCompact_preimage Set.univ isOpen_univ hspec
    simpa using h
  have hempty : (Set.univ : Set ↥T.scheme) ∩ (⋂ m : ℕ, ideal_sheaf_vanishing_set J m) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, -, hx⟩
    have hx' := Set.mem_iInter.mp hx
    have h1 : ∀ m : ℕ, (m : ℕ∞) ≤ ideal_sheaf_order J x := fun m => (ideal_sheaf_vanishing_set_mem J m x).1 (hx' m)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ideal_sheaf_order J x = (n : ℕ∞) :=
      ⟨(ideal_sheaf_order J x).toNat, (ENat.natCast_toNat (hfin x)).symm⟩
    have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by
      rw [← hn]
      exact h1 (n + 1)
    have h4 : n + 1 ≤ n := by exact_mod_cast h3
    omega
  obtain ⟨u, hu⟩ := h_compact_2.elim_finite_subfamily_closed (fun m : ℕ => ideal_sheaf_vanishing_set J m) hclosed
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have h_vanish_empty : ¬ ((Set.univ : Set ↥T.scheme) ∩ ⋂ i ∈ u, ideal_sheaf_vanishing_set J i).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact Set.disjoint_iff_inter_eq_empty.mp hu
  refine ⟨u.sup id, fun x => ?_⟩
  have not_in_vanishing : x ∉ ideal_sheaf_vanishing_set J (u.sup id) := by
    intro hx
    refine h_vanish_empty ⟨x, Set.mem_univ x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact ideal_sheaf_vanishing_antitone J (Finset.le_sup (f := id) hi) hx
  rw [ideal_sheaf_vanishing_set_mem] at not_in_vanishing
  exact le_of_lt (not_le.mp not_in_vanishing)

end ideal_sheaf_smooth_resolution
