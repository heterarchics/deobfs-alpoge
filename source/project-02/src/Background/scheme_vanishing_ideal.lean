import Mathlib
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.vanishing_ideal_sheaf

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer

private theorem exists_affine_open_containing_point_v2 (X : Scheme.{u}) (x : ↥X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

theorem stalk_maximal_ideal_nontrivial_at_specialization
    (X : Scheme.{u}) (x y : ↥X) (h : y ⤳ x) (kernel_nonzero : y ≠ x) :
    IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ≠ ⊥ := by
  intro hbot
  obtain ⟨U, hxu_2⟩ := exists_affine_open_containing_point_v2 X x
  have hxU : x ∈ U.1 := hxu_2
  have hU : IsAffineOpen U.1 := U.2
  have hmem : x ∈ closure ({y} : Set ↥X) := specializes_iff_mem_closure.mp h
  have hyU : y ∈ U.1 := by
    have hopen : IsOpen ((U.1 : Set ↥X)) := U.1.2
    obtain ⟨z, h_mem_u, hzy⟩ := (mem_closure_iff.mp hmem) ((U.1 : Set ↥X)) hopen hxU
    rw [Set.mem_singleton_iff] at hzy
    have hy2 : y ∈ ((U.1 : Set ↥X)) := by rw [← hzy]; exact h_mem_u
    exact hy2
  have hind : Topology.IsInducing (⇑(hU.fromSpec)) :=
    (hU.fromSpec).isOpenEmbedding.toIsEmbedding.toIsInducing
  have e1 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨x, hxU⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have e2 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨y, hyU⟩) = y :=
    hU.fromSpec_primeIdealOf ⟨y, hyU⟩
  have hspec : hU.primeIdealOf ⟨y, hyU⟩ ⤳ hU.primeIdealOf ⟨x, hxU⟩ := by
    apply hind.specializes_iff.mp
    rw [e1, e2]
    exact h
  have hqp : (hU.primeIdealOf ⟨y, hyU⟩).asIdeal ≤ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    have h2 := specializes_iff_mem_closure.mp hspec
    rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at h2
    exact fun z hz => h2 hz
  have hne' : (hU.primeIdealOf ⟨y, hyU⟩).asIdeal ≠ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro heq
    apply kernel_nonzero
    have hpe : hU.primeIdealOf ⟨y, hyU⟩ = hU.primeIdealOf ⟨x, hxU⟩ := PrimeSpectrum.ext heq
    exact e2.symm.trans (by rw [hpe]; exact e1)
  obtain ⟨a, hap, haq⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hqp hne')
  let _ : Algebra Γ(X, U.1) ↑(X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have hmax : Ideal.map (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal ..
  have h_algebra_map_2 : (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) a
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    rw [← hmax]
    exact Ideal.mem_map_of_mem _ hap
  have h0 : (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) a = 0 := by
    rw [hbot] at h_algebra_map_2
    simpa using h_algebra_map_2
  have h1 : (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) a
      = (algebraMap Γ(X, U.1) ↑(X.presheaf.stalk x)) 0 := by
    rw [h0, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl ↑(X.presheaf.stalk x)).mp h1
  have hca : (c : Γ(X, U.1)) * a = 0 := by
    rw [mul_zero] at hc
    exact hc
  have hcp : (c : Γ(X, U.1)) ∉ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := c.2
  have cq_ne_zero : (c : Γ(X, U.1)) ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := fun hc0 => hcp (hqp hc0)
  have h_in_hyp : (c : Γ(X, U.1)) * a ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [hca]
    exact Submodule.zero_mem _
  rcases (hU.primeIdealOf ⟨y, hyU⟩).isPrime.mem_or_mem h_in_hyp with hcc | h_idempotent_6
  · exact cq_ne_zero hcc
  · exact haq h_idempotent_6

theorem vanishing_ideal_stalk_at_generic_point
    (X : Scheme.{u}) (S : Closeds ↥X) (x : ↥X)
    (hx : IsGenericPoint x (S : Set ↥X)) :
    ideal_sheaf_smooth_resolution.stalk_ideal (Scheme.IdealSheafData.vanishingIdeal S) x
      = IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have hx' : closure ({x} : Set ↥X) = (S : Set ↥X) := hx
  have h_irreducible_10 : IsIrreducible (S : Set ↥X) := by
    rw [← hx']
    exact isIrreducible_singleton.closure
  have hMax : Maximal (fun s : Set ↥X => IsIrreducible s ∧ s ⊆ (S : Set ↥X)) (S : Set ↥X) := by
    constructor
    · exact ⟨h_irreducible_10, subset_rfl⟩
    · intro b hb _
      exact hb.2
  exact _root_.ideal_sheaf_smooth_resolution.vanishing_ideal_stalk_at_generic_point S x (S : Set ↥X) hMax hx

theorem vanishing_ideal_multiplicity_one_at_non_irreducible_generic
    (X : Scheme.{u}) [IsLocallyNoetherian X] (S : Closeds ↥X) (x : ↥X)
    (hx : IsGenericPoint x (S : Set ↥X))
    (hS : (S : Set ↥X) ∉ irreducibleComponents ↥X) :
    ideal_sheaf_smooth_resolution.ideal_sheaf_order (Scheme.IdealSheafData.vanishingIdeal S) x = 1 := by
  have hx' : closure ({x} : Set ↥X) = (S : Set ↥X) := hx
  have h_irreducible_10 : IsIrreducible (S : Set ↥X) := by
    rw [← hx']
    exact isIrreducible_singleton.closure
  have hxS : x ∈ (S : Set ↥X) := by
    rw [← hx']
    exact subset_closure (Set.mem_singleton x)
  have hMax : Maximal (fun s : Set ↥X => IsIrreducible s ∧ s ⊆ (S : Set ↥X)) (S : Set ↥X) := by
    constructor
    · exact ⟨h_irreducible_10, subset_rfl⟩
    · intro b hb _
      exact hb.2
  obtain ⟨t, preirreducible_exists, hSt, h_max_image_13⟩ := exists_preirreducible (S : Set ↥X) h_irreducible_10.2
  have t_is_irreducible : IsIrreducible t := ⟨⟨x, hSt hxS⟩, preirreducible_exists⟩
  have h_is_closed_7 : IsClosed t := by
    have h1 : closure t = t := h_max_image_13 (closure t) preirreducible_exists.closure subset_closure
    rw [← h1]
    exact isClosed_closure
  have h_in_subfield_gen : t ∈ irreducibleComponents ↥X := by
    constructor
    · exact t_is_irreducible
    · intro u hu htu
      exact (h_max_image_13 u hu.2 htu).le
  have s_ne_t : (S : Set ↥X) ≠ t := by
    intro q_exists
    exact hS (q_exists ▸ h_in_subfield_gen)
  obtain ⟨y, hy⟩ := QuasiSober.sober t_is_irreducible h_is_closed_7
  have hy' : closure ({y} : Set ↥X) = t := hy
  have hyx : y ⤳ x := by
    rw [specializes_iff_mem_closure, hy']
    exact hSt hxS
  have y_ne_zero_2 : y ≠ x := by
    intro q_exists
    apply s_ne_t
    rw [← hx', ← q_exists]
    exact hy'
  have hbot : IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ≠ ⊥ :=
    stalk_maximal_ideal_nontrivial_at_specialization X x y hyx y_ne_zero_2
  exact _root_.ideal_sheaf_smooth_resolution.vanishing_ideal_value_one_on_component S x (S : Set ↥X) hMax hx hbot

theorem subscheme_of_well_behaved_ideal_is_locally_noetherian
    (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData)
    (hD : ideal_sheaf_smooth_over_field (U.ι ≫ p) D) :
    IsLocallyNoetherian D.subscheme := by
  obtain ⟨_, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ U.ι ≫ p) := aeval_homogeneous_scaling_span_integrality_transcendence
  have : LocallyOfFiniteType (D.subschemeι ≫ U.ι ≫ p) := inferInstance
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (D.subschemeι ≫ U.ι ≫ p)

theorem opaque_universe_level_statement : generic_point_vanishing_condition.{u} := by
  intro k hk W p U D hD T y hy hT
  have : IsLocallyNoetherian D.subscheme :=
    subscheme_of_well_behaved_ideal_is_locally_noetherian k W p U D hD
  rw [vanishing_ideal_spec]
  exact vanishing_ideal_multiplicity_one_at_non_irreducible_generic D.subscheme T y hy hT

end ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer
