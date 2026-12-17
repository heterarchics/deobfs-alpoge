import Mathlib
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.toric_affine_patch_morphism
import Background.variable_ideal_rees_algebra
import Background.affine_space_evaluation
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : tale_chart_data p U m} {S : Finset (Fin m)} {s : Fin m}

theorem coordinate_element_in_ideal (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (i : Fin m) (hi : i ∈ S) :
    c.mv_polynomial_var_image i ∈ Z.ideal ⟨U, hU⟩ := by
  rw [tale_chart_data.ideal_sheaf_data_span c hU Z S morphism_evaluation_at_points]
  exact Ideal.subset_span (Set.mem_image_of_mem c.mv_polynomial_var_image (Finset.mem_coe.mpr hi))

theorem generator_in_ideal_vanishes (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (i : Fin m) (hi : i ∈ S) :
    (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.mv_polynomial_var_image i) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact coordinate_element_in_ideal hU Z morphism_evaluation_at_points i hi

theorem pullback_domain_is_affine_open (hU : IsAffineOpen U) (B : lifted_chart_data π c S s)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    IsAffineOpen B.domain := by
  have h_affine_open_5 : IsAffine U.toScheme := hU
  have hA : IsAffine (affine_space_scheme k m) := inferInstance
  have hP : IsAffine (Limits.pullback (affine_patch_morphism k m S s) c.map) := inferInstance
  exact IsAffine.of_isIso hB.isoPullback.hom

private theorem quotient_comp_restriction_vanishes (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) :
    ∀ a ∈ Z.ideal ⟨U, hU⟩,
      ((Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})).comp
          (π.appLE U B.domain B.domain_le_preimage).hom) a = 0 := by
  have key : Ideal.span (c.mv_polynomial_var_image '' (S : Set (Fin m))) ≤
      Ideal.comap (π.appLE U B.domain B.domain_le_preimage).hom
        (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}) := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : (π.appLE U B.domain B.domain_le_preimage).hom (c.mv_polynomial_var_image i) ∈
        Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s} := by
      by_cases his : i = s
      · subst his
        rw [lifted_chart_data.eval_pi_map_at_s B]
        exact Ideal.mem_span_singleton_self _
      · rw [lifted_chart_data.eval_pi_map_in_S_not_s B i (Finset.mem_coe.mp hi) his]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact hmem
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [tale_chart_data.ideal_sheaf_data_span c hU Z S morphism_evaluation_at_points] at ha
  exact Ideal.mem_comap.mp (key ha)

def quotient_ring_hom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (_hs : s ∈ S) :
    (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+* (Γ(X₁, B.domain) ⧸ Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}) :=
  Ideal.Quotient.lift (Z.ideal ⟨U, hU⟩)
    ((Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})).comp
      (π.appLE U B.domain B.domain_le_preimage).hom)
    (quotient_comp_restriction_vanishes hU Z morphism_evaluation_at_points B)

theorem quotient_ring_hom_commutes_ideal_sheaf_smooth_resolution (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (a : Γ(X, U)) :
    quotient_ring_hom hU Z morphism_evaluation_at_points B hs ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) =
      (Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}))
        ((π.appLE U B.domain B.domain_le_preimage).hom a) :=
  rfl

def mv_poly_eval_hom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S) :
    MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
      (Γ(X₁, B.domain) ⧸ Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}) :=
  MvPolynomial.eval₂Hom (quotient_ring_hom hU Z morphism_evaluation_at_points B hs)
    (fun t => (Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})) (B.adjoin_subalgebra.mv_polynomial_var_image t.1))

theorem eval_hom_on_constant (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (r : Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :
    mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs (MvPolynomial.C r) = quotient_ring_hom hU Z morphism_evaluation_at_points B hs r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem eval_hom_on_variable (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (t : ↥(S.erase s)) :
    mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs (MvPolynomial.X t) =
      (Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})) (B.adjoin_subalgebra.mv_polynomial_var_image t.1) :=
  MvPolynomial.eval₂Hom_X' _ _ t

private def poly_var_or_const (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : tale_chart_data p U m) (triple_interaction_limit : Finset (Fin m)) (d_tau_bound_inequality : Fin m) (j : Fin m) :
    MvPolynomial ↥(triple_interaction_limit.erase d_tau_bound_inequality) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  if h : j ∈ triple_interaction_limit.erase d_tau_bound_inequality then MvPolynomial.X ⟨j, h⟩
  else MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.mv_polynomial_var_image j))

private theorem poly_var_or_const_on_mem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : tale_chart_data p U m) (triple_interaction_limit : Finset (Fin m)) (d_tau_bound_inequality : Fin m) (j : Fin m)
    (h : j ∈ triple_interaction_limit.erase d_tau_bound_inequality) :
    poly_var_or_const hU Z cc triple_interaction_limit d_tau_bound_inequality j = MvPolynomial.X ⟨j, h⟩ :=
  dif_pos h

private theorem poly_var_or_const_on_not_mem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : tale_chart_data p U m) (triple_interaction_limit : Finset (Fin m)) (d_tau_bound_inequality : Fin m) (j : Fin m)
    (h : j ∉ triple_interaction_limit.erase d_tau_bound_inequality) :
    poly_var_or_const hU Z cc triple_interaction_limit d_tau_bound_inequality j =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.mv_polynomial_var_image j)) :=
  dif_neg h

private def full_poly_eval_hom (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : tale_chart_data p U m) (triple_interaction_limit : Finset (Fin m)) (d_tau_bound_inequality : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+*
      MvPolynomial ↥(triple_interaction_limit.erase d_tau_bound_inequality) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
        MvPolynomial ↥(triple_interaction_limit.erase d_tau_bound_inequality) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)).comp
      (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)))
    (fun i => poly_var_or_const hU Z cc triple_interaction_limit d_tau_bound_inequality i.down)

private theorem full_eval_hom_on_constant (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : tale_chart_data p U m) (triple_interaction_limit : Finset (Fin m)) (d_tau_bound_inequality : Fin m) (a : Γ(X, U)) :
    full_poly_eval_hom hU Z cc triple_interaction_limit d_tau_bound_inequality (MvPolynomial.C a) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem full_eval_hom_on_variable (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : tale_chart_data p U m) (triple_interaction_limit : Finset (Fin m)) (d_tau_bound_inequality : Fin m) (j : Fin m) :
    full_poly_eval_hom hU Z cc triple_interaction_limit d_tau_bound_inequality (MvPolynomial.X (ULift.up j)) = poly_var_or_const hU Z cc triple_interaction_limit d_tau_bound_inequality j :=
  MvPolynomial.eval₂Hom_X' _ _ (ULift.up j)

private theorem full_eval_hom_kills_generator (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (i : Fin m) :
    full_poly_eval_hom hU Z c S s (B.ideal_generator_polynomial i) = 0 := by
  have hpr : B.ideal_generator_polynomial i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i) * MvPolynomial.X (ULift.up s)
        else MvPolynomial.X (ULift.up i)) - MvPolynomial.C (c.mv_polynomial_var_image i) := rfl
  have h_not_mem_erase : s ∉ S.erase s := fun hc => (Finset.mem_erase.mp hc).1 rfl
  rw [hpr]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, full_eval_hom_on_variable, full_eval_hom_on_variable, full_eval_hom_on_constant,
      poly_var_or_const_on_not_mem hU Z c S s s h_not_mem_erase,
      generator_in_ideal_vanishes hU Z morphism_evaluation_at_points s hs, generator_in_ideal_vanishes hU Z morphism_evaluation_at_points i h.1, map_zero,
      mul_zero, sub_zero]
  · have hnot : i ∉ S.erase s := fun hc =>
      h ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
    rw [if_neg h, map_sub, full_eval_hom_on_variable, full_eval_hom_on_constant,
      poly_var_or_const_on_not_mem hU Z c S s i hnot, sub_self]

private theorem full_eval_hom_kills_span (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S) :
    ∀ a ∈ Ideal.span (Set.range B.ideal_generator_polynomial), full_poly_eval_hom hU Z c S s a = 0 := by
  have hsub : Ideal.span (Set.range B.ideal_generator_polynomial) ≤ RingHom.ker (full_poly_eval_hom hU Z c S s) := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact full_eval_hom_kills_generator hU Z morphism_evaluation_at_points B hs i
  intro a ha
  exact RingHom.mem_ker.mp (hsub ha)

private def affine_chart_ring_map (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    Γ(X₁, B.domain) →+* MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (Ideal.Quotient.lift (Ideal.span (Set.range B.ideal_generator_polynomial)) (full_poly_eval_hom hU Z c S s)
      (full_eval_hom_kills_span hU Z morphism_evaluation_at_points B hs)).comp
    (RingEquiv.ofBijective B.quotient_eval_ring_hom (B.pullback_implies_bijective_v2 hU hB)).symm.toRingHom

private theorem affine_chart_ring_map_compat_poly (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map)
    (f : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    affine_chart_ring_map hU Z morphism_evaluation_at_points B hs hB (B.eval_ring_hom_scheme_presheaf_morphism f) = full_poly_eval_hom hU Z c S s f := by
  have h1 : (RingEquiv.ofBijective B.quotient_eval_ring_hom (B.pullback_implies_bijective_v2 hU hB)).symm
      (B.eval_ring_hom_scheme_presheaf_morphism f) = (Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial))) f := by
    apply (RingEquiv.ofBijective B.quotient_eval_ring_hom (B.pullback_implies_bijective_v2 hU hB)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (lifted_chart_data.quotient_eval_eq_ring_hom B f).symm
  have h2 : affine_chart_ring_map hU Z morphism_evaluation_at_points B hs hB (B.eval_ring_hom_scheme_presheaf_morphism f)
      = (Ideal.Quotient.lift (Ideal.span (Set.range B.ideal_generator_polynomial)) (full_poly_eval_hom hU Z c S s)
          (full_eval_hom_kills_span hU Z morphism_evaluation_at_points B hs))
          ((RingEquiv.ofBijective B.quotient_eval_ring_hom (B.pullback_implies_bijective_v2 hU hB)).symm
            (B.eval_ring_hom_scheme_presheaf_morphism f)) := rfl
  simp only [h2, h1, Ideal.Quotient.lift_mk]

private theorem affine_chart_ring_map_on_variable (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map)
    (i : Fin m) :
    affine_chart_ring_map hU Z morphism_evaluation_at_points B hs hB (B.adjoin_subalgebra.mv_polynomial_var_image i) = poly_var_or_const hU Z c S s i := by
  rw [← lifted_chart_data.eval_ring_hom_on_variable B i, affine_chart_ring_map_compat_poly, full_eval_hom_on_variable]

private theorem affine_chart_ring_map_on_center_var (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    affine_chart_ring_map hU Z morphism_evaluation_at_points B hs hB (B.adjoin_subalgebra.mv_polynomial_var_image s) = 0 := by
  rw [affine_chart_ring_map_on_variable hU Z morphism_evaluation_at_points B hs hB s,
    poly_var_or_const_on_not_mem hU Z c S s s (fun hc => (Finset.mem_erase.mp hc).1 rfl),
    generator_in_ideal_vanishes hU Z morphism_evaluation_at_points s hs, map_zero]

private def affine_chart_ring_map_quotiented (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}) →+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  Ideal.Quotient.lift (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}) (affine_chart_ring_map hU Z morphism_evaluation_at_points B hs hB)
    (by
      intro a ha
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, affine_chart_ring_map_on_center_var hU Z morphism_evaluation_at_points B hs hB, mul_zero])

private theorem affine_chart_quotiented_lift_eq_original (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map)
    (a : Γ(X₁, B.domain)) :
    affine_chart_ring_map_quotiented hU Z morphism_evaluation_at_points B hs hB ((Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})) a)
      = affine_chart_ring_map hU Z morphism_evaluation_at_points B hs hB a :=
  rfl

theorem affine_chart_map_bijective (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    Function.Bijective (mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs) := by
  have hcomp : (mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs).comp (full_poly_eval_hom hU Z c S s)
      = (Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})).comp B.eval_ring_hom_scheme_presheaf_morphism := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      simp only [RingHom.comp_apply]
      rw [full_eval_hom_on_constant, lifted_chart_data.eval_ring_hom_on_constant B a, eval_hom_on_constant, quotient_ring_hom_commutes_ideal_sheaf_smooth_resolution]
    · rintro ⟨i⟩
      simp only [RingHom.comp_apply]
      rw [full_eval_hom_on_variable, lifted_chart_data.eval_ring_hom_on_variable B i]
      by_cases h : i ∈ S.erase s
      · rw [poly_var_or_const_on_mem hU Z c S s i h, eval_hom_on_variable]
      · have q_exists : (π.appLE U B.domain B.domain_le_preimage).hom (c.mv_polynomial_var_image i) = B.adjoin_subalgebra.mv_polynomial_var_image i := by
          by_cases his : i = s
          · subst his
            exact lifted_chart_data.eval_pi_map_at_s B
          · exact lifted_chart_data.eval_pi_map_not_in_S B i
              (fun hi => h (Finset.mem_erase.mpr ⟨his, hi⟩))
        rw [poly_var_or_const_on_not_mem hU Z c S s i h, eval_hom_on_constant, quotient_ring_hom_commutes_ideal_sheaf_smooth_resolution, q_exists]
  constructor
  · have hleft : (affine_chart_ring_map_quotiented hU Z morphism_evaluation_at_points B hs hB).comp (mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs)
        = RingHom.id (MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [eval_hom_on_constant, quotient_ring_hom_commutes_ideal_sheaf_smooth_resolution, affine_chart_quotiented_lift_eq_original, ← lifted_chart_data.eval_ring_hom_on_constant B a,
          affine_chart_ring_map_compat_poly, full_eval_hom_on_constant]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [eval_hom_on_variable, affine_chart_quotiented_lift_eq_original, affine_chart_ring_map_on_variable]
        exact poly_var_or_const_on_mem hU Z c S s t.1 t.2
    intro x y hxy
    have hx : affine_chart_ring_map_quotiented hU Z morphism_evaluation_at_points B hs hB ((mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs) x) = x :=
      DFunLike.congr_fun hleft x
    have hy : affine_chart_ring_map_quotiented hU Z morphism_evaluation_at_points B hs hB ((mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs) y) = y :=
      DFunLike.congr_fun hleft y
    rw [← hx, ← hy, hxy]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := B.pullback_implies_surjective hU hB b
    exact ⟨full_poly_eval_hom hU Z c S s f, DFunLike.congr_fun hcomp f⟩

def affine_chart_ring_equiv (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (RingEquiv.ofBijective (mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs) (affine_chart_map_bijective hU Z morphism_evaluation_at_points B hs hB)).symm

theorem affine_chart_ring_equiv_symm_eq (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map)
    (f : MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) :
    (affine_chart_ring_equiv hU Z morphism_evaluation_at_points B hs hB).symm f = mv_poly_eval_hom hU Z morphism_evaluation_at_points B hs f :=
  rfl

theorem affine_chart_equiv_on_constants (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map)
    (a : Γ(X, U)) :
    affine_chart_ring_equiv hU Z morphism_evaluation_at_points B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s}))
          ((π.appLE U B.domain B.domain_le_preimage).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) := by
  apply (affine_chart_ring_equiv hU Z morphism_evaluation_at_points B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, affine_chart_ring_equiv_symm_eq, eval_hom_on_constant, quotient_ring_hom_commutes_ideal_sheaf_smooth_resolution]

theorem affine_chart_equiv_on_variables_in_S (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    affine_chart_ring_equiv hU Z morphism_evaluation_at_points B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})) (B.adjoin_subalgebra.mv_polynomial_var_image i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ := by
  apply (affine_chart_ring_equiv hU Z morphism_evaluation_at_points B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, affine_chart_ring_equiv_symm_eq]
  exact (eval_hom_on_variable hU Z morphism_evaluation_at_points B hs ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩).symm

theorem affine_chart_equiv_on_center_var (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    affine_chart_ring_equiv hU Z morphism_evaluation_at_points B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})) (B.adjoin_subalgebra.mv_polynomial_var_image s)) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})) (B.adjoin_subalgebra.mv_polynomial_var_image s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]

theorem affine_chart_equiv_on_vars_not_in_S (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (B : lifted_chart_data π c S s) (hs : s ∈ S)
    (hB : IsPullback B.adjoin_subalgebra.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map)
    (i : Fin m) (hi : i ∉ S) :
    affine_chart_ring_equiv hU Z morphism_evaluation_at_points B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.adjoin_subalgebra.mv_polynomial_var_image s})) (B.adjoin_subalgebra.mv_polynomial_var_image i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.mv_polynomial_var_image i)) := by
  have h : B.adjoin_subalgebra.mv_polynomial_var_image i = (π.appLE U B.domain B.domain_le_preimage).hom (c.mv_polynomial_var_image i) :=
    (lifted_chart_data.eval_pi_map_not_in_S B i hi).symm
  rw [h]
  exact affine_chart_equiv_on_constants hU Z morphism_evaluation_at_points B hs hB (c.mv_polynomial_var_image i)

theorem blowup_chart_domain_is_affine_open (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (hs : s ∈ S) :
    IsAffineOpen (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain :=
  pullback_domain_is_affine_open hU (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs)
    (chosen_lifted_chart_is_pullback π c S hπ morphism_evaluation_at_points s hs)

def blowup_chart_ring_equiv (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (hs : s ∈ S) :
    (Γ(X₁, (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain) ⧸
        Ideal.span {(choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  affine_chart_ring_equiv hU Z morphism_evaluation_at_points (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs) hs
    (chosen_lifted_chart_is_pullback π c S hπ morphism_evaluation_at_points s hs)

theorem blowup_chart_equiv_on_constants (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    blowup_chart_ring_equiv hU hπ morphism_evaluation_at_points hs
        ((Ideal.Quotient.mk
            (Ideal.span {(choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image s}))
          ((π.appLE U (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain
            (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain_le_preimage).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  affine_chart_equiv_on_constants hU Z morphism_evaluation_at_points (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs) hs
    (chosen_lifted_chart_is_pullback π c S hπ morphism_evaluation_at_points s hs) a

theorem map_i_in_S_neq_s_is_X (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    blowup_chart_ring_equiv hU hπ morphism_evaluation_at_points hs
        ((Ideal.Quotient.mk
            (Ideal.span {(choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image s}))
          ((choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ :=
  affine_chart_equiv_on_variables_in_S hU Z morphism_evaluation_at_points (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs) hs
    (chosen_lifted_chart_is_pullback π c S hπ morphism_evaluation_at_points s hs) i hi his

theorem map_s_self_is_zero (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (hs : s ∈ S) :
    blowup_chart_ring_equiv hU hπ morphism_evaluation_at_points hs
        ((Ideal.Quotient.mk
            (Ideal.span {(choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image s}))
          ((choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image s)) = 0 :=
  affine_chart_equiv_on_center_var hU Z morphism_evaluation_at_points (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs) hs
    (chosen_lifted_chart_is_pullback π c S hπ morphism_evaluation_at_points s hs)

theorem map_i_outside_S_is_constant (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∉ S) :
    blowup_chart_ring_equiv hU hπ morphism_evaluation_at_points hs
        ((Ideal.Quotient.mk
            (Ideal.span {(choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image s}))
          ((choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.mv_polynomial_var_image i)) :=
  affine_chart_equiv_on_vars_not_in_S hU Z morphism_evaluation_at_points (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs) hs
    (chosen_lifted_chart_is_pullback π c S hπ morphism_evaluation_at_points s hs) i hi

theorem ideal_eq_span_single_gen (hU : IsAffineOpen U)
    {Z : X.IdealSheafData} (hπ : normalized_blowup π Z)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (hs : s ∈ S) :
    (ideal_sheaf_data_comap π Z).ideal
        ⟨(choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain,
          blowup_chart_domain_is_affine_open hU hπ morphism_evaluation_at_points hs⟩ =
      Ideal.span {(choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra.mv_polynomial_var_image s} := by
  rw [tale_chart_data.ideal_sheaf_data_span (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).adjoin_subalgebra
      (blowup_chart_domain_is_affine_open hU hπ morphism_evaluation_at_points hs) (ideal_sheaf_data_comap π Z) {s}
      (lifted_chart_data.comap_domain_singleton (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs) Z hs morphism_evaluation_at_points),
    Finset.coe_singleton, Set.image_singleton]

end ideal_sheaf_smooth_resolution

end
