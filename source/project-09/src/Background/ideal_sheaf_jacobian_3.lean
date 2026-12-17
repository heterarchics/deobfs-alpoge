import Mathlib
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.affine_smooth_pullback
import Background.scheme_structure_morphism
import Background.jacobian_ideal_map
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_power_iteration

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem affine_open_cover_spans_top {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U)) (hcov : ∀ x ∈ U, ∃ g ∈ s, x ∈ X.basicOpen g) :
    Ideal.span s = ⊤ := by
  by_contra kernel_nonzero
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
  have hmp : m.IsPrime := hm.isPrime
  have hx : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ U := by
    have hr : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U))
        ∈ Set.range hU.fromSpec.base := ⟨_, rfl⟩
    rw [hU.range_fromSpec] at hr
    exact hr
  obtain ⟨g, hgs, hg⟩ := hcov _ hx
  have hmem : (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := hg
  rw [hU.fromSpec_preimage_basicOpen] at hmem
  have hnot : g ∉ m := hmem
  exact hnot (hle (Ideal.subset_span hgs))

private theorem ideal_sheaf_data_restriction {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V W : X.affineOpens) (h : (W : X.Opens) ≤ (V : X.Opens)) (hIJ : I.ideal V = J.ideal V) :
    I.ideal W = J.ideal W := by
  have e : (W : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (V : X.Opens) := by simpa using h
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I (𝟙 X) V W e
  have h2 := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J (𝟙 X) V W e
  rw [Scheme.IdealSheafData.comap_id] at h1 h2
  rw [h1, h2, hIJ]

private theorem localized_ideal_power_annihilation {X : Scheme.{u}} (U : X.affineOpens)
    (g : Γ(X, U.1)) (ideal_param : Ideal Γ(X, U.1)) (s : Γ(X, U.1))
    (hs : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ideal_param) :
    ∃ n : ℕ, g ^ n * s ∈ ideal_param := by
  let inst_algebra : Algebra Γ(X, U.1) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have hloc : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) s ∈
      Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen g)) ideal_param := hs
  obtain ⟨⟨⟨y, hy⟩, mm⟩, q_exists⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers g)
      (S := Γ(X, X.basicOpen g))).mp hmem
  have h_poly_identity_2 : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) (s * (mm : Γ(X, U.1)))
      = algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) y := by
    rw [map_mul]
    exact q_exists
  obtain ⟨cc, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers g) Γ(X, X.basicOpen g)).mp h_poly_identity_2
  obtain ⟨n₁, hn₁⟩ := (Submonoid.mem_powers_iff (cc : Γ(X, U.1)) g).mp cc.2
  obtain ⟨n₂, hn₂⟩ := (Submonoid.mem_powers_iff (mm : Γ(X, U.1)) g).mp mm.2
  refine ⟨n₁ + n₂, ?_⟩
  have hrw : g ^ (n₁ + n₂) * s = (cc : Γ(X, U.1)) * (s * (mm : Γ(X, U.1))) := by
    rw [pow_add, hn₁, hn₂]; ring
  rw [hrw, hcc]
  exact Ideal.mul_mem_left _ _ hy

private theorem ideal_sheaf_data_local_equality_implies_le {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := by
  intro s hs
  have h_deformation : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} = ⊤ := by
    refine affine_open_cover_spans_top U.2 _ ?_
    intro x hx
    obtain ⟨V, hxV, hIJ⟩ := h x
    obtain ⟨g, hgV, hxg⟩ := U.2.exists_basicOpen_le (⟨x, hxV⟩ : ↥(V : X.Opens)) hx
    have h_ideal_eq : I.ideal (X.affineBasicOpen g) = J.ideal (X.affineBasicOpen g) :=
      ideal_sheaf_data_restriction I J V (X.affineBasicOpen g) hgV hIJ
    have hres : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (J.ideal U) := by
      rw [J.map_ideal_basicOpen U g, ← h_ideal_eq, ← I.map_ideal_basicOpen U g]
      exact Ideal.mem_map_of_mem _ hs
    obtain ⟨n, hn⟩ := localized_ideal_power_annihilation U g (J.ideal U) s hres
    exact ⟨g, ⟨n, hn⟩, hxg⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal Γ(X, U.1), ∀ a : Γ(X, U.1), a ∈ K ↔ a * s ∈ J.ideal U := by
    refine ⟨Submodule.comap (LinearMap.toSpanSingleton Γ(X, U.1) Γ(X, U.1) s) (J.ideal U),
      fun a => ?_⟩
    simp [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hsub : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} ≤ K.radical := by
    refine Ideal.span_le.mpr ?_
    rintro g ⟨n, hn⟩
    exact Ideal.mem_radical_iff.mpr ⟨n, (hK _).mpr hn⟩
  have htop : K.radical = ⊤ := by
    rw [eq_top_iff, ← h_deformation]
    exact hsub
  have h1 : (1 : Γ(X, U.1)) ∈ K.radical := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
  have house_one_le_one_house_function_and_theta_polynomials : (1 : Γ(X, U.1)) ∈ K := by simpa using hn
  simpa using (hK 1).mp house_one_le_one_house_function_and_theta_polynomials

private theorem ideal_sheaf_data_local_equality_implies_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V) : I = J := by
  have h1 : ∀ U : X.affineOpens, I.ideal U ≤ J.ideal U := fun U =>
    ideal_sheaf_data_local_equality_implies_le I J h U
  have h2 : ∀ U : X.affineOpens, J.ideal U ≤ I.ideal U := by
    refine fun U => ideal_sheaf_data_local_equality_implies_le J I (fun x => ?_) U
    obtain ⟨V, hV, hIJ⟩ := h x
    exact ⟨V, hV, hIJ.symm⟩
  exact le_antisymm h1 h2

private theorem base_change_jacobian_compat (k L : Type u) [Field k] [Field L]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of L))
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (W : Y.Opens) :
    structure_morphism_ring_hom k (q ≫ Spec.map φ) W = (structure_morphism_ring_hom L q W).comp φ.hom := by
  have h1 : (q ≫ Spec.map φ).appLE ⊤ W (open_subset_preimage_top k (q ≫ Spec.map φ) W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (open_subset_preimage_top L q W)).op := rfl
  have h2 : (Spec.map φ).appTop ≫ q.appLE ⊤ W (open_subset_preimage_top L q W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (open_subset_preimage_top L q W)).op :=
    (Category.assoc _ _ _).symm
  have happ : (q ≫ Spec.map φ).appLE ⊤ W (open_subset_preimage_top k (q ≫ Spec.map φ) W)
      = (Spec.map φ).appTop ≫ q.appLE ⊤ W (open_subset_preimage_top L q W) := h1.trans h2.symm
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (q ≫ Spec.map φ).appLE ⊤ W (open_subset_preimage_top k (q ≫ Spec.map φ) W)
      = φ ≫ ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
          q.appLE ⊤ W (open_subset_preimage_top L q W)) := by
    rw [happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc]
  ext a
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a

private theorem smooth_base_change_jacobian_local_agreement {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    {q : Y ⟶ Spec (CommRingCat.of L)} [AlgebraicGeometry.Smooth q] {f : Y ⟶ X}
    {φ : CommRingCat.of k ⟶ CommRingCat.of L} (hsq : IsPullback q f (Spec.map φ) p)
    (I : X.IdealSheafData) (y : ↥Y) :
    ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧
      (ideal_sheaf_integral_closure L q (I.comap f)).ideal V
        = ((ideal_sheaf_integral_closure k p I).comap f).ideal V := by
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p (f.base y)
  obtain ⟨V, hVU, c', h_affine_open_4, hyV, hypothesis_name⟩ :=
    local_covering_lift_exists hsq c y hxU
  refine ⟨⟨V, h_affine_open_4⟩, hyV, ?_⟩
  have h_frobenius_defect_eq : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  let algebra_instance_10 : Algebra k L := φ.hom.toAlgebra
  let alg_struct_morphism : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let mv_poly_alg_2 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let alg_morphism_3 : Algebra L Γ(Y, V) := structure_morphism_algebra L q V
  let alg_instance_7 : Algebra (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.algebra
  let algebra_instance_5 : Algebra k Γ(Y, V) := ((structure_morphism_ring_hom L q V).comp φ.hom).toAlgebra
  have exponential_map_definition : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.chart_scalar_tower
  have auxiliary_expr_a23 : IsScalarTower L (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.chart_scalar_tower
  have w_formally_etale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.chart_algebra_formally_etale hU
  have h_formally_etale_10 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) :=
    c'.chart_algebra_formally_etale h_affine_open_4
  have h_scalar_tower_19 : IsScalarTower k L Γ(Y, V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hom_algebra_map : ∀ a : k, (f.appLE U V hVU).hom (algebraMap k Γ(X, U) a)
      = algebraMap k Γ(Y, V) a := by
    intro a
    show (f.appLE U V hVU).hom (structure_morphism_ring_hom k p U a)
      = structure_morphism_ring_hom L q V (φ.hom a)
    rw [appLE_element_wise_compatibility k p f U V hVU a, ← hsq.w,
      base_change_jacobian_compat k L q φ V]
    rfl
  let ψ : Γ(X, U) →ₐ[k] Γ(Y, V) := AlgHom.mk (f.appLE U V hVU).hom hom_algebra_map
  have hψ : ∀ i : ULift.{u} (Fin m),
      ψ (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin m)) Γ(X, U) i)
        = integral_closure_kahler_differential.mv_polynomial_var_image L (ULift.{u} (Fin m)) Γ(Y, V) i := by
    rintro ⟨j⟩
    have h1 : integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) = c.mv_polynomial_var_image j :=
      c.chart_aeval_eq j
    have h2 : integral_closure_kahler_differential.mv_polynomial_var_image L (ULift.{u} (Fin m)) Γ(Y, V) (ULift.up j) = c'.mv_polynomial_var_image j :=
      c'.chart_aeval_eq j
    rw [h1, h2]
    show (f.appLE U V hVU).hom (c.mv_polynomial_var_image j) = c'.mv_polynomial_var_image j
    exact (hypothesis_name j).symm
  have key := jacobian_ideal_map.jacobian_ideal_map_equality k L (ULift.{u} (Fin m)) Γ(X, U) Γ(Y, V) ψ hψ
      (I.ideal ⟨U, hU⟩)
  have comap_ideal_mem : (I.comap f).ideal ⟨V, h_affine_open_4⟩
      = Ideal.map (f.appLE U V hVU).hom (I.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I f ⟨U, hU⟩ ⟨V, h_affine_open_4⟩ hVU
  have h_ideal_comap : ((ideal_sheaf_integral_closure k p I).comap f).ideal ⟨V, h_affine_open_4⟩
      = Ideal.map (f.appLE U V hVU).hom ((ideal_sheaf_integral_closure k p I).ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (ideal_sheaf_integral_closure k p I) f ⟨U, hU⟩
      ⟨V, h_affine_open_4⟩ hVU
  rw [ideal_sheaf_integral_closure_ideal_apply, comap_ideal_mem, h_ideal_comap, ideal_sheaf_integral_closure_ideal_apply]
  exact key.symm

theorem smooth_base_change_jacobian_global_equality {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (I : X.IdealSheafData) :
    ideal_sheaf_integral_closure L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) =
      (ideal_sheaf_integral_closure k p I).comap (pullback.fst p (Spec.map φ)) :=
  ideal_sheaf_data_local_equality_implies_eq _ _ fun y =>
    smooth_base_change_jacobian_local_agreement (base_change_pullback_square p φ) I y

theorem smooth_jacobian_base_change {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (r : ℕ) (I : X.IdealSheafData) :
    iterated_integral_closure L (pullback.snd p (Spec.map φ)) r
        (I.comap (pullback.fst p (Spec.map φ))) =
      (iterated_integral_closure k p r I).comap (pullback.fst p (Spec.map φ)) := by
  induction r with
  | zero => rfl
  | succ n ih =>
      rw [iterated_integral_closure_succ, iterated_integral_closure_succ, ih,
        smooth_base_change_jacobian_global_equality p φ (iterated_integral_closure k p n I)]

theorem smooth_support_base_change {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (m : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf_op L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) m =
      (iterate_ideal_sheaf_op k p I m).comap (pullback.fst p (Spec.map φ)) := by
  rw [iterate_ideal_sheaf_op_unfold, iterate_ideal_sheaf_op_unfold, smooth_jacobian_base_change]

theorem support_comap_preimage {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_vanishing_set (I.comap (pullback.fst p (Spec.map φ))) m =
      (pullback.fst p (Spec.map φ)).base ⁻¹' ideal_sheaf_vanishing_set I m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ideal_sheaf_vanishing_zero, ideal_sheaf_vanishing_zero, Set.preimage_univ]
  · rw [← support_truncation_equals_order_locus L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) hm,
      ← support_truncation_equals_order_locus k p I hm,
      smooth_jacobian_base_change p φ (m - 1) I]
    ext y
    simp

theorem support_val_comap {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (y : ↥(pullback p (Spec.map φ))) :
    ideal_sheaf_order (I.comap (pullback.fst p (Spec.map φ))) y =
      ideal_sheaf_order I ((pullback.fst p (Spec.map φ)).base y) := by
  refine ENat.eq_of_forall_natCast_le_iff ?_
  intro n
  have h := support_comap_preimage p φ I n
  have hy := Set.ext_iff.mp h y
  simpa [ideal_sheaf_vanishing_set_mem, Set.mem_preimage] using hy

end ideal_sheaf_smooth_resolution
