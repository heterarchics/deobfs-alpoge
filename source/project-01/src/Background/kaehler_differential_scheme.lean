import Mathlib
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.kahler_differential_etale
import Background.kahler_diff_poly_basis
import Background.kaehler_differential_tensor
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_power_iteration
import Background.normalized_blowup_sequence

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

open scoped TensorProduct

namespace ideal_sheaf_smooth_resolution

private theorem presheaf_map_eq_of_op_eq {X : Scheme.{u}} {A B : X.Opens} (f g : B ⟶ A) :
    X.presheaf.map f.op = X.presheaf.map g.op := by
  rw [Subsingleton.elim f g]

private theorem top_iso_hom_inv_id {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.hom.hom).comp (U.topIso.inv.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]

private theorem top_iso_inv_hom_id {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.inv.hom).comp (U.topIso.hom.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]

private theorem appLE_top_eq_topIso_inv_ideal_sheaf_smooth_resolution_3 {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    Scheme.Hom.appLE U.ι U ⊤ h = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact presheaf_map_eq_of_op_eq _ _

private theorem topIso_hom_appLE_comp_id {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    (U.topIso.hom.hom).comp ((Scheme.Hom.appLE U.ι U ⊤ h).hom) = RingHom.id _ := by
  rw [appLE_top_eq_topIso_inv_ideal_sheaf_smooth_resolution_3]
  exact top_iso_hom_inv_id U

private theorem kaehler_det_update {k : Type*} {S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι S (KaehlerDifferential k S))
    (y : ι → S) (hb : ∀ i, b i = KaehlerDifferential.D k S (y i))
    (i0 : ι) (z : S) (a : ι → S)
    (hz : KaehlerDifferential.D k S z = ∑ i, a i • b i) :
    b.det (fun i => KaehlerDifferential.D k S (Function.update y i0 z i)) = a i0 := by
  have h_matrix_def : b.toMatrix (fun i => KaehlerDifferential.D k S (Function.update y i0 z i))
      = Matrix.updateCol (1 : Matrix ι ι S) i0 a := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply]
    by_cases hj : j = i0
    · subst hj
      rw [if_pos rfl, Function.update_self, hz]
      simp [Finsupp.single_apply]
    · rw [if_neg hj, Function.update_of_ne hj, ← hb, Matrix.one_apply]
      simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [Module.Basis.det_apply, h_matrix_def, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

section term_cvnnyj

private theorem residue_tensor_nonzero {A : Type*} [CommRing A] [IsLocalRing A]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (main_implication_one_holds_number_theoretic_transfer : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) ≠ 0 := by
  intro h
  apply main_implication_one_holds_number_theoretic_transfer
  have existence_of_differentiable_determinant_function : IsLocalRing.maximalIdeal A ≤ LinearMap.ker
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) := by
    intro b hb
    rw [LinearMap.mem_ker]
    ext y
    have hy : ((b • y : ↥(IsLocalRing.maximalIdeal A)) : A) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hb y.2
    have h0 : (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) (b • y) = 0 :=
      (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) (b • y)).mpr hy
    rw [map_smul] at h0
    show b • (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) y = 0
    exact h0
  have h' : (1 : A ⧸ IsLocalRing.maximalIdeal A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) = 0 := h
  have key := congrArg (TensorProduct.lift
      (Submodule.liftQ (IsLocalRing.maximalIdeal A) _ existence_of_differentiable_determinant_function)) h'
  rw [TensorProduct.lift.tmul, map_zero] at key
  have h1 : (Submodule.liftQ (IsLocalRing.maximalIdeal A)
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) existence_of_differentiable_determinant_function)
      (1 : A ⧸ IsLocalRing.maximalIdeal A)
      = Ideal.toCotangent (IsLocalRing.maximalIdeal A) := by
    have e1 : (1 : A ⧸ IsLocalRing.maximalIdeal A) = Submodule.Quotient.mk (1 : A) := rfl
    rw [e1, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  rw [h1] at key
  exact (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) ⟨a, ha⟩).mp key

theorem kaehler_differential_linear_independent_ideal_sheaf_smooth_resolution
    (k : Type*) (A : Type*) [CommRing k] [CommRing A] [Algebra k A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra.FormallySmooth k A]
    [Module.Free A (KaehlerDifferential k A)] [Module.Finite A (KaehlerDifferential k A)]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (main_implication_one_holds_number_theoretic_transfer : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
  have key : LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rcases smul_eq_zero.mp hg with house_zero_eq_zero_house_function_and_theta_polynomials | house_zero_eq_zero_house_function_and_theta_polynomials
    · rw [Subsingleton.elim i 0]
      exact house_zero_eq_zero_house_function_and_theta_polynomials
    · exact absurd house_zero_eq_zero_house_function_and_theta_polynomials (residue_tensor_nonzero a ha main_implication_one_holds_number_theoretic_transfer)
  exact linear_independence_preserved_by_kaehler_d_maximal_ideal k A
    (fun _ : Fin 1 => (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) key

end term_cvnnyj

section Geometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

theorem ideal_membership_iff_section_in_ideal {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : tale_chart_data p U n) (j : Fin n) (J : X.IdealSheafData) :
    c.pullback_ideal {j} ≤ ideal_sheaf_data_restrict J U ↔ c.coeff_in_W_of_sum_mem j ∈ J.ideal ⟨U, hU⟩ := by
  have : IsAffine (↑U : Scheme.{u}) := hU
  have htop : IsAffineOpen (⊤ : (↑U : Scheme.{u}).Opens) := isAffineOpen_top _
  obtain ⟨t, t_def⟩ : ∃ t : Γ((↑U : Scheme.{u}), ⊤), t = (c.map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := ⟨_, rfl⟩
  have hypothesis_name : c.coeff_in_W_of_sum_mem j = U.topIso.hom.hom t := by rw [t_def]; rfl
  rw [tale_chart_data.pullback_ideal_eq, coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, ideal_sheaf_data_restrict_eq_comap,
    Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map]
  simp only [Ideal.map_span, Set.image_singleton, Finset.coe_singleton]
  rw [← t_def]
  constructor
  · intro h
    have h2 := h ⟨⊤, htop⟩
    rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J U.ι ⟨U, hU⟩ ⟨⊤, htop⟩ (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal_top_eq_id] at h2
    have ht := h2 (Ideal.mem_span_singleton_self t)
    have pair_in_set := Ideal.mem_map_of_mem (U.topIso.hom.hom) ht
    rw [Ideal.map_map, topIso_hom_appLE_comp_id U (by simp), Ideal.map_id] at pair_in_set
    rw [hypothesis_name]
    exact pair_in_set
  · intro h V
    rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J U.ι ⟨U, hU⟩ V (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.span_le, Set.singleton_subset_iff]
    have h_app_le_2 : Scheme.Hom.appLE U.ι U (V : (↑U : Scheme.{u}).Opens) (by simp)
        = U.topIso.inv ≫ (↑U : Scheme.{u}).presheaf.map
          (homOfLE (le_top : (V : (↑U : Scheme.{u}).Opens) ≤ ⊤)).op := by
      rw [← appLE_top_eq_topIso_inv_ideal_sheaf_smooth_resolution_3 U (by simp), Scheme.Hom.appLE_map]
    rw [h_app_le_2, CommRingCat.hom_comp, ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    have e2 : U.topIso.inv.hom (c.coeff_in_W_of_sum_mem j) = t := by
      rw [hypothesis_name]
      exact DFunLike.congr_fun (top_iso_inv_hom_id U) t
    rw [← e2]
    exact Ideal.mem_map_of_mem _ h

variable [LocallyOfFiniteType p]

def local_condition_on_chart (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : tale_chart_data p U n) (j : Fin n) : Prop :=
  c.pullback_ideal {j} ≤ ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k p I m) U

theorem cover_element_bounded_iff_inequality (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : tale_chart_data p U n) (j : Fin n) :
    local_condition_on_chart k p I m c j ↔
      c.pullback_ideal {j} ≤ ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k p I m) U :=
  Iff.rfl

theorem cover_element_bounded_by_ideal_at_one (I : X.IdealSheafData) {U : X.Opens} {n : ℕ}
    (c : tale_chart_data p U n) (j : Fin n) :
    local_condition_on_chart k p I 1 c j ↔ c.pullback_ideal {j} ≤ ideal_sheaf_data_restrict I U := by
  rw [cover_element_bounded_iff_inequality, iterate_ideal_sheaf_op_one k p I]

theorem cover_element_bounded_iff_section_in_scaled_ideal (I : X.IdealSheafData) (m : ℕ) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : tale_chart_data p U n) (j : Fin n) :
    local_condition_on_chart k p I m c j ↔ c.coeff_in_W_of_sum_mem j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩ :=
  ideal_membership_iff_section_in_ideal k p hU c j (iterate_ideal_sheaf_op k p I m)

variable [CharZero k] [AlgebraicGeometry.Smooth p]

theorem vanishing_locus_subset_support (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : x ∈ ideal_sheaf_vanishing_set I m) :
    x ∈ (iterate_ideal_sheaf_op k p I m).support := by
  have h := support_truncation_equals_order_locus k p I hm
  have hx' : x ∈ ((iterated_integral_closure k p (m - 1) I).support : Set X) := by
    rw [h]; exact hx
  exact hx'

theorem vanishing_order_of_scaled_ideal (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) {x : X}
    (hx : ideal_sheaf_order I x = (m : ℕ∞)) :
    ideal_sheaf_order (iterate_ideal_sheaf_op k p I m) x = (1 : ℕ∞) := by
  have h := jet_order_decreases_under_truncation k p I x hx (Nat.sub_le m 1)
  rw [iterate_ideal_sheaf_op_unfold, h, show m - (m - 1) = 1 from by omega, Nat.cast_one]

theorem scaled_ideal_stalk_bounded_by_maximal (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : ideal_sheaf_order I x = (m : ℕ∞)) :
    stalk_ideal (iterate_ideal_sheaf_op k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have h1 : ideal_sheaf_order (iterate_ideal_sheaf_op k p I m) x = (1 : ℕ∞) :=
    vanishing_order_of_scaled_ideal k p I hm hx
  have h2 := (le_ideal_sheaf_order_iff_pow_le_stalk (iterate_ideal_sheaf_op k p I m) x 1).mp (by rw [Nat.cast_one, h1])
  rw [pow_one] at h2
  exact h2

theorem exists_section_in_maximal_not_in_square (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : ideal_sheaf_order I x = (m : ℕ∞)) {U : X.Opens} (hU : IsAffineOpen U)
    (hxU : x ∈ U) :
    ∃ s ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩,
      (X.presheaf.germ U x hxU).hom s ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
        (X.presheaf.germ U x hxU).hom s ∉
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
  have h1 : ideal_sheaf_order (iterate_ideal_sheaf_op k p I m) x = (1 : ℕ∞) :=
    vanishing_order_of_scaled_ideal k p I hm hx
  have hle : stalk_ideal (iterate_ideal_sheaf_op k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) :=
    scaled_ideal_stalk_bounded_by_maximal k p I hm hx
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : stalk_ideal (iterate_ideal_sheaf_op k p I m) x =
      Ideal.map (X.presheaf.germ U x hxU).hom ((iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩) :=
    stalk_ideal_eq_germ_image _ x ⟨U, hU⟩ hxU
  by_contra hno
  push Not at hno
  have h2 : stalk_ideal (iterate_ideal_sheaf_op k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Ideal.map_le_iff_le_comap]
    intro s hs
    simp only [Ideal.mem_comap]
    exact hno s hs (hle (germ_of_section_in_stalk_ideal _ x ⟨U, hU⟩ hxU hs))
  have h3 := (le_ideal_sheaf_order_iff_pow_le_stalk (iterate_ideal_sheaf_op k p I m) x 2).mpr h2
  rw [h1] at h3
  simp at h3

theorem exists_cover_element_with_germ_in_maximal_ideal (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) (x : X)
    (hx : ideal_sheaf_order I x = (m : ℕ∞)) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hxU : x ∈ U) (n : ℕ) (c : tale_chart_data p U n)
      (j : Fin n),
      local_condition_on_chart k p I m c j ∧
        (X.presheaf.germ U x hxU).hom (c.coeff_in_W_of_sum_mem j) ∈
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  classical
  obtain ⟨U, n, hxU, hU, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p x
  obtain ⟨s, hs, hs1, pfaffian_as_determinant_of_submatrix⟩ :=
    exists_section_in_maximal_not_in_square k p I hm hx hU hxU
  let alg_structure_2 : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let algebra_instance_8 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.chart_scalar_tower
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.chart_algebra_formally_etale hU
  let stalk_alg_2 : Algebra k ↑(X.presheaf.stalk x) := stalk_algebra_instance k p x
  let alg_stalk : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) ↑(X.presheaf.stalk x) :=
    stalk_is_scalar_tower k p U x hxU (algebra_map_eq_structure_morphism k p U)
      (stalk_algebra_map_eq_ring_hom k p x) rfl
  have : IsNoetherianRing ↑(X.presheaf.stalk x) := smooth_stalk_noetherian k p x
  have : Algebra.FormallySmooth k ↑(X.presheaf.stalk x) := smooth_stalk_formally_smooth k p x
  have : Module.Finite ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    smooth_stalk_finite_kahler k p x
  have : Module.Free ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    smooth_stalk_kahler_free k p x
  let alg_inst_residue_field : Algebra k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    ((IsLocalRing.residue ↑(X.presheaf.stalk x)).comp (stalk_ring_hom_from_spec k p x)).toAlgebra
  have : IsScalarTower k ↑(X.presheaf.stalk x)
      (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    residue_field_formally_smooth_smooth_morphism k p x rfl
  have hli := kaehler_differential_linear_independent_ideal_sheaf_smooth_resolution k ↑(X.presheaf.stalk x)
    ((X.presheaf.germ U x hxU).hom s) hs1 pfaffian_as_determinant_of_submatrix
  have kernel_nonzero : (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        ((X.presheaf.germ U x hxU).hom s) ≠ 0 := hli.ne_zero 0
  obtain ⟨a, ha⟩ : ∃ a : ULift.{u} (Fin n) → Γ(X, U), ∀ i,
      a i = (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U)).repr
        (KaehlerDifferential.D k Γ(X, U) s) i := ⟨_, fun i => rfl⟩
  have h_divisibility_7 : KaehlerDifferential.D k Γ(X, U) s
      = ∑ i, a i • (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    have h := (Module.Basis.sum_repr
      (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U))
      (KaehlerDifferential.D k Γ(X, U) s)).symm
    simpa only [← ha] using h
  have hex : ∃ i : ULift.{u} (Fin n), IsUnit ((X.presheaf.germ U x hxU).hom (a i)) := by
    by_contra hcon
    push Not at hcon
    apply kernel_nonzero
    show (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s) = 0
    have h0 : KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s)
        = ∑ i, (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (a i • (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
      rw [← KaehlerDifferential.map_D k k Γ(X, U) ↑(X.presheaf.stalk x) s, h_divisibility_7, map_sum]
    rw [h0, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
        (a i • (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U) i))
        = ((X.presheaf.germ U x hxU).hom (a i)) •
          (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U) i) := by
      rw [map_smul]
      exact (algebraMap_smul (↑(X.presheaf.stalk x)) (a i) _).symm
    rw [h1, ← TensorProduct.smul_tmul]
    have h2 : ((X.presheaf.germ U x hxU).hom (a i)) •
        (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) = 0 := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon i))
    rw [h2, TensorProduct.zero_tmul]
  obtain ⟨i0, hunit⟩ := hex
  have hV : IsAffineOpen (X.basicOpen (a i0)) := hU.basicOpen (a i0)
  have hxV : x ∈ X.basicOpen (a i0) :=
    (X.toLocallyRingedSpace.toRingedSpace.mem_basicOpen (a i0) x hxU).mpr hunit
  let alg_inst_8 : Algebra k Γ(X, X.basicOpen (a i0)) :=
    structure_morphism_algebra k p (X.basicOpen (a i0))
  let local_algebra_inst : Algebra Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    is_scalar_tower_basic_open k p U (a i0) (algebra_map_eq_structure_morphism k p U)
      (algebra_map_eq_structure_morphism k p (X.basicOpen (a i0))) rfl
  have : IsLocalization.Away (a i0) Γ(X, X.basicOpen (a i0)) :=
    hU.isLocalization_basicOpen (a i0)
  have : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (a i0))
  have : Algebra.FormallySmooth k Γ(X, X.basicOpen (a i0)) :=
    smooth_affine_open_formally_smooth k p (X.basicOpen (a i0)) hV
      (algebra_map_eq_structure_morphism k p (X.basicOpen (a i0)))
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (ULift.{u} (Fin n)) Γ(X, X.basicOpen (a i0))
      (KaehlerDifferential k Γ(X, X.basicOpen (a i0))),
      e = kahler_differential_polynomial_basis.kahler_basis_map k (ULift.{u} (Fin n)) Γ(X, U)
        Γ(X, X.basicOpen (a i0))
        (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U)) := ⟨_, rfl⟩
  have e_eq_affine_map : ∀ i, e i = (KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen (a i0)))
      (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    intro i
    rw [he]
    exact kahler_differential_polynomial_basis.kahler_basis_map_apply k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U)) i
  have h_ball_bound_3 : ∀ i, e i = KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
    intro i
    rw [he]
    exact kahler_differential_polynomial_basis.kahler_basis_map_of_universal_derivations k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k (ULift.{u} (Fin n)) Γ(X, U))
      (fun i => integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin n)) Γ(X, U) i)
      (fun i => integral_closure_kahler_differential.kaehler_differential_basis_apply k (ULift.{u} (Fin n)) Γ(X, U) i) i
  have hz : KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
      = ∑ i, (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) • e i := by
    rw [← KaehlerDifferential.map_D k k Γ(X, U) Γ(X, X.basicOpen (a i0)) s, h_divisibility_7, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, e_eq_affine_map i, algebraMap_smul]
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, X.basicOpen (a i0)),
      w = Function.update (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin n)) Γ(X, U) i)) i0
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s) := ⟨_, rfl⟩
  have h_scalar_det_zero : (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i))
      = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i0) := by
    rw [hw]
    exact kaehler_det_update e _ h_ball_bound_3 i0 _
      (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) hz
  have det_bound_divisibility : IsUnit (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i)) := by
    rw [h_scalar_det_zero]
    exact IsLocalization.map_units Γ(X, X.basicOpen (a i0))
      (⟨a i0, Submonoid.mem_powers _⟩ : Submonoid.powers (a i0))
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen (a i0)),
      f = (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom := ⟨_, rfl⟩
  have hC : ∀ b : k, f (MvPolynomial.C b) = structure_morphism_ring_hom k p (X.basicOpen (a i0)) b := by
    intro b
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.C b) = _
    rw [MvPolynomial.aeval_C, algebra_map_eq_structure_morphism]
  have h_analytic_at_4 : ∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i := by
    intro i
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have h_formally_etale_4 : f.Etale := by
    subst hf
    let inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)) :=
      (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom.toAlgebra
    have : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) _ _ inst :=
      integral_closure_kahler_differential.formally_etale_instance_of_unit_det e w det_bound_divisibility
    have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      IsScalarTower.of_algebraMap_eq fun r => (hC r).symm
    have : Algebra.FiniteType k Γ(X, X.basicOpen (a i0)) :=
      finite_type_affine_section k p ⟨X.basicOpen (a i0), hV⟩
        (algebra_map_eq_structure_morphism k p (X.basicOpen (a i0)))
    have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k
        (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0))
    have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact (⟨inferInstance, inferInstance⟩ :
      Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)))
  obtain ⟨c', hc'⟩ := etale_sections_factor_through_coordinates p hV w f hC h_analytic_at_4 h_formally_etale_4
  have hwi : w (ULift.up i0.down) = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s := by
    rw [ULift.up_down, hw, Function.update_self]
  refine ⟨X.basicOpen (a i0), hV, hxV, n, c', i0.down, ?_, ?_⟩
  · rw [cover_element_bounded_iff_section_in_scaled_ideal k p I m hV c' i0.down, hc' i0.down, hwi]
    have h2 : Ideal.map ((X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom)
        ((iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩)
        = (iterate_ideal_sheaf_op k p I m).ideal ⟨X.basicOpen (a i0), hV⟩ :=
      Scheme.IdealSheafData.map_ideal_basicOpen _ ⟨U, hU⟩ (a i0)
    rw [← h2]
    exact Ideal.mem_map_of_mem _ hs
  · rw [hc' i0.down, hwi]
    have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (X.presheaf.germ_res (homOfLE (X.basicOpen_le (a i0))) x hxV)) s
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    have h4 : (X.presheaf.germ (X.basicOpen (a i0)) x hxV).hom
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
        = (X.presheaf.germ U x hxU).hom s := h3
    rw [h4]
    exact hs1

end Geometry

end ideal_sheaf_smooth_resolution
