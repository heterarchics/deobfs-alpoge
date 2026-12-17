import Mathlib
import Background.formally_smooth_witt_vector
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.kahler_differential_etale
import Background.scheme_structure_morphism
import Background.kahler_derivation_etale
import Background.stalk_ideal_germ
import Background.derivation_power_ideal
import Background.stalk_ideal_transform
import Background.normalized_blowup_sequence

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

namespace integral_closure_kahler_differential

theorem formally_etale_derivations_commute (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (T : Type*) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [Algebra.FormallyEtale (MvPolynomial ι k) T]
    (i j : ι) (a : T) :
    kaehler_differential_derivation k ι T i (kaehler_differential_derivation k ι T j a)
      = kaehler_differential_derivation k ι T j (kaehler_differential_derivation k ι T i a) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : ⁅kaehler_differential_derivation k ι T i, kaehler_differential_derivation k ι T j⁆ = (0 : Derivation k T T) := by
    refine derivation_unique_formally_etale k ι T T _ _ ?_
    intro l
    rw [Derivation.commutator_apply]
    simp only [kaehler_differential_derivation_on_generators]
    split_ifs <;> simp
  have h2 : ⁅kaehler_differential_derivation k ι T i, kaehler_differential_derivation k ι T j⁆ a = 0 := by
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]; simp
  rw [Derivation.commutator_apply] at h2
  linear_combination h2

end integral_closure_kahler_differential

private theorem dual_derivations_exist_ideal_sheaf_smooth_resolution (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (A : Type*) [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    (e : Module.Basis ι A (KaehlerDifferential k A)) (w : ι → A)
    (det_bound_divisibility : IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (w i))) :
    ∃ D : ι → Derivation k A A,
      (∀ i j : ι, D i (w j) = if i = j then 1 else 0) ∧
      (∀ i j : ι, ∀ a : A, D i (D j a) = D j (D i a)) := by
  let _ : Algebra (MvPolynomial ι k) A :=
    (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] A).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [RingHom.algebraMap_toAlgebra]
      simp [MvPolynomial.algebraMap_eq]
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    integral_closure_kahler_differential.formally_etale_instance_of_unit_det e w det_bound_divisibility
  have hypothesis_name : ∀ i : ι, integral_closure_kahler_differential.mv_polynomial_var_image k ι A i = w i := by
    intro i
    rw [integral_closure_kahler_differential.eq_algebraMap_X, RingHom.algebraMap_toAlgebra]
    simp
  refine ⟨fun i => integral_closure_kahler_differential.kaehler_differential_derivation k ι A i, ?_, ?_⟩
  · intro i j
    rw [← hypothesis_name j]
    exact integral_closure_kahler_differential.kaehler_differential_derivation_on_generators k ι A i j
  · intro i j a
    exact integral_closure_kahler_differential.formally_etale_derivations_commute k ι A i j a

theorem local_dual_derivations_exist (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    ∃ (h : ℕ) (x : Fin h → A) (D : Fin h → Derivation k A A),
      Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ∧
      (∀ i j : Fin h, D i (x j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : A, D i (D j a) = D j (D i a)) := by
  obtain ⟨g, w, J, hgq, -, h_deformation, -, h_det_pos, -⟩ :=
    integral_closure_kahler_differential.standard_smooth_localization_jacobian_condition k ι S q A
  let _ : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have halg : (algebraMap (MvPolynomial ι k) A)
      = (algebraMap S A).comp (algebraMap (MvPolynomial ι k) S) := rfl
  have : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun z => by rw [halg]; rfl
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S,
        ← IsScalarTower.algebraMap_apply k S A]
  have : Algebra.FormallyEtale S A := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have : Algebra.FormallySmooth k A := Algebra.FormallySmooth.comp k (MvPolynomial ι k) A
  obtain ⟨e, he⟩ : ∃ e : Module.Basis ι A (KaehlerDifferential k A),
      IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) := by
    refine ⟨integral_closure_kahler_differential.kaehler_differential_basis_integral_closure_kahler_differential k ι A, ?_⟩
    rw [← integral_closure_kahler_differential.det_kahler_differential_compat k ι S A w, ← h_det_pos]
    exact IsLocalization.map_units (M := q.primeCompl) A ⟨g, hgq⟩
  obtain ⟨D, hD, h_d_mul_d_inv⟩ :=
    dual_derivations_exist_ideal_sheaf_smooth_resolution k ι A e (fun i => algebraMap S A (w i)) he
  obtain ⟨h, scaled_chain_ratio_function, hix, hrange⟩ :
      ∃ (h : ℕ) (scaled_chain_ratio_function : Fin h → ι), Function.Injective scaled_chain_ratio_function ∧ Set.range scaled_chain_ratio_function = (↑J : Set ι) := by
    refine ⟨J.card, fun i => ((J.equivFin.symm i : {a : ι // a ∈ J}) : ι), ?_, ?_⟩
    · intro a b hab
      exact J.equivFin.symm.injective (Subtype.ext hab)
    · ext l
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact (J.equivFin.symm i).2
      · intro hl
        exact ⟨J.equivFin ⟨l, hl⟩, by simp⟩
  have h_set_eq_singleton : (algebraMap S A) '' (w '' (↑J : Set ι))
      = Set.range fun i => algebraMap S A (w (scaled_chain_ratio_function i)) := by
    rw [← hrange]
    ext a
    constructor
    · rintro ⟨b, ⟨l, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨w (scaled_chain_ratio_function i), ⟨scaled_chain_ratio_function i, ⟨i, rfl⟩, rfl⟩, rfl⟩
  refine ⟨h, fun i => algebraMap S A (w (scaled_chain_ratio_function i)), fun i => D (scaled_chain_ratio_function i), ?_, ?_, ?_⟩
  · rw [← h_deformation, Ideal.map_span, h_set_eq_singleton]
  · intro i j
    rw [hD]
    simp only [show (scaled_chain_ratio_function i = scaled_chain_ratio_function j) ↔ (i = j) from ⟨fun hc => hix hc, fun hc => by rw [hc]⟩]
  · intro i j a
    exact h_d_mul_d_inv (scaled_chain_ratio_function i) (scaled_chain_ratio_function j) a

theorem smooth_over_char_zero_instance (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalk_algebra_from_spec k p x
    ∃ (h : ℕ) (y : Fin h → X.presheaf.stalk x)
      (D : Fin h → Derivation k (X.presheaf.stalk x) (X.presheaf.stalk x)),
      Ideal.span (Set.range y) = IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (∀ i j : Fin h, D i (y j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : X.presheaf.stalk x, D i (D j a) = D j (D i a)) := by
  let _ := stalk_algebra_from_spec k p x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p x
  let _ := structure_morphism_algebra k p U
  let _ := c.algebra
  let _ : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  have := c.chart_algebra_formally_etale hU
  have := c.chart_scalar_tower
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    stalk_is_scalar_tower k p U x hxU (algebra_map_eq_structure_morphism k p U)
      (stalk_algebra_map_eq_ring_hom k p x) rfl
  have : IsLocalization ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal).primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have := smooth_stalk_noetherian k p x
  let _ : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (stalk_ring_hom_from_spec k p x)).toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsLocalRing.ResidueField.algebraMap_eq]
      rfl
  have := residue_field_formally_smooth_smooth_morphism k p x rfl
  exact local_dual_derivations_exist k (ULift.{u} (Fin m)) Γ(X, U)
    ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal) (X.presheaf.stalk x)

theorem order_function_additive (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I J : X.IdealSheafData) (x : X) :
    ideal_sheaf_order (I * J) x = ideal_sheaf_order I x + ideal_sheaf_order J x := by
  let _ := stalk_algebra_from_spec k p x
  have := smooth_stalk_noetherian k p x
  obtain ⟨h, y, D, h_deformation, hD, h_d_mul_d_inv⟩ := smooth_over_char_zero_instance k p x
  simp only [ideal_sheaf_order_def, stalk_map_mul]
  exact valuation_ideal_mul_additive y D h_deformation hD h_d_mul_d_inv (fun n hn => natural_number_is_unit_in_char_zero_stalk k p x hn)
    (stalk_ideal I x) (stalk_ideal J x)

theorem order_function_power (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (c : ℕ) (x : X) :
    ideal_sheaf_order (I ^ c) x = (c : ℕ∞) * ideal_sheaf_order I x := by
  let _ := stalk_algebra_from_spec k p x
  have := smooth_stalk_noetherian k p x
  obtain ⟨h, y, D, h_deformation, hD, h_d_mul_d_inv⟩ := smooth_over_char_zero_instance k p x
  simp only [ideal_sheaf_order_def, stalk_map_pow]
  exact valuation_ideal_pow y D h_deformation hD h_d_mul_d_inv (fun n hn => natural_number_is_unit_in_char_zero_stalk k p x hn)
    (stalk_ideal I x) c

theorem ennreal_mul_cancel_left {c : ℕ} (hc : 1 ≤ c) (m : ℕ) (a : ℕ∞) :
    (c : ℕ∞) * (m : ℕ∞) ≤ (c : ℕ∞) * a ↔ (m : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
    have hc0 : (c : ℕ∞) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    have htop : (c : ℕ∞) * ⊤ = ⊤ := by simp [hc0]
    simp [htop]
  | coe n =>
    constructor
    · intro hle
      have h' : c * m ≤ c * n := by exact_mod_cast hle
      have h'' : m ≤ n := Nat.le_of_mul_le_mul_left h' (by omega)
      exact_mod_cast h''
    · intro hle
      have h' : m ≤ n := by exact_mod_cast hle
      have h'' : c * m ≤ c * n := Nat.mul_le_mul (le_refl c) h'
      exact_mod_cast h''

theorem order_scaled_by_power (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    ideal_sheaf_vanishing_set (I ^ c) (c * m) = ideal_sheaf_vanishing_set I m := by
  ext x
  rw [ideal_sheaf_vanishing_set_mem, ideal_sheaf_vanishing_set_mem, order_function_power k p I c x, Nat.cast_mul]
  exact ennreal_mul_cancel_left hc m (ideal_sheaf_order I x)

end ideal_sheaf_smooth_resolution
