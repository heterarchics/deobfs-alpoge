module
public import Mathlib

@[expose] public section

open scoped TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sl2_valuation_lifts
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def separates_points_by_algebra_maps (K P : Type) [Field K] [CommRing P] [Algebra K P] : Prop :=
  ∀ p : P, (∀ φ : P →ₐ[K] K, φ p = 0) → p = 0

def push (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : P ⊗[K] A →ₐ[K] R ⊗[K] A :=
  Algebra.TensorProduct.map φ (AlgHom.id K A)

@[simp] theorem push_tmul (φ : P →ₐ[K] R) (p : P) (a : A) : push A φ (p ⊗ₜ a) = φ p ⊗ₜ a := rfl

section Contract
variable {M : Type} [AddCommGroup M] [Module K M]

def dual_base_change (P : Type) [CommRing P] [Algebra K P] (f : Module.Dual K M) : P ⊗[K] M →ₗ[P] P :=
  (TensorProduct.AlgebraTensorModule.rid K P P).toLinearMap ∘ₗ LinearMap.baseChange P f

@[simp] theorem dual_base_change_tmul (f : Module.Dual K M) (p : P) (x : M) : dual_base_change P f (p ⊗ₜ x) = f x • p := by
  simp [dual_base_change]

theorem tensor_product_dual_separates_points {z : P ⊗[K] M} (h : ∀ f : Module.Dual K M, dual_base_change P f z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis K M
  refine (Algebra.TensorProduct.basis P b).forall_coord_eq_zero_iff.mp fun i => ?_
  rw [← h (b.coord i)]
  clear h
  induction z with
  | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
  | add u v hu boolean_component_weight => simp only [map_add, hu, boolean_component_weight]
end Contract

theorem push_commutes_with_dual_pairing (φ : P →ₐ[K] R) (f : Module.Dual K A) (z : P ⊗[K] A) :
    dual_base_change R f (push A φ z) = φ (dual_base_change P f z) := by
  induction z with
  | tmul p a => simp
  | add u v hu boolean_component_weight => simp only [map_add, hu, boolean_component_weight]

theorem separates_points_by_algebra_maps.ext (hP : separates_points_by_algebra_maps K P) {z z' : P ⊗[K] A} (h : ∀ φ : P →ₐ[K] K, push A φ z = push A φ z') : z = z' := by
  refine sub_eq_zero.mp (tensor_product_dual_separates_points fun f => hP _ fun φ => ?_)
  rw [← push_commutes_with_dual_pairing, map_sub, h, sub_self, map_zero]

def den (K : Type) [Field K] : MvPolynomial (Fin 4) K := MvPolynomial.X 0 * MvPolynomial.X 1

theorem den_ne_zero_sl2_valuation_lifts_3 : den K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

abbrev span_relation_cone_pairing_decomposition (K : Type) [Field K] : Type := Localization.Away (den K)

def mk_X_from_element (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) : span_relation_cone_pairing_decomposition K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x)
    (by rintro ⟨_, n, rfl⟩; simpa [den] using h.pow n)

theorem lift_eval_on_algebraMap (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) (p : MvPolynomial (Fin 4) K) :
    mk_X_from_element x h (algebraMap _ (span_relation_cone_pairing_decomposition K) p) = MvPolynomial.aeval x p := by
  simp [mk_X_from_element]

theorem is_sl2_valuation_lifts [Infinite K] : separates_points_by_algebra_maps K (span_relation_cone_pairing_decomposition K) := by
  intro p hp
  obtain ⟨⟨q, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (den K)) p
  dsimp only at hp
  suffices q = 0 by simp [this]
  refine mul_left_cancel₀ den_ne_zero_sl2_valuation_lifts_3 (MvPolynomial.funext fun x => ?_)
  by_cases hx : x 0 * x 1 = 0
  · simp [den, hx]
  have e := congrArg (mk_X_from_element x (isUnit_iff_ne_zero.mpr hx)) (IsLocalization.mk'_spec (span_relation_cone_pairing_decomposition K) q
    ⟨den K ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul, hp, zero_mul, lift_eval_on_algebraMap] at e
  have hq : MvPolynomial.eval x q = 0 := e.symm
  simp [hq]

theorem exists_lifting_for (s t : Rˣ) (a b : R) : ∃ (φ : span_relation_cone_pairing_decomposition K →ₐ[K] R) (s' t' : (span_relation_cone_pairing_decomposition K)ˣ) (a' b' : span_relation_cone_pairing_decomposition K),
    Units.map (φ : span_relation_cone_pairing_decomposition K →* R) s' = s ∧ Units.map (φ : span_relation_cone_pairing_decomposition K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (span_relation_cone_pairing_decomposition K) (.X 0) *
      algebraMap (MvPolynomial (Fin 4) K) (span_relation_cone_pairing_decomposition K) (.X 1)) := by
    simpa [den] using IsLocalization.Away.algebraMap_isUnit (S := span_relation_cone_pairing_decomposition K) (den K)
  refine ⟨mk_X_from_element ![(s : R), t, a, b] (s * t).isUnit, (isUnit_of_mul_isUnit_left hu).unit,
    (isUnit_of_mul_isUnit_right hu).unit, algebraMap (MvPolynomial (Fin 4) K) _ (.X 2),
    algebraMap (MvPolynomial (Fin 4) K) _ (.X 3), ?_, ?_, ?_, ?_⟩
  all_goals try (ext; simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec])
  all_goals exact (lift_eval_on_algebraMap (K := K) _ _ (.X _)).trans (MvPolynomial.aeval_X _ _)
end entropy_decomposition_determinant.probabilistic_independence_bounds.sl2_valuation_lifts
