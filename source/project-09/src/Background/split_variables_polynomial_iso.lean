import Mathlib
import Background.kahler_differential_basis

namespace ideal_sheaf_smooth_resolution
namespace integral_closure_kahler_differential

open MvPolynomial

section section_name_3

variable (k : Type*) [CommRing k] (ι κ : Type*)

@[reducible] noncomputable def algebra_inclusion_rename_inl :
    Algebra (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) :
      MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ κ) k).toRingHom.toAlgebra

attribute [local instance] algebra_inclusion_rename_inl

theorem is_scalar_tower_rename_inl :
    IsScalarTower k (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]

noncomputable def aeval_split_variables :
    MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ (MvPolynomial ι k) :=
  aeval (Sum.elim (fun i : ι => (C (X i) : MvPolynomial κ (MvPolynomial ι k)))
    (fun j : κ => (X j : MvPolynomial κ (MvPolynomial ι k))))

@[reducible] noncomputable def algebra_split_variables :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) :=
  (aeval_split_variables k ι κ).toRingHom.toAlgebra

end section_name_3

section section_aeval_root

variable (k : Type*) [CommRing k] (ι κ : Type*)

private noncomputable def inverse_split_variables :
    MvPolynomial κ (MvPolynomial ι k) →+* MvPolynomial (ι ⊕ κ) k :=
  eval₂Hom (eval₂Hom (C : k →+* MvPolynomial (ι ⊕ κ) k)
      (fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) k)))
    (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) k))

private theorem inverse_split_on_C_C (a : k) :
    inverse_split_variables k ι κ (C (C a)) = C a := by
  simp [inverse_split_variables]

private theorem inverse_split_on_C_X (i : ι) :
    inverse_split_variables k ι κ (C (X i)) = X (Sum.inl i) := by
  simp [inverse_split_variables]

private theorem inverse_split_on_X (j : κ) :
    inverse_split_variables k ι κ (X j) = X (Sum.inr j) := by
  simp [inverse_split_variables]

private theorem split_on_C (a : k) :
    aeval_split_variables k ι κ (C a) = C (C a) := by
  simp only [aeval_split_variables, MvPolynomial.aeval_C]
  rfl

private theorem split_on_X_inl (i : ι) :
    aeval_split_variables k ι κ (X (Sum.inl i)) = C (X i) := by
  simp [aeval_split_variables]

private theorem split_on_X_inr (j : κ) :
    aeval_split_variables k ι κ (X (Sum.inr j)) = X j := by
  simp [aeval_split_variables]

private theorem inverse_split_left_inverse (p : MvPolynomial (ι ⊕ κ) k) :
    inverse_split_variables k ι κ (aeval_split_variables k ι κ p) = p := by
  induction p using MvPolynomial.induction_on
  next a => rw [split_on_C, inverse_split_on_C_C]
  next q r hq hr => simp only [map_add, hq, hr]
  next q v hq =>
    rcases v with i | j
    · simp only [map_mul, hq, split_on_X_inl, inverse_split_on_C_X]
    · simp only [map_mul, hq, split_on_X_inr, inverse_split_on_X]

private theorem split_left_inverse_on_C (r : MvPolynomial ι k) :
    aeval_split_variables k ι κ (inverse_split_variables k ι κ (C r)) = C r := by
  induction r using MvPolynomial.induction_on
  next a => rw [inverse_split_on_C_C, split_on_C]
  next p q hp hq => simp only [map_add, hp, hq]
  next p i hp => simp only [map_mul, hp, inverse_split_on_C_X, split_on_X_inl]

private theorem split_left_inverse_integral_closure_kahler_differential (q : MvPolynomial κ (MvPolynomial ι k)) :
    aeval_split_variables k ι κ (inverse_split_variables k ι κ q) = q := by
  induction q using MvPolynomial.induction_on
  next r => exact split_left_inverse_on_C k ι κ r
  next p p' hp hp' => simp only [map_add, hp, hp']
  next p j hp => simp only [map_mul, hp, inverse_split_on_X, split_on_X_inr]

private theorem split_variables_bijective :
    Function.Bijective (aeval_split_variables k ι κ) := by
  constructor
  · exact Function.LeftInverse.injective (inverse_split_left_inverse k ι κ)
  · exact fun q => ⟨inverse_split_variables k ι κ q, split_left_inverse_integral_closure_kahler_differential k ι κ q⟩

attribute [local instance] algebra_split_variables

private theorem mv_polynomial_formally_etale :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) := by
  have hb : Function.Bijective
      (algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) :=
    split_variables_bijective k ι κ
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective
      (Algebra.ofId (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) hb)

end section_aeval_root

section section_name_24

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S]

@[reducible] noncomputable def map_polynomial_algebra_instance :
    Algebra (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  (MvPolynomial.map (algebraMap (MvPolynomial ι k) S)).toAlgebra

attribute [local instance] map_polynomial_algebra_instance

theorem algebra_map_eq_map_polynomial (p : MvPolynomial κ (MvPolynomial ι k)) :
    algebraMap (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) p
      = MvPolynomial.map (algebraMap (MvPolynomial ι k) S) p := rfl

end section_name_24

section section_name_44

universe u v

private theorem formally_etale_mvPolynomial_map (R : Type u) [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] [Algebra.FormallyEtale R A] (σ : Type*) :
    @Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ A) _ _
      (RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))) := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ A) :=
    RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))
  have : Algebra.FormallyEtale (MvPolynomial σ R)
      (TensorProduct R (MvPolynomial σ R) A) := inferInstance
  have e : TensorProduct R (MvPolynomial σ R) A ≃ₐ[MvPolynomial σ R] MvPolynomial σ A :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.comm R (MvPolynomial σ R) A).toRingEquiv.trans
        (MvPolynomial.algebraTensorAlgEquiv R A).toRingEquiv)
      (fun p => by
        have hp : algebraMap (MvPolynomial σ R) (TensorProduct R (MvPolynomial σ R) A) p
            = p ⊗ₜ[R] (1 : A) := rfl
        have hq : algebraMap (MvPolynomial σ R) (MvPolynomial σ A) p
            = MvPolynomial.map (algebraMap R A) p := rfl
        rw [hp, hq]
        simp)
  exact Algebra.FormallyEtale.of_equiv e

end section_name_44

section interval_difference_bound

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S]

noncomputable def aeval_sum_elim_algHom : MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ S :=
  aeval (Sum.elim (fun i : ι => (C (mv_polynomial_var_image k ι S i) : MvPolynomial κ S))
    (fun j : κ => (X j : MvPolynomial κ S)))

@[reducible] noncomputable def sum_elim_algebra_instance :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  (aeval_sum_elim_algHom k ι κ S).toRingHom.toAlgebra

attribute [local instance] sum_elim_algebra_instance
attribute [local instance] algebra_split_variables
attribute [local instance] map_polynomial_algebra_instance

theorem isScalarTower_k_mvPoly_sum_elim :
    IsScalarTower k (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => ((aeval_sum_elim_algHom k ι κ S).commutes x).symm

theorem algebra_map_eq_aeval_sum_elim (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) p = aeval_sum_elim_algHom k ι κ S p := rfl

@[simp] theorem algebra_map_X_inl_eq_C (i : ι) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inl i))
      = C (mv_polynomial_var_image k ι S i) := by
  simp [algebra_map_eq_aeval_sum_elim, aeval_sum_elim_algHom]

@[simp] theorem algebra_map_X_inr_eq_X (j : κ) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inr j))
      = (X j : MvPolynomial κ S) := by
  simp [algebra_map_eq_aeval_sum_elim, aeval_sum_elim_algHom]

@[simp] theorem coe_inl_eq_C_coe (i : ι) :
    mv_polynomial_var_image k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i) = C (mv_polynomial_var_image k ι S i) :=
  (eq_algebraMap_X k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)).trans (algebra_map_X_inl_eq_C k ι κ S i)

theorem coe_inl_eq_algebraMap_coe (i : ι) :
    mv_polynomial_var_image k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)
      = algebraMap S (MvPolynomial κ S) (mv_polynomial_var_image k ι S i) := by
  rw [MvPolynomial.algebraMap_eq]
  exact coe_inl_eq_C_coe k ι κ S i

@[simp] theorem coe_inr_eq_X (j : κ) :
    mv_polynomial_var_image k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j) = (X j : MvPolynomial κ S) :=
  (eq_algebraMap_X k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j)).trans (algebra_map_X_inr_eq_X k ι κ S j)

private theorem algebra_map_to_nested_mvPoly_eq (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) p
      = aeval_split_variables k ι κ p := rfl

theorem isScalarTower_k_nested_mvPoly [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    have h1 : algebraMap k (MvPolynomial κ (MvPolynomial ι k)) x
        = C (algebraMap k (MvPolynomial ι k) x) := rfl
    have h2 : algebraMap k (MvPolynomial κ S) x = C (algebraMap k S x) := rfl
    rw [h2, h1, algebra_map_eq_map_polynomial, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S]

theorem isScalarTower_sum_elim_nested [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
      (MvPolynomial κ S) := by
  have := isScalarTower_k_nested_mvPoly k ι κ S
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [algebra_map_eq_aeval_sum_elim, RingHom.comp_apply, algebra_map_to_nested_mvPoly_eq,
      aeval_sum_elim_algHom, aeval_split_variables, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) r
  · rcases v with i | j <;>
      simp [RingHom.comp_apply, algebra_map_eq_aeval_sum_elim, algebra_map_to_nested_mvPoly_eq,
        aeval_sum_elim_algHom, aeval_split_variables, algebra_map_eq_map_polynomial, eq_algebraMap_X]

theorem formallyEtale_sum_elim_mvPoly [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) := by
  have := isScalarTower_k_nested_mvPoly k ι κ S
  have := isScalarTower_sum_elim_nested k ι κ S
  have h1 : Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k)
      (MvPolynomial κ (MvPolynomial ι k)) := mv_polynomial_formally_etale k ι κ
  have h2 : Algebra.FormallyEtale (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
    formally_etale_mvPolynomial_map (MvPolynomial ι k) S κ
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
    (MvPolynomial κ S)

variable (T : Type*) [CommRing T]

theorem alg_map_var_eq_sum_inl [Algebra S T] [Algebra (MvPolynomial κ S) T]
    [IsScalarTower S (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T] (i : ι) :
    algebraMap S T (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k (ι ⊕ κ) T (Sum.inl i) := by
  rw [eq_algebraMap_X k (ι ⊕ κ) T (Sum.inl i),
    IsScalarTower.algebraMap_apply (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T,
    ← eq_algebraMap_X k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i),
    coe_inl_eq_algebraMap_coe k ι κ S i,
    ← IsScalarTower.algebraMap_apply S (MvPolynomial κ S) T]

theorem formally_etale_sum_comp [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial κ S) T] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T := by
  have := formallyEtale_sum_elim_mvPoly k ι κ S
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T

end interval_difference_bound

end integral_closure_kahler_differential
end ideal_sheaf_smooth_resolution
