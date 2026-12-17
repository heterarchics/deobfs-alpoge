module
public import Proofs.matrix_subobject_actions

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

attribute [local instance 2000] Pi.Function.module matroid_structure_entropy_decomposition_determinant_4.mod

def bounded_dependence_structure {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance indexed_module_add_comm_group {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (bounded_dependence_structure ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance indexed_module_module_instance : Module O (bounded_dependence_structure ω W) where
  smul a w := base_tag_true W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change base_tag_true W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact matrix_vec_mul_one w
  mul_smul a b w := by
    change base_tag_true W (Algebra.leftMulMatrix ω (a * b)) w =
      base_tag_true W (Algebra.leftMulMatrix ω a) (base_tag_true W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact tensor_action_mul _ _ w
  smul_zero a := map_zero (base_tag_true W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (base_tag_true W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change base_tag_true W (Algebra.leftMulMatrix ω (a + b)) w =
      base_tag_true W (Algebra.leftMulMatrix ω a) w + base_tag_true W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact matrix_vec_mul_add _ _ w
  zero_smul w := by
    change base_tag_true W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact zero_matrix_split_and_selection w

def curry_indexed_module (κ : Type) : (κ → bounded_dependence_structure ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem curry_indexed_module_apply (x : κ → bounded_dependence_structure ω W) (k : κ) (d : D) : curry_indexed_module ω W κ x (k, d) = x k d :=
  rfl

theorem curry_commutes_with_matrix_action (t : Matrix κ' κ O) (x : κ → bounded_dependence_structure ω W) :
    curry_indexed_module ω W κ' (base_tag_true (bounded_dependence_structure ω W) t x) = base_tag_true W (basis_matrix_lift ω t) (curry_indexed_module ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [mulVec_apply_x, Fintype.sum_prod_type, curry_indexed_module_apply, mulVec_apply_x]
  change (∑ i, (base_tag_true W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (mulVec_apply_x (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem integer_matrix_action_coercion (t : Matrix κ' κ ℤ) (x : κ → bounded_dependence_structure ω W) :
    base_tag_true (bounded_dependence_structure ω W) (tocomputable_with_exp_bound t : Matrix κ' κ O) x = base_tag_true (bounded_dependence_structure ω W) t x := by
  funext k
  rw [mulVec_apply_x, mulVec_apply_x]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem curry_scalar_action_as_matrix [DecidableEq κ] (a : O) (x : κ → bounded_dependence_structure ω W) :
    curry_indexed_module ω W κ (a • x) = base_tag_true W (basis_matrix_lift ω (a • (1 : Matrix κ κ O))) (curry_indexed_module ω W κ x) := by
  rw [← curry_commutes_with_matrix_action, matrix_vec_mul_smul, matrix_vec_mul_one]

theorem scalar_mul_compatibility (a : O) (t : Matrix κ' κ ℤ) (x : κ → bounded_dependence_structure ω W) :
    a • base_tag_true (bounded_dependence_structure ω W) t x = base_tag_true (bounded_dependence_structure ω W) t (a • x) := by
  rw [← integer_matrix_action_coercion, ← integer_matrix_action_coercion]
  exact ((base_tag_true (bounded_dependence_structure ω W) (tocomputable_with_exp_bound t : Matrix κ' κ O)).map_smul a x).symm

end additive_combinatorics_sieve.Field
