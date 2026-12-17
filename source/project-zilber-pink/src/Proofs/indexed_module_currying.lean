module
public import Proofs.matrix_subobject_actions

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

attribute [local instance 2000] Pi.Function.module matroid_structure_entropy_decomposition_determinant_4.mod

def derivation_basis_structure {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance indexed_module_add_comm_group {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (derivation_basis_structure ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance indexed_module_module_instance : Module O (derivation_basis_structure ω W) where
  smul a w := multiplicative_action_instance W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change multiplicative_action_instance W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact gl_rep_one w
  mul_smul a b w := by
    change multiplicative_action_instance W (Algebra.leftMulMatrix ω (a * b)) w =
      multiplicative_action_instance W (Algebra.leftMulMatrix ω a) (multiplicative_action_instance W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact action_composition_group_action_height_bounds_2 _ _ w
  smul_zero a := map_zero (multiplicative_action_instance W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (multiplicative_action_instance W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change multiplicative_action_instance W (Algebra.leftMulMatrix ω (a + b)) w =
      multiplicative_action_instance W (Algebra.leftMulMatrix ω a) w + multiplicative_action_instance W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact matrix_vec_mul_add _ _ w
  zero_smul w := by
    change multiplicative_action_instance W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact graded_map_preserves_zero w

def p_adics_uncountable (κ : Type) : (κ → derivation_basis_structure ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem curry_fin_mul_apply (x : κ → derivation_basis_structure ω W) (k : κ) (d : D) : p_adics_uncountable ω W κ x (k, d) = x k d :=
  rfl

theorem curry_commutes_with_matrix_action (t : Matrix κ' κ O) (x : κ → derivation_basis_structure ω W) :
    p_adics_uncountable ω W κ' (multiplicative_action_instance (derivation_basis_structure ω W) t x) = multiplicative_action_instance W (at_4 ω t) (p_adics_uncountable ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [mulVec_apply_x, Fintype.sum_prod_type, curry_fin_mul_apply, mulVec_apply_x]
  change (∑ i, (multiplicative_action_instance W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (mulVec_apply_x (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem integer_matrix_action_coercion (t : Matrix κ' κ ℤ) (x : κ → derivation_basis_structure ω W) :
    multiplicative_action_instance (derivation_basis_structure ω W) (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ' κ O) x = multiplicative_action_instance (derivation_basis_structure ω W) t x := by
  funext k
  rw [mulVec_apply_x, mulVec_apply_x]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem curry_scalar_action_as_matrix [DecidableEq κ] (a : O) (x : κ → derivation_basis_structure ω W) :
    p_adics_uncountable ω W κ (a • x) = multiplicative_action_instance W (at_4 ω (a • (1 : Matrix κ κ O))) (p_adics_uncountable ω W κ x) := by
  rw [← curry_commutes_with_matrix_action, matrix_vec_mul_smul, gl_rep_one]

theorem scalar_mul_compatibility (a : O) (t : Matrix κ' κ ℤ) (x : κ → derivation_basis_structure ω W) :
    a • multiplicative_action_instance (derivation_basis_structure ω W) t x = multiplicative_action_instance (derivation_basis_structure ω W) t (a • x) := by
  rw [← integer_matrix_action_coercion, ← integer_matrix_action_coercion]
  exact ((multiplicative_action_instance (derivation_basis_structure ω W) (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ' κ O)).map_smul a x).symm

end additive_combinatorics_sieve.Field
