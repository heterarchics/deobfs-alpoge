import Proofs.special_linear_generation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds bounded_height_framework.algebraic_number_theory_minkowski

private theorem transvection_map_int_cast_witt_vector_teichmuller_main_properties_2 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def transvection_mul_vec_equiv_witt_vector_teichmuller_main_properties_2 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem preserves_transvections_over_witt_vectors : preserves_transvections := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x one_point_weighted_sum_probabilistic_independence_bounds hL
  have hE : proper_analytic_action_data (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => transvection_mul_vec_equiv_witt_vector_teichmuller_main_properties_2 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← transvection_map_int_cast_witt_vector_teichmuller_main_properties_2]
      rfl
    rw [key]
    exact independent_family_measure.equiv_preserves_valid_config one_point_weighted_sum_probabilistic_independence_bounds _
  have fiber_product_construction : ∀ y, module_map_teichmuller.transported_element (finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth _, matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth _, finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth _, finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth _,
    fun y => by rw [fiber_product_construction, fiber_product_construction], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) one_point_weighted_sum_probabilistic_independence_bounds hE (hL i)
  rw [transvection_map_int_cast_witt_vector_teichmuller_main_properties_2] at hp
  rw [fiber_product_construction]
  convert module_map_teichmuller.witt_congruence_pair.identity_2 (ξ Z (L i * Matrix.transvection a b (c : witt_vector_over_Zp p)) (x i)) hε.le using 2

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
