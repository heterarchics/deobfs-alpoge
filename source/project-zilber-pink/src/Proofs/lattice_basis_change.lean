module
public import Proofs.galois_lattice_correspondence
public import Proofs.basis_matrix_lift_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant


namespace basis_change_reduction_commute

theorem basis_change_matrix_commutes_with_reduction {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    basis_ring_hom_matrix ω ι κ' * matrix_map_int_to_ring (algebraic_closure_zmod P) (at_4 ω t) = t.map ι * basis_ring_hom_matrix ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : algebraic_closure_zmod P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, basis_ring_hom_matrix, matrix_map_int_to_ring, Matrix.map_apply, at_4, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end basis_change_reduction_commute

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P)

theorem red_map_le_of_sub_le (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : proj_omega_action.W.M.Sub κ) :
    (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S).map (t.map ι) ≤ proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (S.map (toF t)) := by
  have h_main_bound_2 := (A.image_map_matrix_compatibility P (at_4 ω t) (proj_omega_action.e κ S)).1
  have hF : at_4 b (toF t) = matrix_map_int_to_ring ℚ (at_4 ω t) := field_matrix_toF_int_cast_map ω b hb t
  unfold filter_extension_data.reduce_submodule_mod_p_field_valuation_galois
  rw [proj_omega_action.e_map, hF, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← basis_change_reduction_commute.basis_change_matrix_commutes_with_reduction, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_main_bound_2

end filter_extension_data

end additive_combinatorics_sieve.Field
