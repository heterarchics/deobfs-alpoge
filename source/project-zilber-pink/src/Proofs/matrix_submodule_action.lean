import Proofs.submodule_transfer_morphism

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace tensor_extension_data
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : ring_like_structure_on_relation} (h : tensor_extension_data T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def matrix_submodule_action (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t))

theorem matrix_action_int_compat (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.matrix_submodule_action ω (matrix_map_int_to_ring (𝓞 𝔽) t) X = X.map t := by
  have hc : matrix_map_int_to_ring ℤ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) = scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [matrix_submodule_action, change_ring_block_matrix, hc, ← h.map, OrderIso.symm_apply_apply]

theorem matrix_action_mul_matrix_action_submodule_transfer (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrix_submodule_action ω (t * s) X = h.matrix_submodule_action ω t (h.matrix_submodule_action ω s X) := by
  rw [matrix_submodule_action, matrix_submodule_action, matrix_submodule_action, OrderIso.apply_symm_apply, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, basis_map_mul]

theorem matrix_action_sup (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.matrix_submodule_action ω t (X ⊔ X') = h.matrix_submodule_action ω t X ⊔ h.matrix_submodule_action ω t X' := by
  rw [matrix_submodule_action, matrix_submodule_action, matrix_submodule_action, (h.e ι).map_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, (h.e κ).symm.map_sup]

theorem matrix_action_add_le (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrix_submodule_action ω (t + t') X ≤ h.matrix_submodule_action ω t X ⊔ h.matrix_submodule_action ω t' X := by
  rw [matrix_submodule_action, matrix_submodule_action, matrix_submodule_action, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, basis_map_add]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [matrix_vec_mul_add]
  exact add_mem (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 le_sup_left (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩))
    (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 le_sup_right (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩))

end tensor_extension_data

namespace filter_extension_data
variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (ℓ : Nat.Primes) {T' : ring_like_structure_on_relation}
  (h : tensor_extension_data (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_action_module_bound (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.matrix_submodule_action ω t (E.submodule_transfer_morphism ℓ h ι S) ≤ E.submodule_transfer_morphism ℓ h κ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) := by
  change (h.e κ).symm ((h.e ι (E.submodule_transfer_morphism ℓ h ι S)).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t)) ≤
    (h.e κ).symm (A.conjugate_tau ℓ (E.st.e κ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t))))
  rw [submodule_transfer_simp, (h.e κ).symm.le_iff_le, E.st.map, matrix_det_basis_change E.b_eq]
  exact A.op_commutes_with ℓ _ _

end filter_extension_data
end bounded_height_framework.algebraic_number_theory_minkowski
