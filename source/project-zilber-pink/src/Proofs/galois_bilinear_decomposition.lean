module
public import Proofs.trace_dual_basis_2
public import Proofs.galois_action_preservation
public import Proofs.witt_submodule_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace additive_combinatorics_sieve.Field.trace_dual_basis_galois_matrices
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace scalar_matrix_bilinear_decomposition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem matrix_scalar_action_expansion (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    multiplicative_action_instance W (at_4 b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [mulVec_apply_x, Fintype.sum_prod_type]
  simp [at_4]

theorem bilinear_map_with_galois_action_expansion (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    multiplicative_action_instance W (scaled_length b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [mulVec_apply_x, Fintype.sum_prod_type]
  simp [scaled_length, Fintype.sum_prod_type]

theorem basis_repr_galois_summation (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem bilinear_map_decomposition_by_galois (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => multiplicative_action_instance W (scaled_length b) x (r, σ)) =
      ∑ c : D, multiplicative_action_instance W (at_4 b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i => x (i, ((), c))) := by
  funext p
  rw [bilinear_map_with_galois_action_expansion, Finset.sum_apply]
  simp only [matrix_scalar_action_expansion]
  exact Finset.sum_comm

theorem bilinear_map_tensor_decomposition (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => multiplicative_action_instance W (scaled_length b) x (r, σ)) =
      multiplicative_action_instance W ((1 : Matrix Unit Unit ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ)
        (∑ i : D, multiplicative_action_instance W (at_4 b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k => x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [bilinear_map_with_galois_action_expansion, mulVec_apply_x, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_apply, matrix_scalar_action_expansion,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, galois_action_matrix_field_valuation_galois, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, basis_repr_galois_summation, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end scalar_matrix_bilinear_decomposition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace scalar_matrix_bilinear_decomposition

theorem scalar_map_le_self (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro v boolean_component_weight
  obtain ⟨u, hu, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 boolean_component_weight
  rw [matrix_vec_mul_smul, gl_rep_one]
  exact S.1.smul_mem a hu

theorem scalar_matrix_preserves_element_membership (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    multiplicative_action_instance _ (at_4 h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := by
  have hle : (h.e Unit S).map (at_4 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (scalar_map_le_self h S a)
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hle (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨z, hz, rfl⟩)

end scalar_matrix_bilinear_decomposition

theorem galois_orbit_intersection_bound (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).pair_map_from_product (h.e Unit T)).map (scaled_length h.b) ≤
      matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.p_adic_main_theorem σ Unit T) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  obtain ⟨hcol, height_bound_bilinear⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_product_membership_entropy_decomposition_determinant.1 hx
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun σ => ?_
  rw [map_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, h.ext_automorphism_action]
  refine ⟨?_, ?_⟩
  · rw [scalar_matrix_bilinear_decomposition.bilinear_map_decomposition_by_galois]
    exact Submodule.sum_mem _ fun c _ => scalar_matrix_bilinear_decomposition.scalar_matrix_preserves_element_membership h S _ (hcol ((), c))
  · rw [scalar_matrix_bilinear_decomposition.bilinear_map_tensor_decomposition]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2
      ⟨_, Submodule.sum_mem _ fun i _ => scalar_matrix_bilinear_decomposition.scalar_matrix_preserves_element_membership h T _ (height_bound_bilinear ((), i)), rfl⟩

end additive_combinatorics_sieve.Field.trace_dual_basis_galois_matrices
