module
public import Proofs.galois_lattice_correspondence
public import Proofs.basis_matrix_lift_properties
public import Proofs.matrix_map_submodule_elimination
public import Proofs.kernel_rank_homomorphism_extension
public import Proofs.submodule_lattice_operations_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace unit_module_span_characterization
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem span_le_submodule (V : M.Sub Unit) (v : Unit → K) : V.vec_single_of_vanishing v ≤ V := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem submodule_le_span_of_nonzero (V : M.Sub Unit) {v : Unit → K} (boolean_component_weight : v () ≠ 0) : V ≤ V.vec_single_of_vanishing v := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ boolean_component_weight, one_smul]

end unit_module_span_characterization

theorem ring_hom_preserves_nonzero_basis {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P)

theorem ext_reduction_compatibility (U : A.M.Sub Unit) : proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (proj_omega_action.ext Unit U) = A.red P U := by
  unfold filter_extension_data.reduce_submodule_mod_p_field_valuation_galois
  rw [proj_omega_action.poly_eq_of_sum_type, matroid_structure_entropy_decomposition_determinant_3.red_commutes_with_sigma_map, finite_strict_complete_distance.product_subobject_map_decomposition]
  obtain ⟨j, hj⟩ := ring_hom_preserves_nonzero_basis ω ι
  apply le_antisymm
  · exact iSup_le fun d => unit_module_span_characterization.span_le_submodule _ _
  · refine (unit_module_span_characterization.submodule_le_span_of_nonzero _ (v := fun k => basis_ring_hom_matrix ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [basis_ring_hom_matrix] using hj

end filter_extension_data

end additive_combinatorics_sieve.Field
