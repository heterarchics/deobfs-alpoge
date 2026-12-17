import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem hypothesis_implies_conclusion_holds : hypothesis_implies_conclusion_lattice_reduction_valuation_main_results := by
  rintro hT k V V' _ _ _ _ _ b ν ν' _ _ ⟨r, e, rfl, h⟩ ⟨r', e', rfl, h'⟩
  obtain ⟨on, sp⟩ := hT k V V' b ν ν' r r' e e' h h'
  refine ⟨⟨_, _, sp, on⟩, fun s hs h1 => ?_, fun v frame_derivative_formula v' hv' => ?_⟩
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp.ge hs)
    refine sum_mem fun p _ => ?_
    rw [smul_tmul']
    exact pure_tensor_in_span_box ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
      (valuation_scaled_basis_eq_bound h _ _).trans_le ((orthonormal_basis_norm_bound on a p).trans h1)⟩ ⟨Submodule.subset_span ⟨_, rfl⟩, (valuation_basis_eq_one h' _).le⟩
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 frame_derivative_formula
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv'
    have := on fun p => x (finProdFinEquiv.symm p).1 * x' (finProdFinEquiv.symm p).2
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => (x p.1 * x' p.2) • e p.1 ⊗ₜ[k] e' p.2,
      Fintype.sum_prod_type] at this
    simp only [← smul_tmul_smul, ← tmul_sum, ← sum_tmul] at this
    rw [this]
    exact Finset.sup_le fun p _ => by rw [map_mul]; exact mul_le_mul' (orthonormal_basis_norm_bound h x _) (orthonormal_basis_norm_bound h' x' _)

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
