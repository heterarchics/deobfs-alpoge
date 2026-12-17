import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration
import Proofs.witt_vector_dual_basis

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem tensor_norm_product_basis_property_lattice_reduction_valuation_main_results_2 : tensor_norm_product_basis_hypothesis_alias := by
  intro k V V' _ _ _ _ _ b ν ν' r r' e e' h h'
  refine ⟨fun a => IsLeast.csInf_eq ⟨⟨_, a, _, fun p => ⟨_, ⟨Submodule.subset_span ⟨_, rfl⟩, (valuation_basis_eq_one h _).le⟩, _,
    ⟨Submodule.subset_span ⟨_, rfl⟩, (valuation_basis_eq_one h' _).le⟩, rfl⟩,
    fun p => Finset.le_sup (f := fun p => b (a p)) (Finset.mem_univ p), rfl⟩, ?_⟩, ?_⟩
  · rintro s ⟨n, c, q, hq, hc, frame_derivative_formula⟩
    obtain ⟨g, g1, g2⟩ := dual_basis_exists_lattice_reduction_valuation_main_results (basis_linear_independent_lattice_reduction_valuation_main_results h)
    obtain ⟨g', modular_existence_of_good_triple, h_mul_le_mul_19⟩ := dual_basis_exists_lattice_reduction_valuation_main_results (basis_linear_independent_lattice_reduction_valuation_main_results h')
    refine Finset.sup_le fun p _ => ?_
    have := congrArg (LinearMap.mul' k k ∘ₗ map (g (finProdFinEquiv.symm p).1) (g' (finProdFinEquiv.symm p).2)) frame_derivative_formula
    rw [map_sum, map_sum, Finset.sum_eq_single p (fun p' _ hp => by
      simp only [map_smul, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, g2, h_mul_le_mul_19, ite_zero_mul_ite_zero]
      rw [if_neg fun hh => hp (finProdFinEquiv.symm.injective (Prod.ext hh.1 hh.2)).symm, smul_zero]) (by simp)] at this
    simp only [map_smul, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, g2, h_mul_le_mul_19, if_true, smul_eq_mul,
      mul_one] at this
    rw [this]
    refine b.map_sum_le fun i _ => ?_
    obtain ⟨v, ⟨v1, v2⟩, v', ⟨v1', v2'⟩, hi⟩ := hq i
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 v1
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 v1'
    rw [← hi, map_tmul, LinearMap.mul'_apply, g1, modular_existence_of_good_triple, map_mul, map_mul]
    exact (mul_le_of_le_one_right' (mul_le_one' ((orthonormal_basis_norm_bound h x _).trans v2) ((orthonormal_basis_norm_bound h' x' _).trans v2'))).trans (hc i)
  · rw [box, Submodule.map₂_span_span]
    congr 1
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv (i, j), by simp only [Equiv.symm_apply_apply]; rfl⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
