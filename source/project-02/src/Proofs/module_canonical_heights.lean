import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration
import Proofs.witt_vector_dual_basis

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem module_main_result_3 : prop_c_implies_d := by
  intro k V V' _ _ _ _ _ U'
  refine ⟨fun I U s hs h => ?_, fun U => ?_⟩
  · obtain ⟨r, u, q, -, hq, -, q_bracket_bound, rfl⟩ := witt_vector_additive_property_instance k V V' ⊤ U' s hs
    obtain ⟨g, -, hg⟩ := dual_basis_exists_lattice_reduction_valuation_main_results hq
    refine Submodule.sum_mem _ fun l _ => pure_tensor_in_box_submodule ((Submodule.mem_iInf _).2 fun p => ?_) (q_bracket_bound l)
    have := box_submodule_induction (p := fun s => TensorProduct.rid k V ((g l).lTensor V s) ∈ U p)
      (fun u hu q _ => by simpa using (U p).smul_mem _ hu) (fun s t h1 h2 => by simpa using add_mem h1 h2) (h p)
    simpa [hg] using this
  · have e := LinearEquiv.ofInjective (TensorProduct.mapIncl U U')
      (Module.Flat.tensorProduct_mapIncl_injective_of_right U U')
    rw [show LinearMap.range (TensorProduct.mapIncl U U') = box U U' from TensorProduct.range_mapIncl U U'] at e
    exact ⟨by rw [← e.finrank_eq, finrank_tensorProduct], fun _ _ => Module.Finite.equiv e⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
