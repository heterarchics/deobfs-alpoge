import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem prop_j_implication_holds : prop_j_implication_chain_five_hypotheses := by
  intro grothendieck_group K nm cn L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have cl := grothendieck_group.def_X
  obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
  have z0 := fun i => (K.vertex L Ω F t ht C.X b S M hM.pre i).2.2
  have e := fun n hn q hq => (cn L Ω F t ht C.X b S M hM.pre n hn q hq).2
  refine ⟨?_, fun n' hn' q hq q' hq' => ?_⟩
  · obtain ⟨r, q, hq, hon⟩ := hM.dim (fun i => (C.X.D (M.z i) ^ n)⁻¹) (C.X.R n 0)
      (fun h => inv_ne_zero (zpow_ne_zero n (z0 S.pos.some)) (congrFun h _)) (cl.h_finite_dim_7 _ _ _)
    refine ⟨r, q, hq, fun a => ?_⟩
    rw [← hon a, derivation_interpolation_data.ν, e n hn _ (hq ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))]
    simp only [reduction_problem_data.minimal_bound_implies_main, div_eq_mul_inv]
  · have m : q * q' ∈ C.X.R (n + n') 0 := (frame_R_characterization cl).2 fun P =>
      P.val_mono_valuation_algebraic_properties_3 (le_of_eq (by simp; ring)) (P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((frame_R_characterization cl).1 hq P) ((frame_R_characterization cl).1 hq' P))
    refine ⟨m, ?_⟩
    rw [derivation_interpolation_data.ν, derivation_interpolation_data.ν, derivation_interpolation_data.ν, e _ (by omega) _ m, e n hn q hq, e n' hn' q' hq']
    refine Finset.sup_le fun i hi => ?_
    rw [reduction_problem_data.minimal_bound_implies_main, zpow_add₀ (z0 i), mul_div_mul_comm, map_mul]
    exact mul_le_mul' (Finset.le_sup (f := fun i => M.minimal_bound_implies_main C.X n i q) hi)
      (Finset.le_sup (f := fun i => M.minimal_bound_implies_main C.X n' i q') hi)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
