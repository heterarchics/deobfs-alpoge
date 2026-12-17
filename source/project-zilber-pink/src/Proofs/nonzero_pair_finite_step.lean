module
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem nonzero_pair_satisfies_finite_step_condition {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) :
    h.finite_step_range_condition (E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L))) := by
  classical
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, fun a => ?_⟩
  · refine (E.tomatrix_step_function_data_structure.divided_power_range_finite.image (fun b => b.box_sum_over_finite_set ((p.1 : L), (p.2 : L)))).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (E.tomatrix_step_function_data_structure.step_of_eval_map_decomposition _ a).symm⟩
  · rw [E.tomatrix_step_function_data_structure.step_of_eval_map_decomposition _ a, E.tomatrix_step_function_data_structure.div_pow_map_eq_map _ hq]
    exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (E.tomatrix_step_function_data_structure.unit_step_membership (fun v b => (E.fin v).2 b) _ _).1

end additive_combinatorics_sieve.Field.field_error_bound_existence
