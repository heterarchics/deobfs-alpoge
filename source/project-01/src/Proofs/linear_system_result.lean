import Proofs.ideal_saturation_main_2
import Proofs.jacobian_determinant_props
set_option autoImplicit false

theorem ideal_saturation_main_theorems.main_result_8 : ideal_saturation_main_theorems.cramer_rule_determinant := by
  intro N c A _ G κ j
  have r := fun f => (ideal_saturation_main_theorems.holomorphic_approximation.row G (Fin.cons j κ) f :)
  refine ⟨fun f => ((r f).trans (ideal_saturation_main_theorems.holomorphic_approximation.linear_map_preserves_reduction _ f _)).trans (Finset.sum_congr rfl fun i _ => congrArg _ (r _).symm), ideal_saturation_main_theorems.holomorphic_approximation.jacobi_determinant_duplicate_row_zero G _, ideal_saturation_main_theorems.holomorphic_approximation.sqrt_2 G κ j, fun d h i => ?_,
    fun B _ ψ f => ideal_saturation_main_theorems.holomorphic_approximation.map_subst_x G _ ψ f⟩
  have q := ideal_saturation_main_theorems.holomorphic_approximation.homogeneous_derivative_sum (Fin.cons j κ) (fun l : Fin (c + 1) => (ideal_saturation_main_theorems.holomorphic_approximation.hom G h fun a => (Fin.cons j κ : Fin (c + 1) → Fin N) (l.succAbove a)).C_mul ((-1) ^ l.1)) i
  rw [← r] at q
  exact q
