module
public import Proofs.effective_solution_property
public import Proofs.kernel_height_transfer

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem height_composition_with_algebra_map {Ω : Type} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] :
    has_effective_solution_property fun o => (algebraMap (F o) (k o)).comp (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence (F := F) (H := H) o) := by
  refine ⟨fun b hb => ?_, fun m n _ _ M b h => ?_, fun m n _ _ M c γ _ l hγ hl => ?_⟩
  · apply Subtype.ext
    funext o
    have := hb o
    rw [RingHom.comp_apply, map_eq_zero] at this
    exact this.trans (map_zero (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence (F := F) (H := H) o)).symm
  · exact bounded_subring_linear_recurrence_and_polynomial_bounds.surjectivity_from_fiberwise_solvability M b k h
  · exact bounded_subring_linear_recurrence_and_polynomial_bounds.uniform_height_bound_kernel M k c γ hγ l hl

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
