import Proofs.twisted_weight_transference
import Proofs.adjugate_partial_update

open scoped NNReal
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def graded_piece_linear_map {A : Type} [CommRing A] (y : ι → A) : (is_norm_on_R2 dep → A) →+ (is_norm_on_R2 dep → A) where
  toFun := step_update dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [step_update]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [step_update, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjective_morphism {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (graded_piece_linear_map (dep := dep) y) := fun v =>
  ⟨step_update dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [graded_piece_linear_map, step_update]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem index_bounded_by_n_transference_main (hd : ∀ l, dep l ≤ n) (β : partition_block dep) : partition_block.snd_2 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end bounded_height_framework.G
