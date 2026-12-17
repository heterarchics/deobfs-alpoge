import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open Matrix

private theorem submatrix_row_selection {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl

theorem matrix_submatrix_approximation_result : matrix_submatrix_approximation := by
  intro h_intro_param_6 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM h_intro_hypothesis_2 hy h_extra_19 h_ball_def s I
  exact h_intro_param_6 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM h_intro_hypothesis_2 hy h_extra_19
    (fun w i => by rw [submatrix_row_selection]; exact h_ball_def w (I i))

end bounded_height_framework.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
