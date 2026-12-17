import Proofs.theta_function_lattice_3
import Proofs.computable_function_closure
import Proofs.standard_etale_chart
import Proofs.null_theta_series

open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry
open galois_stabilizer_arithmetic
open scoped InnerProductSpace
noncomputable section
namespace lattice_reindexing_linear_maps

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : field_structure_def} [NumberField M] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem null_space_symmetric_matrix_formula {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) (h : Ω.IsSymm) :
    null_theta_series_def.null Ω b = ex ((project_to_tail b).1 ⬝ᵥ (project_to_tail b).2 : ℚ) * relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : cast_to_complex (replace_form (project_to_tail b)).1 = x := funext fun i => by simp [hx, cast_to_complex, replace_form, project_to_tail]
  have a₂ : cast_to_complex (replace_form (project_to_tail b)).2 = y := funext fun i => by simp [hy, cast_to_complex, replace_form, project_to_tail]
  have a₃ : (((project_to_tail b).1 ⬝ᵥ (project_to_tail b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, project_to_tail, dotProduct]
  rw [relation_data_fast_growing_bounds_algebraic, ring_automorphism_lifting.K.root_element, affine_transform, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end lattice_reindexing_linear_maps

end
