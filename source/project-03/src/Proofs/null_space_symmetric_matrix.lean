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
  {Ω' : Matrix n' n' ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem null_space_symmetric_matrix_formula {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : connected_decomposition_group_action (Fin g) 8) (h : Ω.IsSymm) :
    null_theta_series_def.null Ω b = ex ((scaled_rational_vector_pair b).1 ⬝ᵥ (scaled_rational_vector_pair b).2 : ℚ) * gaussian_lattice_product Ω (replace_form (scaled_rational_vector_pair b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : embed_real_to_complex_complex_exponential_fundamentals (replace_form (scaled_rational_vector_pair b)).1 = x := funext fun i => by simp [hx, embed_real_to_complex_complex_exponential_fundamentals, replace_form, scaled_rational_vector_pair]
  have a₂ : embed_real_to_complex_complex_exponential_fundamentals (replace_form (scaled_rational_vector_pair b)).2 = y := funext fun i => by simp [hy, embed_real_to_complex_complex_exponential_fundamentals, replace_form, scaled_rational_vector_pair]
  have a₃ : (((scaled_rational_vector_pair b).1 ⬝ᵥ (scaled_rational_vector_pair b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, scaled_rational_vector_pair, dotProduct]
  rw [gaussian_lattice_product, ring_automorphism_lifting.K.scaled_width_nnreal, affine_transform, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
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
