import Proofs.matrix_gramian_commutator

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace derivation_frame_existence.spectral_sl2_analytic
namespace galois_analytic_division_framework
variable {r : ℕ} (Y Z : Matrix (Fin r) (Fin r) ℂ)
theorem fin_function_fin_equiv_combinatorics : ‖to_int_finsupp Y‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
theorem cons_bit (β : Fin r → ℂ) : squared_norm_vector (Y *ᵥ β) ≤ ‖to_int_finsupp Y‖ ^ 2 * squared_norm_vector β := by
  rw [fin_function_fin_equiv_combinatorics, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun j _ => norm_mul_le (Y i j) (β j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem mod_index : ‖to_int_finsupp (Y * Z)‖ ^ 2 = ∑ j, squared_norm_vector (Y *ᵥ fun i => Z i j) := by
  rw [fin_function_fin_equiv_combinatorics, Finset.sum_comm]
  rfl
end galois_analytic_division_framework
open galois_analytic_division_framework

theorem matrix_embedding_properties_fock_space_operator_algebra_2 : matrix_embedding_properties_fock_space_operator_algebra_3 := fun r => by
  refine ⟨⟨fun Y Z e => Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin r) => v (i, j)) e,
    fun v => ⟨Matrix.of fun i j => v (i, j), rfl⟩⟩, fun Y Z => ⟨?_, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, galois_analytic_division_framework.mod_index Y Z, cons_bit Y, fun a h => ?_⟩⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [galois_analytic_division_framework.mod_index, mul_pow, fin_function_fin_equiv_combinatorics Z, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cons_bit Y _
  · rw [fin_function_fin_equiv_combinatorics, fin_function_fin_equiv_combinatorics, Finset.sum_comm]
    simp
  rcases r.eq_zero_or_pos with rfl | p
  · simp [Subsingleton.elim Y 0]
  have a0 := (norm_nonneg _).trans (h ⟨0, p⟩ ⟨0, p⟩)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((fin_function_fin_equiv_combinatorics Y).trans_le ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end derivation_frame_existence.spectral_sl2_analytic
