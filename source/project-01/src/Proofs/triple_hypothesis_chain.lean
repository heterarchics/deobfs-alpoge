import Proofs.matrix_gramian_commutator

open Matrix
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic

theorem triple_hypothesis_implies_opaque_conclusion : matrix_embedding_properties_fock_space_operator_algebra_3 → gramian_properties → nearby_commutator_inequality → determinant_exp_inequality := by
  intro family_restrict_to_inl gp curry_pair r p T U V N x ε du hN e0 e1 t1
  obtain ⟨-, g_at_base, -, -, g1, -⟩ := gp _ p fun b => to_int_finsupp (x b)
  have a := g1 fun a => to_int_finsupp (V * N a * Uᴴ)
  have e : (of fun a b => ⟪to_int_finsupp (V * N a * Uᴴ), to_int_finsupp (x b)⟫_ℂ) = of fun a b => ⟪to_int_finsupp (N a), to_int_finsupp (Vᴴ * x b * U)⟫_ℂ := by
    ext a b
    rw [of_apply, of_apply, ((family_restrict_to_inl r).2 _ _).1, ((family_restrict_to_inl r).2 _ _).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have b : ∏ a, ‖to_int_finsupp (V * N a * Uᴴ)‖ ^ 2 ≤ Real.exp (∑ a, (6 * ε + 2 * ‖to_int_finsupp T‖ ^ 4 - ‖to_int_finsupp (Tᴴ * N a - N a * Tᴴ)‖ ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => le_trans ?_ (Real.add_one_le_exp _)
    have := curry_pair r T (N a) U V ε du (hN a).1 e0 e1 t1
    rw [(hN a).2] at this
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← neg_sub, Real.exp_neg] at b
  rw [← e, ← le_mul_inv_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left b g_at_base)

end derivation_frame_existence.spectral_sl2_analytic
