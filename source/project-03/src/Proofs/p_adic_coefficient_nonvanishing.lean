module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem p_adic_coefficient_extraction (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ) (l : ι) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z)
      ((teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0) = (z l : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
  have hu : (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule (fun _ : ι => n)) := by
    simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans (map_intCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (z l))

theorem nonvanishing_evaluation_holds : nonvanishing_evaluation_diophantine_approximation_bounds_3 := by
  intro p _ n r H F x y hn hxy
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  rw [map_pow, map_mul, map_stab, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    p_adic_coefficient_extraction p n hn, p_adic_coefficient_extraction p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inl 0) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * (evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inl 1) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) =
      ((x * y : ℤ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    simp [evaluation_point_diophantine_approximation_bounds_3]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (x * y)).1 h0)

end bounded_height_framework.diophantine_approximation_bounds_2
