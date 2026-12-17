import Proofs.valuation_dichotomy_height
import Proofs.kaehler_det_valuation

open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace derivation_frame_existence

theorem two_props_imply_smooth_transcendence_witness : cone_bound_implication_chain.existence_smooth_transcendence_witness → derivation_axioms → existence_of_good_subalgebras := by
  intro lm fourier_transform_sum_a_identity k E _ _ _ _ p τ T fg tb t
  obtain ⟨M, x, x0, bounded_nat_quantifier_transfer, product_over_columns_group_permutation_cost_bounds, real_part⟩ := zeta_theta_valuation_subring.first fg t
  obtain ⟨δ, hδ⟩ := (fourier_transform_sum_a_identity k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, bounded_nat_quantifier_transfer, product_over_columns_group_permutation_cost_bounds⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (bounded_nat_quantifier_transfer 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.fin2_decompose b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, aeval x (X 0 : MvPolynomial (Fin (M + 1)) k) / x (b₀ b) ^ 1 = x 0 / x (b₀ b) := fun b => by rw [aeval_X, pow_one]
  choose S s embed_real_vector using fun b => zeta_theta_valuation_subring.n_lt_T_bound (A := Y.fin2_decompose b) (P := fun σ => zeta_theta_valuation_subring.dual_basis_structure_galois_valuation_descent p (Y.fin2_decompose b) (x 0 / x (b₀ b)) σ) fun q u => by
    obtain ⟨z, a, l, term_one_x, total_scale, -, power_p_minus_one_in_closure, four_vector_interleave⟩ := h b q u
    rw [← w]
    exact zeta_theta_valuation_subring.implies_loc rfl (zeta_theta_valuation_subring.power_product_in Y.adjoin_eq_top_2 Y.x_zero (Y.x_ne b)) hδ q ((w b).trans_ne (div_ne_zero (bounded_nat_quantifier_transfer _) (bounded_nat_quantifier_transfer _))) (fun i => ⟨(term_one_x i).1, (term_one_x i).2.1⟩) total_scale power_p_minus_one_in_closure (four_vector_interleave 0)
  choose D z d using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  refine ⟨q, fun ν => Y.fin2_decompose (e.symm ν).1, fun ν => x 0 / x (b₀ (e.symm ν).1), fun ν => D (e.symm ν), fun ν => z (e.symm ν), fun ν =>
    ⟨⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, m _ 0, div_ne_zero (bounded_nat_quantifier_transfer _) (bounded_nat_quantifier_transfer _), fun a u => ?_, (d _).1⟩, (d _).2.1,
      (d _).2.2.trans_ne (pow_ne_zero _ (s _ _ (e.symm ν).2.2).1)⟩, fun O o => ?_⟩
  · rcases eq_or_ne a 0 with rfl | n
    · rw [mul_zero]
      exact zero_mem _
    · obtain ⟨i, rfl⟩ := real_part a u n
      show x 0 / x (b₀ (e.symm ν).1) * x i ∈ Y.fin2_decompose (e.symm ν).1
      rw [x0, one_div, ← div_eq_inv_mul]
      exact m _ i
  · obtain ⟨b, c⟩ := zeta_theta_valuation_subring.adjoin_contained_in_valuation_subring Y.x_ne O o
    obtain ⟨σ, u, v⟩ := embed_real_vector b O c
    refine e.symm.surjective.exists (p := fun ν => (∀ a ∈ Y.fin2_decompose ν.1, a ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1) |>.1 ⟨⟨b, σ, u⟩, c, ?_⟩
    exact (congrArg O.valuation (d ⟨b, σ, u⟩).2.2).trans ((map_pow _ _ _).trans ((congrArg (· ^ p) v).trans (one_pow p)))

end derivation_frame_existence
