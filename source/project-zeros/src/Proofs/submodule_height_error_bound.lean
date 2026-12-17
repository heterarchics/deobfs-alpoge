module

public import Proofs.submodule_dimension_delta
public import Proofs.cyclotomic_padic_valuations
public import Proofs.existence_bound_epsilon

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def define_submodule_from_polynomial_map (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => (A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b)).map (poly_coeff_matrix_matrix_step_filtration_foundations (((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)

theorem height_bound_with_error_step_function_and_node_energy (ℓ : Nat.Primes) {𝔟 : integral_element_structure A.M} (h_basis_le : 𝔟.bdd_above_condition) {b i : ℕ} (hb : 1 ≤ b) (main_hypothesis_chain_two_unconditional : b ≤ i)
    (hi : i ≤ 2 * F.pair_relation_def) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      ENNReal.ofReal (𝔟.rank_in_subset * (i * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) ≤
        (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ (𝔟.b e)).map (F.binomial_matrix_step_function_and_node_energy b e)) (F.define_submodule_from_polynomial_map ℓ 𝔟 b i) +
          ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  obtain ⟨e, he⟩ := cyclotomic_padic_bound.existence_bound_with_epsilon F ℓ h_basis_le hb main_hypothesis_chain_two_unconditional hi hε
  refine ⟨e, ?_⟩
  have hU := cyclotomic_padic_bound.relation_sum_equals_enorm_real_product F ℓ 𝔟 b i
  have distance_triangle_ineq := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b))
    ((A.stab_preserved_under ℓ (𝔟.b e)).map (F.binomial_matrix_step_function_and_node_energy b e) ⊔ F.define_submodule_from_polynomial_map ℓ 𝔟 b i) (F.define_submodule_from_polynomial_map ℓ 𝔟 b i)
  rw [distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties] at distance_triangle_ineq
  unfold define_submodule_from_polynomial_map at distance_triangle_ineq ⊢
  rw [hU] at distance_triangle_ineq
  set s : ℝ := ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_applied_4 : (b : ℝ) ≤ i := by exact_mod_cast main_hypothesis_chain_two_unconditional
  have corollary_Q : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ (i * b - (b : ℝ) ^ 2 / 2) := by nlinarith
  rcases lt_or_ge 𝔟.rank_in_subset 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hr.le hq) hs0)]
    exact zero_le
  · have hy : 0 ≤ 𝔟.rank_in_subset * ((b : ℝ) ^ 2 / 2) * s := by positivity
    have hx : 0 ≤ 𝔟.rank_in_subset * (i * b - (b : ℝ) ^ 2 / 2) * s := by positivity
    have hsum : 𝔟.rank_in_subset * (i * b) * s = 𝔟.rank_in_subset * (i * b - (b : ℝ) ^ 2 / 2) * s + 𝔟.rank_in_subset * ((b : ℝ) ^ 2 / 2) * s := by
      ring
    rw [hsum, ENNReal.ofReal_add hx hy] at distance_triangle_ineq
    have h2 := distance_triangle_ineq.trans (add_le_add he le_rfl)
    have hfin : ENNReal.ofReal (𝔟.rank_in_subset * ((b : ℝ) ^ 2 / 2) * s) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc ENNReal.ofReal (𝔟.rank_in_subset * (i * b - (b : ℝ) ^ 2 / 2) * s) + ENNReal.ofReal (𝔟.rank_in_subset * ((b : ℝ) ^ 2 / 2) * s)
        ≤ _ := h2
      _ = _ := by ring

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
