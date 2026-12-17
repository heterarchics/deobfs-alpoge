module

public import Proofs.frobenius_collinearity
public import Proofs.graded_ring_sl2_structure
import Proofs.gauss_sum_ring_hom
import Proofs.shifted_antitone_bound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem separated_frobenius_compatible.local_contribution {L : OnePoint K → bounded_height_hom_structure M} (hL : separated_frobenius_compatible p L) (ha : vanishing_on_special_points p L) (j : ℕ) (G : orthogonal_decomposition_probabilistic_independence_bounds M)
    (hG : ∀ i : ℤ, G.upper_tail_sup i = (L (0 : K)).step (i / p ^ j) ∧ G.B_lt_C i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).map_algEndo (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (L (0 : K)) (L OnePoint.infty) :=
    filtration_bounds_and_binomial_weights.ring_hom_preserves_zero_in_zmod (K := K) p ▸ hL.H_dominates_image (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).ad_equiv_t_scalar_action {a} = 0 := filtration_bounds_and_binomial_weights.ring_hom_preserves_zero_in_zmod (K := K) p ▸ ha (0 : ZMod p)
  let S : filtration_bounds_and_binomial_weights.full_setup_structure M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => finite_strict_complete_distance.filtration_step_compl H_dominates_image (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.local_contribution p rfl ha₀ (v := (1, 1)) (by simp) (filtration_bounds_and_binomial_weights.dist_le_of_map p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem antitone_P_translation_inequality (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).map_algEndo (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).map_algEndo (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).map_algEndo (G.fin_succ_is_type_fn (binomial_coefficient_sequence K 1 1 n)) ≤ P (j - n) :=
  ⟨filtration_bounds_and_binomial_weights.val_neg_one_zero_bound G anti h, filtration_bounds_and_binomial_weights.val_one_one_bound G h⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
