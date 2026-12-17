module

public import Proofs.separated_section
public import Proofs.sl2_filtered_module
import Proofs.gauss_sum_embedding
import Proofs.shifted_antitone_bound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem separated_section_structure.local_contribution {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L) (ha : vanishing_on_special_points p L) (j : ℕ)
    (G : orthogonal_decomposition_probabilistic_independence_bounds M)
    (hG : ∀ i : ℤ, G.upper_tail_sup i = (L (0 : K)).step (i / p ^ j) ∧
      G.lower_tail_sup i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) ≤
      (L (1 : K)).step (β - n / p ^ j) := by
  have h0 := filtration_bounds_and_binomial_weights.embed_zero_teichmuller_lift_aggregation (K := K) p
  have a0 : ∀ a, (L (0 : K)).measure_m_equals_opaque_constant {a} = 0 := fun a => by rw [← h0]; exact ha _ a
  have o := hL.weight_inverse_exists (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  rw [h0, filtration_bounds_and_binomial_weights.ring_hom_preserves_infinity] at o
  let S : filtration_bounds_and_binomial_weights.full_setup_structure M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => o.is_compl (a0 a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.local_contribution p rfl a0 (v := (1, 1)) (by simp) (filtration_bounds_and_binomial_weights.distance_bound_via_approximation_data_sieve_approximation_bounds_2 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem antitone_P_translation_inequality (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K 1 1 n)) ≤ P (j - n) :=
  ⟨filtration_bounds_and_binomial_weights.val_neg_one_zero_bound G anti h, filtration_bounds_and_binomial_weights.eval_neg_one_eq_eval_one G h⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
