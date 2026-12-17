module

public import Proofs.tensor_solution_construction
public import Proofs.resultant_vanishing_multiplicity
public import Proofs.lifted_resultant_frobenius
import Proofs.ring_map_invariant_commute

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.coprime_polynomial_existence

variable {p : ℕ} [Fact p.Prime]

theorem embed_commutes_mobius (f g : (ZMod p)[X]) (v : OnePoint (ZMod p)) :
    lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (reduce_modulo_place f g v) ∧
      lifted_resultant_count f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point (reduce_modulo_place f g v) f g) := by
  have hr : ∀ u : OnePoint (ZMod p), onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p u = u.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := fun _ => rfl
  have h1 : lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (reduce_modulo_place f g v) := by
    rw [hr, hr]
    show reduce_modulo_place (f.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (g.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
        (v.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = (reduce_modulo_place f g v).map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
    exact gl2_transform_polynomials.ternary_invariant_commutes_with_ring_map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) f g v
  refine ⟨h1, ?_⟩
  unfold lifted_resultant_count
  rw [h1, hr, hr]
  show boundary_weight_probabilistic_independence_bounds (v.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (max_nat_degree f g) (linear_combination_at_point ((reduce_modulo_place f g v).map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
      (f.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (g.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))) = _
  rw [gl2_transform_polynomials.one_point_map_commutes, gl2_transform_polynomials.one_point_invariant_under_map]

theorem coprime_pair_on_three_points (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) {e : ℕ} (he : Odd e) :
    ∃ f g : (ZMod p)[X], IsCoprime f g ∧ 1 ≤ max_nat_degree f g ∧ ∃ c : OnePoint (ZMod p) → ℕ,
      ∑ v ∈ N, c v + max_nat_degree f g ≤ (3 * e - 1) / 2 ∧
      (∀ v ∈ N, e - c v ≠ 0 →
        lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) = onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v ∧ e - c v ≤ lifted_resultant_count f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)) ∧
      ∀ s : option_int_type, ∃ t : option_int_type, onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (t.mk_word p) = lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (s.mk_word p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ := he
  have hsum : ∑ v ∈ N, (fun _ => 2 * k + 1) v = 2 * ((3 * (2 * k + 1) - 1) / 2) + 1 := by
    simp only [Finset.sum_const, hN, smul_eq_mul]; omega
  have h_lift_preserves_pair : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      (3 * (2 * k + 1) - 1) / 2 < (fun _ => 2 * k + 1) v + (fun _ => 2 * k + 1) w := by
    intro v _ w _ _
    show (3 * (2 * k + 1) - 1) / 2 < 2 * k + 1 + (2 * k + 1)
    omega
  obtain ⟨f, g, hfg, h1, hd, c, hc, boolean_component_weight⟩ := spectral_character_approximation.coprime_polynomial_existence.exists_coprime_reduction N hN (fun _ => 2 * k + 1) _ hsum h_lift_preserves_pair
  have aeval_gen_zero : ∀ x : OnePoint (ZMod p), ∃ t : option_int_type, t.mk_word p = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe a => exact ⟨some (a.val : ℤ), by simp [option_int_type.mk_word, ZMod.natCast_zmod_val]⟩
  refine ⟨f, g, hfg, h1, c, by omega, ?_, ?_⟩
  · intro v h_weight_cond kernel_nonzero_2
    obtain ⟨-, global_presentation_existence_conjecture_trivial⟩ := boolean_component_weight v h_weight_cond
    obtain ⟨hfix, add_order_eq_n⟩ := global_presentation_existence_conjecture_trivial (show c v < 2 * k + 1 by omega)
    obtain ⟨hr1, norm_inv_two_real_le_one⟩ := embed_commutes_mobius f g v
    refine ⟨by rw [hr1, hfix], ?_⟩
    rw [norm_inv_two_real_le_one, hfix]
    exact add_order_eq_n
  · intro s
    obtain ⟨t, ht⟩ := aeval_gen_zero (reduce_modulo_place f g (s.mk_word p))
    refine ⟨t, ?_⟩
    rw [ht, (embed_commutes_mobius f g (s.mk_word p)).1]

end spectral_character_approximation.lattice_approximation_constructions
