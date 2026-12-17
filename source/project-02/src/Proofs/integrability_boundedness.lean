import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem integrability_implies_uniform_boundedness : prop_implication_a_lattice_reduction_main_2 := by
  intro hS hE hX hB hPa hC hL hK hR r_expression L _ S G e ζ lam D
  obtain ⟨hd, -, -, h_integrable_9, full_closure_witness, -, -⟩ := hS L S
  obtain ⟨h_main_hypothesis_11, second_component, -, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, -⟩ := hK L S G e ζ lam D
  obtain ⟨r1, -, real_inequality_convexity, zmod4_eval_ring_hom, etale_lifting_2⟩ := hR L S G e ζ lam D
  obtain ⟨f, f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and⟩ := r_expression L S D.degree_parity_cond
  have nn : ∀ {V : Type} [AddCommGroup V] [Module L V] (T : End L V) (W : Submodule L V), 0 ≤ weighted_eigenspace_rank_sum e ζ T W :=
    fun T W => by unfold weighted_eigenspace_rank_sum; positivity
  obtain ⟨x1, -, n0_cubed_le_n⟩ := hX L _ _ e ζ G.T (LinearMap.funLeft L L G.π.symm) _ f r1 fun q hq => by
    funext β
    obtain ⟨β, rfl⟩ := G.π.surjective β
    rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply, f1 _ (r1.map q hq), f1 q hq]
    by_cases h : β ∈ S.two_element_finset
    · rw [if_pos h, if_pos ((degree_formula_local_embedding_approximation β).2.2 h), etale_lifting_2 q hq β (mem_filter.1 h).1]
    · rw [if_neg h, if_neg fun h' => h ((degree_formula_local_embedding_approximation β).2.1 h')]
  rw [f2] at x1
  rw [f2, parametric_hypotheses_imply_cardinality_bound] at n0_cubed_le_n
  have hA : G.A e ζ =
      weighted_eigenspace_rank_sum e ζ G.T (⨆ i, index_var S i) + weighted_eigenspace_rank_sum e ζ (LinearMap.funLeft L L G.π.symm) (grid_pairs L S.two_element_finset S.tail_span) := by
    simp only [galois_descent_data_lattice_reduction_main.A, weighted_eigenspace_rank_sum, n0_cubed_le_n, Nat.cast_add, add_mul, sum_add_distrib]
  have hM : eigenspace_rank_sum_unweighted e ζ G.T (S.poly_degree_bound_structure 2 0) =
      eigenspace_rank_sum_unweighted e ζ G.T (⨆ i, index_var S i) + eigenspace_rank_sum_unweighted e ζ (LinearMap.funLeft L L G.π.symm) (grid_pairs L S.two_element_finset S.tail_span) := by
    simp only [eigenspace_rank_sum_unweighted, n0_cubed_le_n, Nat.cast_add, sum_add_distrib]
  obtain ⟨p1, p2⟩ := hPa L _ e ζ S.two_element_finset S.tail_span G.π D.pos D.prim second_component fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (full_closure_witness D.degree_parity_cond β hn).2 hβ
    ⟨(degree_formula_local_embedding_approximation β).2.2 hβ, h.2, (h_integrable_9 β hn h.1).2.1, (h_integrable_9 β hn h.1).2.2.1, unit_shift_lemma β hβ⟩
  have ind : iSupIndep (index_var S) := fun i => by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨y, -, rfl⟩ h
    have : (⨆ j, ⨆ (_ : j ≠ i), index_var S j) ≤ LinearMap.ker (LinearMap.proj i) := iSup₂_le fun j hj => by
      rintro _ ⟨z, -, rfl⟩
      simp [Pi.single_eq_of_ne hj.symm]
    have h0 : y = 0 := by simpa using this h
    rw [h0, map_zero]
  obtain ⟨B, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := hB L _ _ e ζ G.T (index_var S) G.σ x1 h_main_hypothesis_11 ind real_inequality_convexity
  have hB0 : 0 ≤ 4 * B := le_trans (sum_nonneg fun i _ => Nat.cast_nonneg _) card_le_two_pow_threshold
  have tr : ∀ i φ, G.solution_point_data 1 i φ → 0 < S.d i →
      weighted_eigenspace_rank_sum e ζ G.T (index_var S i) = weighted_eigenspace_rank_sum e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.indicator_divisor i)) ∧
      eigenspace_rank_sum_unweighted e ζ G.T (index_var S i) = eigenspace_rank_sum_unweighted e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.indicator_divisor i)) := fun i φ h hi => by
    have := (hX L _ _ e ζ _ G.T _ (LinearMap.single L S.K i) (hC L _ _ _ φ e ζ _ _ ((pair_five_eq_inv 1 i φ h).2.2 hi)).1
      fun v _ => (zmod4_eval_ring_hom i φ h v).symm).2.2
    simp only [LinearMap.ker_single, inf_bot_eq, show ∀ j, summand_weight ζ (pull (S.X i) φ) ⊥ j = 0 by simp [summand_weight],
      zero_add] at this
    simp only [weighted_eigenspace_rank_sum, eigenspace_rank_sum_unweighted, this, index_var, and_self]
  have le_of_eq_translate : ∀ i, G.σ i = i → weighted_eigenspace_rank_sum e ζ G.T (index_var S i) ≤ G.A e ζ := fun i hi => by
    have := single_le_sum (s := univ.filter fun i => G.σ i = i) (fun i _ => nn G.T (index_var S i))
      (mem_filter.2 ⟨mem_univ i, hi⟩)
    have := nn (LinearMap.funLeft L L G.π.symm) (grid_pairs L S.two_element_finset S.tail_span)
    linarith
  have s0 : 0 ≤ ∑ i with G.σ i = i, weighted_eigenspace_rank_sum e ζ G.T (index_var S i) := sum_nonneg fun i _ => nn _ _
  have shift_two_2 := nn (LinearMap.funLeft L L G.π.symm) (grid_pairs L S.two_element_finset S.tail_span)
  refine ⟨?_, fun i φ h hi => (tr i φ h hi).1 ▸ le_of_eq_translate i h.1, fun i h hi => ?_, ?_⟩
  · have : ∑ i with G.σ i = i, eigenspace_rank_sum_unweighted e ζ G.T (index_var S i) ≤ 2000 * ∑ i with G.σ i = i, weighted_eigenspace_rank_sum e ζ G.T (index_var S i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (D.degree_parity_cond.1 i).1.eq_or_lt with h | h
      · rw [pair_four_eq_and i h.symm]
        simp [eigenspace_rank_sum_unweighted, weighted_eigenspace_rank_sum, show ∀ j, summand_weight ζ G.T ⊥ j = 0 by simp [summand_weight]]
      · obtain ⟨φ, hφ⟩ := pair_four_eq_neg_2 1 i (mem_filter.1 hi).2
        rw [(tr i φ hφ h).1, (tr i φ hφ h).2]
        exact (hL L _ _ _ φ e ζ _ _ ((pair_five_eq_inv 1 i φ hφ).2.2 h)).1
    linarith
  · have h0 : 0 < S.d i := by omega
    by_cases hσ : G.σ i = i
    · obtain ⟨φ, hφ⟩ := pair_four_eq_neg_2 1 i hσ
      refine le_trans ?_ (le_of_eq_translate i hσ)
      rw [(tr i φ hφ h0).1]
      exact (hL L _ _ _ φ e ζ _ _ ((pair_five_eq_inv 1 i φ hφ).2.2 h0)).2 (fun h' => h (by rwa [h'] at hφ)) (by omega)
    · obtain ⟨φ, hφ⟩ := pair_four_eq_neg_2 0 i rfl
      have c2 := (hC L _ _ _ φ e ζ _ _ ((pair_five_eq_inv 0 i φ hφ).2.2 h0)).2.1
      have matrix_divisibility_implies_subspace_preservation : finrank L (index_var S i) = finrank L ((S.X i).R 2 (S.indicator_divisor i)) :=
        (Submodule.equivMapOfInjective _ (Pi.single_injective i) _).finrank_eq.symm
      have four_element_fin_vector : (8 : ℝ) ≤ finrank L (index_var S i) := by exact_mod_cast (by omega : 8 ≤ finrank L (index_var S i))
      have := single_le_sum (s := univ.filter fun i => G.σ i ≠ i) (f := fun i => (finrank L (index_var S i) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_univ i, hσ⟩)
      linarith
  · have : (G.normalized_aeval.card : ℝ) ≤ 8 * weighted_eigenspace_rank_sum e ζ (LinearMap.funLeft L L G.π.symm) (grid_pairs L S.two_element_finset S.tail_span) := by
      unfold galois_descent_data_lattice_reduction_main.normalized_aeval
      convert p2
    linarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
