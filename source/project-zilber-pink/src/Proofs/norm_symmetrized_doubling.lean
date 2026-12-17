import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.probabilistic_independence_bounds
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process)

namespace doubling_approximation_via_group_element

private theorem norm_scaled_by_sqrt_two {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    h_mu_property S (sum_elim_coeff a a) 0 = √2 * h_mu_property S a 0 := by
  unfold h_mu_property atom_collection
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_elim_coeff, inner_product_of_Z_up]
  ring

end doubling_approximation_via_group_element

theorem prop_n_main_result : prop_n_doubling_approximation_via_group_element := by
  intro embedding_bounds_implies_sieve_2 transfer approx_implies_alias implication_chain_four key_implies_structure_holds A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c one_point_weighted_sum_probabilistic_independence_bounds hy hc
  obtain ⟨good_seq_witness, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_indep_transform, h_axiom_component, -, -, -, axiom_holds, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  choose I hI using one_point_weighted_sum_probabilistic_independence_bounds.1
  obtain ⟨V, I', hdisj, hV⟩ := h_indep_transform (Finset.univ.biUnion I) z
  have h_trans_basis : realizes_L (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_axiom_component Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      one_point_weighted_sum_probabilistic_independence_bounds (fun _ => le_rfl) (by simp [probability_x])
    simpa using h
  have h_reflect_subset : ∀ β, Loc (V β) := fun β => h_trans_basis.1 (.inr β)
  obtain ⟨g, hoff⟩ := axiom_holds Z V 0 one_point_weighted_sum_probabilistic_independence_bounds.1 h_reflect_subset (by rw [hV.2]; exact one_point_weighted_sum_probabilistic_independence_bounds.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_div_le_self : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)
    omega
  have f_prime_additive := key_implies_structure_holds K hK
  have h_good_seq_witness : K.good_sequence_condition_witness_weighted_valuation c (g • y) := (f_prime_additive.mv g y good_seq_witness.1).2.2.1 c good_seq_witness
  have ht := transfer K.S y (g • y) (f_prime_additive.low c y good_seq_witness hQ) (f_prime_additive.low c (g • y) h_good_seq_witness hQ)
  refine ⟨g, V, h_trans_basis, ⟨?_, ?_⟩, doubling_approximation_via_group_element.norm_scaled_by_sqrt_two K.S a⟩
  · have h := f_prime_additive.box c c y (g • y) good_seq_witness h_good_seq_witness (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (embedding_bounds_implies_sieve_2 K.S).mono ((embedding_bounds_implies_sieve_2 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.twelve_times_sum_over_eta_le_mu, hK.mu_one_nonneg_parameter_bounds_inequalities]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.ratfunc_eval_and_deriv_pair P V w a (g • y) e (i * K.π) := by
        simpa using (approx_implies_alias K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 one_point_weighted_sum_probabilistic_independence_bounds.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := implication_chain_four K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.transpose_2 hP one_point_weighted_sum_probabilistic_independence_bounds.1 h_reflect_subset hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.measurable_matrix_transpose_bound_by_one])⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
