module
public import Proofs.cone_decomposition_slices
public import Proofs.cone_difference_lift
public import Proofs.inner_product_shift_invariance
public import Proofs.moment_recurrence_orthogonality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space sub_5

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : saturation_set → σ → ZMod (p ^ n)}

theorem cone_measure_triple_relation (ha : decreasing_truncated_sequence_prop n a) (hE : proper_analytic_action_data E) :
    probabilistic_independence_bounds.witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) (mollifier_function_construction S n a E) (digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ha
  have hp : 3 ≤ p := by have := S.prime_bound_3; omega
  have hγ : ∀ m, polynomial_function_family p (cone_difference_lift p a m) := fun m =>
    sub_5.bounded_lift_in_cone ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have diag_conjugator_low_eigenvalue : ∀ m i, measurable_bdd_above_on_Ico p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact measurable_bdd_above_on_Ico.const (p := p) 0
  obtain ⟨matrix_block_diagonal_support, hb_cast_k, -⟩ := proper_analytic_action_data.dep_surjective_index hE (modular_update_probability.loc_implies_indep_trivial hE.1)
  obtain ⟨h_le_two_s_minus_t, -, -, h_weyl_norm, -⟩ := main_decomposition_properties (D := D) hE hb_cast_k
  have d_k_le_g := (S.cone_nonempty_and_members_in_E hE).1
  have h_compact_covering := cone_pairing_decomposition.span_is_submodule (D := D) hE
  have h_cone_in_dense : ∀ m, m < n → S.G (cone_difference_lift p a m) n (m + 1) E ∈ {x | Cone (S.def_dense_subspace_set n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have det_product_in_relation : ∀ m, digit_weighted_sum D n (low p a m) E ∈ cone_pairing_decomposition.polynomial_span_set D E := fun m => ⟨_, diag_conjugator_low_eigenvalue m, rfl⟩
  have h_inner_product_eq_2 : ∀ k m, m < k → k < n → fin_sum_inclusion (S.G (cone_difference_lift p a k) n (k + 1) E) (S.G (cone_difference_lift p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * inner_product_module_map_teichmuller p (cone_difference_lift p a k) (cone_difference_lift p a m) := by
    intro k m main_conjunction_third_group_holds main_result_q_submodule_and_formal_series
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have inner_product_ortho : ∀ k m, m < k → k < n → fin_sum_inclusion (digit_weighted_sum D n (low p a k) E) (digit_weighted_sum D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * inner_product_module_map_teichmuller p (cone_difference_lift p a k) (cone_difference_lift p a m) := by
    intro k m main_conjunction_third_group_holds main_result_q_submodule_and_formal_series
    rw [(weight_family_linearity (D := D) (diag_conjugator_low_eigenvalue k) (diag_conjugator_low_eigenvalue m) 1 hE).2.2]
    have log_height_bound_2 : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then inner_product_module_map_teichmuller p (cone_difference_lift p a k) (cone_difference_lift p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [inner_product_module_map_teichmuller, dense_data_structure.dense_system_measure_is_canonical D hp]
    rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → probabilistic_independence_bounds.witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E)
      (span_of_finset_pairwise (Finset.range k) fun m => S.G (cone_difference_lift p a m) n (m + 1) E)
      (span_of_finset_pairwise (Finset.range k) fun m => digit_weighted_sum D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, convex_finset_sum_and_digit_independence.finsum_empty_is_zero]; exact witt_congruence_pair.identity_2 _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W n E) (box_sum_with_base W n matrix_block_diagonal_support E)
          (span_of_finset_pairwise (Finset.range j) fun m => digit_weighted_sum D n (low p a m) E) := fun j => by
        rw [cone_pairing_decomposition.evaluation_finite_sum_cone_pairing_decomposition (D := D) hE _ fun q i => diag_conjugator_low_eigenvalue q i]
        exact h_weyl_norm _ fun i => by rw [Finset.sum_apply]; exact summable_preserves_property_p _ fun q => diag_conjugator_low_eigenvalue q i
      have h_inner_bound_2 : fin_sum_inclusion (span_of_finset_pairwise (Finset.range k) fun m => digit_weighted_sum D n (low p a m) E) (digit_weighted_sum D n (low p a k) E) ≤
          fin_sum_inclusion (span_of_finset_pairwise (Finset.range k) fun m => S.G (cone_difference_lift p a m) n (m + 1) E) (S.G (cone_difference_lift p a k) n (k + 1) E) := by
        rw [hermitian_trace_form_symmetric, hermitian_trace_form_symmetric (span_of_finset_pairwise _ _), (cone_finite_sum_in_cone h_compact_covering (det_product_in_relation k) k fun i _ => det_product_in_relation i).2,
          (cone_finite_sum_in_cone d_k_le_g (h_cone_in_dense k (by omega)) k fun i hi => h_cone_in_dense i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [inner_product_ortho k m hm (by omega), h_inner_product_eq_2 k m hm (by omega)])
      rw [convex_finset_sum_and_digit_independence.finsum_range_succ d_k_le_g fun i hi => h_cone_in_dense i (by omega),
        convex_finset_sum_and_digit_independence.finsum_range_succ h_compact_covering fun i _ => det_product_in_relation i]
      have hk' : probabilistic_independence_bounds.witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) (S.G (cone_difference_lift p a k) n (k + 1) E) (digit_weighted_sum D n (low p a k) E) :=
        S.g_satisfies_truncated_pairing (hγ k) (by omega) hE
      exact (busemann_parallel_dist_comparison h_le_two_s_minus_t (hY k) (h_weyl_norm _ (diag_conjugator_low_eigenvalue k)) (ih (by omega)) hk').2 h_inner_bound_2
  have hsum : (span_of_finset_pairwise (Finset.range n) fun m => digit_weighted_sum D n (low p a m) E) =
      digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) E := by
    rw [cone_pairing_decomposition.evaluation_finite_sum_cone_pairing_decomposition (D := D) hE _ fun q i => diag_conjugator_low_eigenvalue q i]
    refine cone_pairing_decomposition.product_distribution_equal_weights (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact cone_telescoping_decomposition hanti house_zero_eq_zero_house_function_and_theta_polynomials hi μ
  rw [← hsum]
  exact key n le_rfl

theorem satisfies_approximation_property (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hF : proper_analytic_action_data F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (cone_module_from_family S n A F).measure_m_equals_opaque_constant ∧
      ∫ t, t ^ (2 * k) ∂(cone_module_from_family S n A F).measure_m_equals_opaque_constant ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * p_adic_norm_formula (cone_module_from_family S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.prime_bound_3; omega
  let E : σ → saturation_set → ZMod (p ^ n) := fun α ω => F ω α
  have hE : proper_analytic_action_data fun ω α => E α ω := hF
  obtain ⟨fiberwise_indep, hind⟩ := indep_pi_iff.1 hE
  have h_k_g_snd : ∀ α i, measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) := fun α i =>
    (sub_5.bounded_lift_in_cone ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have box_extension_bound : ∀ α, probabilistic_independence_bounds.witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n (E α)) (mollifier_function_construction S n (A α) (E α))
      (digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) (E α)) := fun α => cone_measure_triple_relation S (hA α) (fiberwise_indep α)
  have hdx := fun α => witt_congruence_pair.distribution_concentration_property (D := D) (fiberwise_indep α) hp (h_k_g_snd α) (box_extension_bound α)
  have hdy := fun α => witt_congruence_pair.distribution_concentration_property (D := D) (fiberwise_indep α) hp (h_k_g_snd α)
    (witt_congruence_pair.identity_2 (weighted_sum_construction_probabilistic_independence_bounds W n (E α)) (digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) (E α)))
  have hN := sum_inner_product_bilinear (x := fun α => mollifier_function_construction S n (A α) (E α))
    (y := fun α => digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) (E α)) (V := fun α => weighted_sum_construction_probabilistic_independence_bounds W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (cone_construction_is_cone S (hA α)).eqv.span_implies (fiberwise_indep α)⟩)
    (fun α => ⟨(weight_family_is_admissible (D := D) (j := n) (h_k_g_snd α)).valid_implies_well_formed _ (fiberwise_indep α),
      (weight_family_is_admissible (D := D) (j := n) (h_k_g_snd α)).eqv.span_implies (fiberwise_indep α)⟩)
    (fun α => measurable_and_measurable_set (W := W) (fiberwise_indep α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) box_extension_bound
  obtain ⟨𝒦, cone_indep_bounds⟩ := existence_of_kernel_family D hE
  have hb : ∀ α, ∀ i < n, D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) (distribution_concentration_property p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    cone_indep_bounds.convolution_decomposition_under_partition (h_k_g_snd α i) α i hi
  have hY : (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) (E α)) =
      D.combine_integrals (fun q : σ × Fin n => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A q.1 q.2)) (fun q : σ × Fin n => distribution_concentration_property p q.2 ∘ E q.1) := by
    have H_product_rule := cone_finset_sum_product cone_indep_bounds.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A q.1 q.2)) (distribution_concentration_property p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at H_product_rule
    unfold dense_data_structure.combine_integrals
    rw [H_product_rule]
    refine convex_finset_sum_and_digit_independence.finite_sum_congruence_scaled_grid_lattice_3 fun α _ => ?_
    exact convex_finset_sum_and_digit_independence.finsum_range_eq_univ_fin cone_indep_bounds.flat (hb α)
  have hU : proper_analytic_action_data fun ω (q : σ × Fin n) => (distribution_concentration_property p q.2 ∘ E q.1) ω := cone_pairing_decomposition.multivariate_to_univariate hE
  have hsub : subgaussian_moment_bound (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) (E α)) := by
    rw [hY]
    exact dense_data_structure.subgaussian_moment_bound_for_field_element_sum D (γ := fun q : σ × Fin n => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A q.1 q.2)) (fun q => h_k_g_snd q.1 q.2)
      (E := fun q : σ × Fin n => distribution_concentration_property p q.2 ∘ E q.1) hU hp
  obtain ⟨analyticity_hyp_2, h_red, -⟩ := hN.measure_m_equals_opaque_constant
  have hk := hsub k
  rw [← analyticity_hyp_2, ← h_red] at hk
  exact hk

end additive_combinatorics_sieve.Cone
