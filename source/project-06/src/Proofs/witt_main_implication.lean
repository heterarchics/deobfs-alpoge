import Proofs.witt_vector_approximation_4
import Proofs.witt_vector_filtration_3

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core hilbert_nullstellensatz_core.submodule_weight_bounds bounded_height_framework.E.diophantine_approximation_main_4.witt_vector_ideal_membership
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 zero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 real_weight_function_witt_vector_weight_filtration specialized_shifted_monomial_map witt_algebra_map support_exact_submodule support_bounded_submodule specialized_aeval main_truncation_properties ghost_map_properties_witt_vector_weight_filtration_2 coeff_support_intersection witt_mul_support_property degree_bound_coefficient_witt_vector_weight_filtration witt_frobenius_correction_poly modified_weight_function_witt_vector_weight_filtration)

theorem witt_main_implication_holds : witt_main_implication_chain := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn four_element_fin_vector τ u p _ ρ E hτ hρ
  rintro _ ⟨B, b_le_approximation, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have h_tau_coeff_bound := fun l => bounded_height_framework.E.diophantine_approximation_main_4.main_inequality_framework.tau_coefficient_quadratic_bound (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, da_exists⟩ := (hΦ ι Unit (m + 1) s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_closed_sublevel_iff.2 fun a ha => (weighted_sum_monotone_in_weights (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_tau_coeff_bound l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (Nat.cast_nonneg _))
        simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := evaluation_of_sl2_at_point (r := eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (height_product_height_and_lattice_definitions (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have lemma_nat_inequality : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k := by
    have power_2 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := power_2 4 (by norm_num)
    have h3 := power_2 3 (by norm_num)
    have h4 := power_2 1 (by norm_num)
    rw [degree_bound_coefficient_witt_vector_weight_filtration, count_bound_formula]
    nlinarith
  have sigma_tendsto_at_top : 2 * k ≤ scaled_k_pow8 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [scaled_k_pow8]
    omega
  generalize witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k τ = Φ at dA da_exists phi ⊢
  generalize hz : (Sum.elim (fun i => witt_frobenius_correction_poly (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (E i))
    fun i => WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) m.succ_pos).toRingHom
      (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (height_product_height_and_lattice_definitions (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) ρ) B) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i) *
        teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr i)) B) := by
    rw [ev_map_commute, ev_map_commute]
    refine DFunLike.congr_fun (ev_truncate_congruence fun i => ?_) B
    have t := fun y => truncate_map_ev_teichmuller (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1))
          (weighted_degree_shift_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times (m + 1) k τ) (E i) (ρ i))) :=
      valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [tree_truncation_data.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) ∧ specialized_shifted_monomial_map p _ (m + 1) k hn τ (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) (X * Φ A) ∈
        evaluation_submodule_bounded_height_framework p _ (m + 1) (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (height_product_height_and_lattice_definitions (s := s) (m + 1) k τ E ρ u)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k : ℝ)) :=
    ⟨(weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) ⊓
      (evaluation_submodule_bounded_height_framework p _ (m + 1) (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (height_product_height_and_lattice_definitions (s := s) (m + 1) k τ E ρ u)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k : ℝ))).comap ({
          toFun := specialized_shifted_monomial_map p _ (m + 1) k hn τ (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← morphism_evaluation_at_points, e]
  refine submodule_weight_bounds.alg_hom_maps_into_submodule _ fun a ha => ?_
  have lo := mem_closed_superlevel_iff.1 (eval_inl_inr_ideal_membership b_le_approximation).1 a ha
  have hi := mem_closed_sublevel_iff.1 (eval_inl_inr_ideal_membership b_le_approximation).2 a ha
  obtain ⟨N, β, a', e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have drop_first_var_aeval : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 bounded_rational_projection_from_linear_map).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have shift_two := mul_le_mul_of_nonneg_left hi m0
  have param_constraints := (Nat.cast_le (α := ℝ)).2 lemma_nat_inequality
  have q_bracket_bound : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have pm_identity : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 shift_two param_constraints dA da_exists hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have degree_triple : (N' : ℝ) / (p : ℝ) ^ m = degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have period_matrix_col0 := Frobenius_preserves_ideal_membership e2
  have between_points_inequality : β * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (N' / (p : ℝ) ^ m) := monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 bounded_height_and_index_main_implication dA)
  rw [morphism_evaluation_at_points, e1, mul_assoc]
  refine ⟨monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equiv_scaled_bound.1 period_matrix_col0) between_points_inequality), ?_⟩
  rw [specialized_shifted_monomial_map, Nat.add_sub_cancel, hN', (law N N' _ _).1 period_matrix_col0 (membership_equiv_scaled_bound.2 between_points_inequality), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_closed_superlevel_iff.2 fun x hx => ?_, mem_closed_sublevel_iff.2 fun x hx => ?_⟩, rfl⟩
    (monotone_submodule_weight_bounds ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 nonzero_weight_existence_main_implication_chains_2 da_exists)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), eval_rename_sum_inr_eq_aeval_map]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), eval_rename_sum_inr_eq_aeval_map]
    refine ((weighted_sum_monotone_in_weights (fun l => ?_) a).trans hi).trans (by exact_mod_cast sigma_tendsto_at_top)
    unfold indicator_function_graded_ideal_witt_constructions
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
