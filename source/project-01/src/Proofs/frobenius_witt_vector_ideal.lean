import Proofs.coefficient_degree_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace frobenius_ghost_witt_identities
open bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_degree_bound_2 {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (alg_closure p)) :
    d_minus p (fun _ : ι => n) (alg_closure p) F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using frobenius_twist_valuation_bound (p := p) (K := alg_closure p) m F 1 1 zero_le_one (fun _ _ => le_rfl)

theorem frobenius_coeff_identity {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (witt_vector_over_Zp p)) :
    (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (teichm_ller_lift p (fun _ : α => n) (alg_closure p)) P).coeff 0 ^ p ^ (n - 1) =
      d_minus p (fun _ : α => n) (alg_closure p) (map (frobenius_iterate_composed_with_constant_coeff (alg_closure p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := eval2_commutes_with_frobenius_rename (p := p) (K := alg_closure p) m (id : α → α) P
  rw [rename_id, frobenius_iterate_composed_constant_coeff_eval] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem wit_vector_ideal_membership {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (den : MvPolynomial α (witt_vector_over_Zp p))
    (num : β → MvPolynomial α (witt_vector_over_Zp p)) (ρ : κ → MvPolynomial α (witt_vector_over_Zp p)) :
    d_minus p (fun _ : (α ⊕ β) ⊕ Bool => n) (alg_closure p) (X (.inr true)) -
            (1 + d_minus p (fun _ : (α ⊕ β) ⊕ Bool => n) (alg_closure p) (X (.inr false)) *
              d_minus p (fun _ : (α ⊕ β) ⊕ Bool => n) (alg_closure p)
                (rename (Sum.inl ∘ Sum.inl) (map (frobenius_iterate_composed_with_constant_coeff (alg_closure p) (n - 1)) den))) ∈
      evaluation_submodule_bounded_height_framework p (alg_closure p) n k (fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : (α ⊕ β) ⊕ Bool => n) (alg_closure p))
        (extended_polynomial_system den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := frobenius_twist_eval2_compatibility (p := p) (K := alg_closure p) m k hk (extended_polynomial_system den num ρ) (fun _ => id) none
  simp only [extended_polynomial_system, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g * (C * B) := by
  have h_pow_identity : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * h_pow_identity + B * h2

end frobenius_ghost_witt_identities

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

open bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem frobenius_ghost_witt_identities in
theorem wit_complex_inductive_step {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.c) (h_in_weight_submodule_2 : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) D.τ D.c)
    (h : D.pullback_hom_alpha D.coeff_zero_power ^ E * B ∈ (D.iterate_next j ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 K) :
    B ∈ D.iterate_next (j + 1) := by
  classical
  have h_c_sq_bound := D.D_c_at_least_four
  have h_pair_elim := D.D_k_prime_bound
  have h_n_ne_zero : D.N + 1 ≤ D.c := by
    have h0 := D.D_c_upper_bound
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.n_positive
  have from_membership : 1 ≤ D.k' := by nlinarith
  have d_const_ge_four : (4 : ℝ) ≤ D.c := by exact_mod_cast h_c_sq_bound
  have h_cast_mul_eq : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast h_pair_elim
  have h_taylor_eq : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have k_div_r_nonneg : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have h_reduction_bound : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast h_n_ne_zero
  have h_e_eq_zero : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have valuation_bound_submodule : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set exists_le_witness := d_minus p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (alg_closure p) (X (.inr true)) with b_in_k0
  set a_anticommutes_with_b := d_minus p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (alg_closure p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, exists_le_witness ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - exists_le_witness ^ g) ^ i with hC
  have h_param_power_bound : D.pullback_hom_alpha D.coeff_zero_power = d_minus p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (alg_closure p)
      (rename (Sum.inl ∘ Sum.inl) (map (frobenius_iterate_composed_with_constant_coeff (alg_closure p) (D.n - 1)) D.den)) := by
    rw [pullback_hom_alpha, coeff_zero_power, frobenius_coeff_identity hn]
    exact (D.main_existence_result _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : exists_le_witness - (1 + a_anticommutes_with_b * D.pullback_hom_alpha D.coeff_zero_power) ∈ D.target_submodule_def := by
    rw [h_param_power_bound]
    exact wit_vector_ideal_membership hn from_membership D.den D.num D.ρ
  have hX1 : ∀ l, d_minus p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (alg_closure p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 1 := fun l => by
    simpa using frobenius_degree_bound_2 (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (alg_closure p))
  have hDN : D.pullback_hom_alpha D.coeff_zero_power ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.N := by
    rw [h_param_power_bound]
    refine filter_monotone_in_gamma ?_ (frobenius_degree_bound_2 hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((map_total_degree_leq_original_frobenius_iterate_valuation _ D.den).trans D.den_total_degree_le_n)
  have hUg : exists_le_witness ^ g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 g := by
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 (.inr true)) g
  have pure_shimura_hypothesis : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => filter_monotone_in_gamma ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have strong_kernel_prop : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (E * g) := by
    have hY : 1 - exists_le_witness ^ g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 g := sub_mem (one_in_filtered_module_at_zero (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => filter_monotone_in_gamma ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - exists_le_witness ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.c :=
    sub_mem (one_in_filtered_module_at_zero (by positivity)) (filter_monotone_in_gamma (by linarith) (hX1 _))
  have h_witness_81 : -a_anticommutes_with_b * D.pullback_hom_alpha D.coeff_zero_power ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.c :=
    filter_monotone_in_gamma (by linarith) (norm_set_mul (neg_mem (hX1 (.inr false))) hDN)
  have h_g_le_n_2 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - exists_le_witness) * S = 1 - exists_le_witness ^ g := by
    have := geom_sum_mul exists_le_witness g
    linear_combination (-1 : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - exists_le_witness ^ g) ^ E = exists_le_witness ^ g * C := by
    have := geom_sum_mul (1 - exists_le_witness ^ g) E
    rw [← hC] at this
    linear_combination this
  have intertwining_structured_decomposition_partition_3 : D.var_selector j = .inr true := by simp [var_selector, hj]
  have hex : D.finsupp_of_fin_function j = D.c + 1 := by simp [finsupp_of_fin_function, hj]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : D.bound j = D.c := by simp [bound, hj]
  unfold iterate_next Witt_null_submodule_construction
  refine bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.nullspace_membership_step (filter_monotone_in_gamma ?_ hB) (by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact h_in_weight_submodule_2) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (alg_closure p) {d_minus p _ (alg_closure p) (X (D.var_selector j)) ^ D.finsupp_of_fin_function j} ⊔ D.target_submodule_def ⊔ D.iterate_next j) *
    weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k'
  rw [intertwining_structured_decomposition_partition_3, hex, split B S C exists_le_witness (-a_anticommutes_with_b) (D.pullback_hom_alpha D.coeff_zero_power) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := submodule_valuation_mul h (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 pure_shimura_hypothesis E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (neg_mem (hX1 (.inr false))) E))
    refine mixed_submodule_monotone (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [h_g_le_n_2]
    nlinarith
  ·
    have hxy : (1 - exists_le_witness) - -a_anticommutes_with_b * D.pullback_hom_alpha D.coeff_zero_power ∈ D.target_submodule_def := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := submodule_valuation_mul (degree_at_least_pow_diff (by positivity) h1U h_witness_81 hxy E) (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 pure_shimura_hypothesis E) hB)
    refine mixed_submodule_monotone (le_sup_right.trans le_sup_left) ?_ h3
    rw [h_g_le_n_2]
    nlinarith
  ·
    have hCB := norm_set_mul strong_kernel_prop hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (filter_monotone_in_gamma ?_ hCB)
    rw [h_g_le_n_2]
    nlinarith

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
