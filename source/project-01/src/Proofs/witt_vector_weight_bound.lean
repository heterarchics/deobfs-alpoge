import Proofs.witt_frobenius_weighted

open MvPolynomial

noncomputable section
namespace bounded_height_framework_2.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section frame_support_weight_bound_witt_vector_weighted_frobenius_2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

omit [Fact p.Prime] in
private theorem coeff_of_X (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K l).coeff j = X ⟨(l, j), Nat.lt_succ_of_le hj⟩ := by
  simp [teichm_ller_lift, const_fin_fun, hj]

omit [Fact p.Prime] in
private theorem witt_vector_single_element (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K l) := fun j hj => by
  rw [coeff_of_X p K m l hj]
  convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

omit [Fact p.Prime] in
private theorem witt_vector_divisibility_zero_witt_vector_weighted_frobenius (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ)
    (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_shifted (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K l) := fun j hj => by
  rw [coeff_of_X p K m l hj, zero_add]
  convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

private theorem support_weight_bound_witt_vector_weighted_frobenius (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ)
    (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)),
      (valuation_weight_filtration.H_det_one B' (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (u v))
    (a : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ∀ b ∈ (pc_pr_decomposition p K m B' (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight u a :=
  valuation_weight_filtration.weight_filtration_mem_iff.1 (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_exact_weight _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero u c) u _ _ _ (fun v _ => hu v)
    fun c hc => by rw [Finset.mem_singleton.1 (support_monomial_subset hc)])

private theorem coeff_in_filter_set [CharP K p] (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ) (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
    (valuation_weight_filtration.H_det_one B' (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (u v) := by
  have h := valuation_weight_filtration.coeff_in_filter_shifted.H_det_one (S := computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (valuation_weight_filtration.weight_filtration_monotone u) (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero u c) B'
    (witt_vector_divisibility_zero_witt_vector_weighted_frobenius p K m u hu) v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

omit [Fact p.Prime] in
private theorem weight_decomposition_sum (b : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    iterated_power_tower_bounded_height_finiteness p b 0 + iterated_power_tower_bounded_height_finiteness p b 1 = Finsupp.weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => p ^ v.1.2) b := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem finsupp_weight_negation {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.weight_nat_to_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

end frame_support_weight_bound_witt_vector_weighted_frobenius_2

theorem frame_support_weight_bound_holds : frame_support_weight_bound_witt_vector_weighted_frobenius_2 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ) (γ : ℤ) (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    support_weight_bound_witt_vector_weighted_frobenius p K m B' u (fun v => by
      have h := valuation_weight_filtration.coeff_in_filter_scaled.H_det_one (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero u c) B' (witt_vector_single_element p K m u γ hu) v.1.1 v.1.2
        (Nat.lt_succ_iff.mp v.2)
      rwa [← hu] at h) a b hb
  have homogeneous_poly_norm_bound_variety_ideal_tools := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_equiv := hle (fun v => -((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [valuation_weight_filtration.weight_nat_to_int_cast (w := fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => p ^ v.1.2),
    valuation_weight_filtration.weight_nat_to_int_cast (w := fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => p ^ v.1.2)] at homogeneous_poly_norm_bound_variety_ideal_tools
  rw [finsupp_weight_negation, finsupp_weight_negation] at h_equiv
  refine ⟨?_, ?_⟩
  · rw [weight_decomposition_sum, weight_decomposition_sum]
    omega
  · have hu (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := support_weight_bound_witt_vector_weighted_frobenius p K m B' _ (coeff_in_filter_set p K m B' _ hu) a b hb
    rw [valuation_weight_filtration.weight_nat_to_int_cast, valuation_weight_filtration.weight_nat_to_int_cast, Nat.cast_le] at h
    exact h

end bounded_height_framework_2.witt_vector_weighted_frobenius
