import Proofs.witt_vector_approximation_4
import Proofs.witt_ring_weight_filtration
import Proofs.witt_vector_coeff

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_3 (index_type_v1 index_type_v2 nonzero_label zero_label scaled_k_pow8 combined_aeval_witt system_polynomials_witt_vector_weight_filtration variable_power_element second_main_existence_of_decomposition valuation_single_p_pow_eq_one)

private theorem coeff_zero_pow_prime_membership {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : triplet_structure p σ (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ evaluation_submodule_bounded_height_framework p K (m + 1) k' r := by
  let v : tree_node_tree_pullback_submodule (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree := valuation_single_p_pow_eq_one (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_coeff]
    rfl

private theorem eq_empty_index {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ) (j : Fin s) :
    eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      combined_aeval_witt (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (mv_poly_variable_map u) (Sum.inr ((j, ()), 1)) := by
  simp [eval_witt_polynomial_diophantine_approximation_main_9, height_product_height_and_lattice_definitions, combined_aeval_witt, system_polynomials_witt_vector_weight_filtration]

theorem bezout_decomposition_witt_as_public_theorem : bezout_decomposition_witt := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have scaled_k_pow8_eq : 1 ≤ scaled_k_pow8 k := by
      have z_sub_x_ne_zero := Nat.one_le_pow 8 k hk
      unfold scaled_k_pow8
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeff_zero_pow_prime_membership p (probabilistic_independence_bounds.positive_valuation_set p) m (scaled_k_pow8 k) scaled_k_pow8_eq (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (height_product_height_and_lattice_definitions (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [eq_empty_index]
    exact second_main_existence_of_decomposition ι Empty Unit n s k hn τ Empty.elim (mv_poly_variable_map u) p j () a G

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
