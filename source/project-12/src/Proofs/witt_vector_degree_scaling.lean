module
public import Proofs.witt_vector_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem membership_monotone_in_upper_bound {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 y :=
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans h

theorem power_preserves_membership_graded_valuation_witt_vectors {Q : computable_with_exp_bound K dep} {k : ℕ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 hQ a
  push_cast
  exact h

end degree

theorem eval_poly_pow_linear {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (κ : combinatorial_data_structure Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n}
    {R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : tower_data_probabilistic_independence_bounds Φ s => n} (h : κ.witt_vector_height_bounds 𝓜 l E p n c Q R) (a : ℕ) :
    combinatorial_data_structure.witt_vector_height_bounds 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW boolean_component_weight
  have key := h S T Θ v u hdl hW boolean_component_weight
  have hg : combinatorial_data_structure.defect_term 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = combinatorial_data_structure.defect_term 𝓜 κ l E v u ^ a := by
    show v (𝓜.lattice_elem_from_scalars κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.lattice_elem_from_scalars κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : combinatorial_data_structure.sub_fin_succ 𝓜 { κ with N := a * κ.N } v u = combinatorial_data_structure.sub_fin_succ 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem degree_increment_implies_combined_property : implies_combined_property := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ prod_monic hk => ?_⟩
  obtain ⟨m, J, A, h, hh, total_coeff_degree, scaled_eval_bound, comap_eq_p⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (Q₀ ^ a) (pow_ne_zero a prod_monic) (power_preserves_membership_graded_valuation_witt_vectors hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, total_coeff_degree.trans (le_max_left _ _), scaled_eval_bound, fun i =>
    ⟨membership_monotone_in_upper_bound (comap_eq_p i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (power_preserves_membership_graded_valuation_witt_vectors hR₀ a) (eval_poly_pow_linear 𝓜 κ hF a) (J i) (comap_eq_p i).1
  exact ⟨R', membership_monotone_in_upper_bound hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end bounded_height_framework.V.graded_valuation_witt_vectors
