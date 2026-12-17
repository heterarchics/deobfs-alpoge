module
public import Proofs.teichmuller_lift_construction
public import Proofs.witt_vector_degree_scaling

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.graded_valuation_witt_vectors

variable {G : ℕ → ℕ}

private theorem grow_bound_upper (hG : good_function_structure_probabilistic_independence_bounds G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from grow_bound_upper hG (by nlinarith)) hij b

theorem main_result_lift_preserves_decomposition : iterate_growth_lower_bounds := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_stalk_bound, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have d_le_iterate_bound : D' ≤ G^[2] (g + n) :=
    h_stalk_bound.trans (hL.1.1 (grow_bound_upper hL.1 (by nlinarith)))
  refine ⟨D', d_le_iterate_bound.trans ((iterate_monotone_teichmuller_lift_construction_3 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, elim_result, he₀⟩ := elim s n (a * k) hn
  have h_iterated_bound : e₀ ≤ G^[2] (g + n + k + a) :=
    elim_result.trans (hL.1.1 (grow_bound_upper hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := grow_bound_upper hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (grow_bound_upper hL.1 (by nlinarith)))
    have d_le_iterate_bound_3 : D' ≤ G^[2] (g + n + k + a) := d_le_iterate_bound.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact grow_bound_upper hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ prod_monic hk => ?_⟩
  · exact (max_le (h_iterated_bound.trans (iterate_monotone_teichmuller_lift_construction_3 hL.1 (by norm_num) _)) hsum).trans
      ((iterate_monotone_teichmuller_lift_construction_3 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, total_coeff_degree, scaled_eval_bound, comap_eq_p⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Q₀ ^ a) (pow_ne_zero a prod_monic) (power_preserves_membership_graded_valuation_witt_vectors hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, total_coeff_degree.trans (le_max_left _ _), scaled_eval_bound, fun i =>
    ⟨membership_monotone_in_upper_bound (comap_eq_p i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (power_preserves_membership_graded_valuation_witt_vectors hR₀ a) (eval_poly_pow_linear 𝓜 κ hF a) (J i) (comap_eq_p i).1
  exact ⟨R', membership_monotone_in_upper_bound hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
