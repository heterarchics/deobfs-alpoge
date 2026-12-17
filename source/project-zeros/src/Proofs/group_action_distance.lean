module
public import Proofs.residue_sieve_approximation
public import Proofs.entropy_distance_bounds_3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.group_action_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem group_action_distance_bound_group_action_distance {Γ Δ Θ tiling_type Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → tiling_type) (V : Γ → Δ → Ω)
    (b : tiling_type → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (omega_singleton : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (h_tau0_nonneg : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ omega_singleton).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : product_finite_type → Γ) (X : product_finite_type → Δ) (h_mul_le_16 : uniform_random_variable fun o => (A o, X o)) :
    dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (A o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ψ (X o)))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (act (A o) (X o))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ψ (X o))) ≤
      2 * sqrt_three_tau_power_plus_tau_h τ h := by
  classical
  have term_xkzjdq : entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair A X) := h_mul_le_16
  have hL : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc fun o => (A o, X o) := h_mul_le_16.1
  have h_proper_action : entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => act (A o) (X o)) X) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.rel_update term_xkzjdq fun d => Equiv.ofBijective _ (hact d)
  have hI1 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 term_xkzjdq).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 h_proper_action).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hI1).1,
    ← (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hI2).1]
  have h_intro_11 : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have iterated_bound : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
      (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x fun o => V (A o) (X o) ≠ omega_singleton) ≤ τ := by
    have e := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.uniform_probability_expectation term_xkzjdq (fun p : Γ × Δ => V p.1 p.2 ≠ omega_singleton)
    rw [show (entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x fun o => V (A o) (X o) ≠ omega_singleton) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) h_tau0_nonneg ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have ceiling_quotient_formula := additive_combinatorics_sieve.entropy_difference_bound_additive_combinatorics_sieve hLU iterated_bound (fun _ => omega_singleton) t (fun o => ht _ _) h_tau0_nonneg hπ hh
  have degree_formula_local_embedding_approximation := additive_combinatorics_sieve.entropy_difference_bound_additive_combinatorics_sieve hLU h_intro_11 (fun _ => omega_singleton) t (fun o => ht _ _) h_tau0_nonneg hπ hh
  have m1 := entropy_decomposition_determinant.probabilistic_independence_bounds.entropy_deterministic_map (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.shifted_pair hLU iterated_bound)
    (Z' := entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (A o)) (fun o => ψ (X o)))
      (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have double_poly_map := entropy_decomposition_determinant.probabilistic_independence_bounds.entropy_deterministic_map (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.shifted_pair hLU h_intro_11)
    (Z' := entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (A o)) (fun o => ψ (X o)))
      (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ h := Real.sqrt_nonneg _
  have e1 : √(entropy_decomposition_determinant.probabilistic_independence_bounds.H (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair
        (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (A o)) (fun o => ψ (X o)))
        (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      entropy_decomposition_determinant.probabilistic_independence_bounds.H (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      sqrt_three_tau_power_plus_tau_h τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq transition_matrix_existence)
  have e2 : √(entropy_decomposition_determinant.probabilistic_independence_bounds.H (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair
        (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (A o)) (fun o => ψ (X o)))
        (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      entropy_decomposition_determinant.probabilistic_independence_bounds.H (entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_pair (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      sqrt_three_tau_power_plus_tau_h τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq transition_matrix_existence)
  have hd := entropy_decomposition_determinant.probabilistic_independence_bounds.dist_W_triangle_bound (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_intro_11 iterated_bound
  linarith

end spectral_character_approximation.pairing_pattern_structure.group_action_distance
