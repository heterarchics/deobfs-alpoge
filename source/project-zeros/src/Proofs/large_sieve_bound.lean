module
public import Proofs.bootstrap_iteration
public import Proofs.sieve_zeta_extension
public import Proofs.zeta_function_bound
public import Proofs.product_metric_distance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

def large_sieve_prop : Prop :=
  ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : ℕ} [NeZero q]
    {D₁ R₁ o ε D R : ℝ}, approximation_data_admissible_function_sieve w sc h η P (fun _ => q) D₁ R₁ o ε → zmod_equidistribution_main.sieve_condition sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.field_sieve_data sc Q ((P α).iterative_join h η))) →
    D₁ ≤ D → R₁ ≤ R →
    ∀ (J : ∀ α, w.field_sieve_data sc q ((P α).iterative_join h η)) (X : ∀ α, product_finite_type → ZMod q), uniform_random_variable (fun ω α => X α ω) →
      w.approximation_sequence (w.multi_sieve_apply J X) R D (o + ε * Real.sqrt (Fintype.card σ) + 2 * (Fintype.card σ : ℝ) / sc.T)

theorem large_sieve_holds : large_sieve_prop := by
  intro w sc h η σ _ _ P q _ D₁ R₁ o ε D R st hT h_q_exists_3 hQ hD hR J X hX
  choose ζ hζ _ using fun α => zmod_equidistribution_main.exists_zeta_with_given_properties hT h_q_exists_3 (J α)
  have hcell : ∀ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ 2 / sc.T := by
    intro α
    obtain ⟨Q, _, h_q_plus_one_bound, card_lower_bound_5, ⟨h_decomp_12⟩⟩ := hQ α
    have hn := zmod_equidistribution_main.zeta_function_bound_zmod_equidistribution_main h_q_plus_one_bound card_lower_bound_5 h_decomp_12 (st.ζ α) (ζ α) (X α) ((indep_pi_iff.mp hX).1 α)
    have hY : (ζ α).Y (X α) = (J α).Y (X α) := congrArg (fun F : approximation_data_field_sieve_construction w (ZMod q) => F.Y (X α)) (hζ α)
    rw [← hY]
    exact hn
  have hpi : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (st.ζ α).toapproximation_data_field_sieve_construction).Y fun o α => X α o) (w.multi_sieve_apply J X) ≤
      (Fintype.card σ : ℝ) * (2 / sc.T) := by
    show dist (span_of_finset_pairwise Finset.univ fun α => (st.ζ α).Y (X α)) (span_of_finset_pairwise Finset.univ fun α => (J α).Y (X α)) ≤ _
    refine (spectral_character_approximation.product_metric_distance_bounds.product_metric_dist_bound_crt_reconstruction_and_entropy Finset.univ _ _).trans ?_
    calc ∑ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ ∑ _α : σ, 2 / sc.T :=
          Finset.sum_le_sum fun α _ => hcell α
      _ = (Fintype.card σ : ℝ) * (2 / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : dist (st.y.Y fun o α => X α o) (w.multi_sieve_apply J X) ≤
      ε * Real.sqrt (Fintype.card σ) + (Fintype.card σ : ℝ) * (2 / sc.T) :=
    (dist_triangle _ _ _).trans (add_le_add (st.Z_satisfies_relation _ hX) hpi)
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ (main_construction_data_additive_combinatorics_sieve.approximation_sequence.perturbation _ (st.rat _ hX) hd) hR hD (le_of_eq ?_)
  ring

end spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
