module

public import Proofs.approximation_map_existence_3
public import Proofs.inner_product_quadratic_bounds
public import Proofs.cone_inner_product_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_sum_modular_identity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cone_sum_identity_modular (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, decreasing_truncated_sequence_prop n (A i)) {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    {Q : product_finite_type → Θ} (h_adjoin_le_q : uniform_random_variable (shifted_pair (fun o i => E i o) Q)) :
    inner_product_form (kernel_quotient_path_construction (w.A.res P) (shifted_pair (fun o i => E i o) Q)) (w.omega_is_good.cone_module_from_family P n A E) = ∑ i, additive_combinatorics_sieve.Cone.top_val P n (A i) := by
  classical
  have g_lt_encard : w.omega_is_good.cone_module_from_family P n A E =
      (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P hP) n A fun o α => E α o) := by
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family additive_combinatorics_sieve.Cone.cone_module_from_family
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos hP]
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.flat_rep_sum_commutes _ _ _ _).symm
  have hF : (w.omega_is_good.core P).core_morphism_map (kernel_quotient_path_construction (w.omega_is_good.core P).W' (shifted_pair (fun o i => E i o) Q)) =
      kernel_quotient_path_construction (w.A.res P) (shifted_pair (fun o i => E i o) Q) := (w.omega_is_good.core P).localized_construction h_adjoin_le_q.1
  rw [g_lt_encard, ← hF]
  refine (((w.omega_is_good.core P).embedding_preserves_gram_and_norm _ _).1).trans ?_
  have trunc_error_bound : uniform_random_variable fun o i => E i o := indep_fst h_adjoin_le_q
  have fiberwise_indep : ∀ α, uniform_random_variable fun ω => E α ω := fun α => ((indep_pi_iff (E := E)).1 trunc_error_bound).1 α
  have hypothesis_name_2 : ∀ α, measurable_wrt (fun ω => E α ω) (shifted_pair (fun o i => E i o) Q) :=
    fun α ω ω' h => congrFun (indep_left _ _ ω ω' h) α
  have top_val_eq : ∀ α, inner_product_form (kernel_quotient_path_construction (w.omega_is_good.core P).W' (shifted_pair (fun o i => E i o) Q))
      (additive_combinatorics_sieve.mollifier_function_construction (w.omega_is_good.sys P hP) n (A α) fun ω => E α ω) = additive_combinatorics_sieve.Cone.top_val P n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := additive_combinatorics_sieve.Cone.cone_independent_decomposition h_adjoin_le_q (fiberwise_indep α) (hypothesis_name_2 α)
    rw [W_eq_of_mutual_equiv h₂ h₁]
    exact additive_combinatorics_sieve.Cone.cone_inner_product_with_W_indep (w.omega_is_good.sys P hP) (hA α) (fiberwise_indep α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, stabilizer_of_coloring (shifted_pair (fun o i => E i o) Q)
      (additive_combinatorics_sieve.mollifier_function_construction (w.omega_is_good.sys P hP) n (A α) fun ω => E α ω) :=
    fun α _ => ((additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.omega_is_good.sys P hP) (hA α)).eqv.span_implies (fiberwise_indep α)).mono (hypothesis_name_2 α)
  have h := (additive_combinatorics_sieve.Cone.cone_fold_sum_decomposition h_adjoin_le_q (fun α => additive_combinatorics_sieve.mollifier_function_construction (w.omega_is_good.sys P hP) n (A α) fun ω => E α ω) _
    hfix).2
  show inner_product_form _ (span_of_finset_pairwise Finset.univ fun α => additive_combinatorics_sieve.mollifier_function_construction (w.omega_is_good.sys P hP) n (A α) fun ω => E α ω) = _
  rw [span_of_finset_pairwise, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => top_val_eq α

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_sum_modular_identity
