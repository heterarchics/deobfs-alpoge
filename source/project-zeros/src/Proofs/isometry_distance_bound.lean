module

public import Proofs.weighted_smul_module

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.sieve_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem group_action_commutes_with_construction (g : equiv_relabeling_as_monodromy_matrix) (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : product_finite_type → ∀ α, ZMod (Q α)) (hA : Loc A) :
    g • weighted_sum_module_element (w := w) P ρ₀ A = weighted_sum_module_element (w := w) P ρ₀ (loc_action g A) := by
  unfold weighted_sum_module_element
  rw [smul_add_distributive, smul_finite_sum, smul_comm, W_equivariance g hA]
  congr 2
  funext i
  rw [W_equivariance g (Z := fun o => restrict_zmod_family i (A o)) (hA.comp (restrict_zmod_family i))]
  rfl

theorem isometry_preserves_norm_under_smul {X : Type} [MetricSpace X] [normed_smul_metric_space X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] (g : equiv_relabeling_as_monodromy_matrix)
    (x : X) (h0 : g • (0 : X) = 0) : norm_from_origin (g • x) = norm_from_origin x := by
  have h := dist_smul g x 0
  rw [h0] at h
  simpa [norm_from_origin] using h

theorem distance_bound_via_dependent_sets (P : Nat.Primes) (ρ₀ : ℝ≥0) (X : product_finite_type → ∀ α, ZMod (Q' α)) (A₁ A₂ : product_finite_type → ∀ α, ZMod (Q α))
    (h₁ : uniform_random_variable (shifted_pair X A₁)) (h₂ : uniform_random_variable (shifted_pair X A₂)) {I I₁ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₁)
    (hI : DependsOn (shifted_pair X A₁) (I : Set pair_index_type_entropy_decomposition_determinant)) (hI₁ : DependsOn A₂ (I₁ : Set pair_index_type_entropy_decomposition_determinant)) :
    dist (weighted_sum_module_element (w := w) P ρ₀ A₁) (weighted_sum_module_element (w := w) P ρ₀ A₂) ≤
      Real.sqrt 2 * norm_from_origin (weighted_sum_module_element (w := w) P ρ₀ A₁) := by
  have hA₁ : uniform_random_variable A₁ := uniform_random_variable.snd h₁
  have hA₂ : uniform_random_variable A₂ := uniform_random_variable.snd h₂
  have hL₁ : Loc A₁ := hA₁.1
  obtain ⟨g, hg⟩ := uniform_random_variable.conj hA₁ hA₂
  set y₁ := weighted_sum_module_element (w := w) P ρ₀ A₁ with hy₁
  set y₂ := weighted_sum_module_element (w := w) P ρ₀ A₂ with hy₂
  have hgy : g • y₁ = y₂ := by rw [hy₁, group_action_commutes_with_construction g P ρ₀ A₁ hL₁, hg]
  have hn : norm_from_origin y₂ = norm_from_origin y₁ := by rw [← hgy]; exact isometry_preserves_norm_under_smul g y₁ (smul_zero_eq_zero_indexed_family_kernel_3 g)
  have hfix : stabilizer_of_coloring A₁ y₁ := fun g' hg' => by rw [hy₁, group_action_commutes_with_construction g' P ρ₀ A₁ hL₁, hg']
  have hind : Indep (shifted_pair X A₁) A₂ := indep_of_disjoint_index_sets hI hI₁ hd
  have hsnd : measurable_wrt A₁ (shifted_pair X A₁) := fun _ _ h => congrArg Prod.snd h
  have height_bound_bilinear : ∀ i, inner_product_form y₁ (kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A₂ o)) = 0 := fun i =>
    (indep_conditional_expectation_orthogonality (hind.mono hsnd (fun _ _ h => congrArg (restrict_zmod_family i) h)) hfix).2
  have hlast : inner_product_form y₁ (kernel_quotient_path_construction (w.core P).W' A₂) = 0 := (indep_conditional_expectation_orthogonality (hind.mono hsnd (fun _ _ h => h)) hfix).2
  have hip : 0 ≤ inner_product_form y₁ y₂ := by
    have e1 := additive_pairing y₁ (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A₂ o))
      (ρ₀ • kernel_quotient_path_construction (w.core P).W' A₂)
    have e2 := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum y₁ (Finset.range r) fun i => kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A₂ o)
    have eval_rename_sum_inr_eq_aeval_map : inner_product_form y₁ (ρ₀ • kernel_quotient_path_construction (w.core P).W' A₂) = 0 := by
      have := smul_invariant_dist 1 ρ₀ y₁ (kernel_quotient_path_construction (w.core P).W' A₂)
      rw [one_smul, hlast] at this
      simpa using this
    have bounded_rational_projection_from_linear_map : ∑ i ∈ Finset.range r, inner_product_form y₁ (kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A₂ o)) = 0 :=
      Finset.sum_eq_zero fun i _ => height_bound_bilinear i
    have bounded_height_and_index_main_implication : y₂ = (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A₂ o)) ⊞₂
      ρ₀ • kernel_quotient_path_construction (w.core P).W' A₂ := rfl
    rw [bounded_height_and_index_main_implication]
    linarith
  have modular_difference_expression_derivative := dist_sq_expansion_normed_cone_structure y₁ y₂
  have hsq : dist y₁ y₂ ^ 2 ≤ (Real.sqrt 2 * norm_from_origin y₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), modular_difference_expression_derivative, hn]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg_normed_cone_structure_3 _))).2

end spectral_character_approximation.sieve_equidistribution.sieve_distance_bounds
