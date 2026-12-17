module

public import Proofs.spectral_frame_parameters
public import Proofs.cell_distance_bound
public import Proofs.scalar_mul_sum_product
public import Proofs.transform_property_preservation
public import Proofs.shear_matrix_equidistribution
import Proofs.group_action_independence
import Proofs.equidistribution_convolution
import Proofs.uniform_independence_norm
import Proofs.product_metric_decomp
import Proofs.fiber_cardinality_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_transform_stability

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' ceiling_of_N : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

theorem multi_coordinate_distance_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α))
    (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
    (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)) (hU : uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (ρ : ℝ≥0) {δ : ℝ} (h_delta_nonneg_3 : 0 ≤ δ)
    (hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (combine_zmod_values ch X₁ E X' k) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k))) ^ 2 ≤ δ) :
    dist (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E)
        ((span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E) ^ 2 ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
  obtain ⟨deriv_u_eq_one, h_field_cond_2⟩ := indep_pi_iff.mp hU
  have proper_analytic_data_14 : ∀ k, uniform_random_variable (X₁ k) := fun k => (modular_pair_constructions.pair_independence_from_joint (deriv_u_eq_one k)).1
  have h_comp_data : ∀ k, uniform_random_variable (X' k) := fun k => (modular_pair_constructions.pair_independence_from_joint (modular_pair_constructions.pair_independence_from_joint (deriv_u_eq_one k)).2.1).2.1
  have surj_witness_2 : ∀ k, uniform_random_variable (shifted_pair (X₁ k) (E k)) := fun k =>
    matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _
      (matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.prodAssoc _ _ _).symm) _ (deriv_u_eq_one k))
  have h_product_bound_3 : uniform_random_variable (fun ω k => (X₁ k ω, E k ω)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (pi_map_surjective fun _ => matrix_word_data.prod_fst_is_valid) _
      (matrix_word_data.composition_preserves_property_predicate_height_bounds (pi_map_surjective fun _ => matrix_word_data.equiv_is_valid (Equiv.prodAssoc _ _ _).symm) _ hU)
  have h_galois_scaling : ∀ k, uniform_random_variable (combine_zmod_values ch X₁ E X' k) :=
    (indep_pi_iff.mp (transformed_tuple_preserves_property (ch := ch) X₁ E X' hU)).1
  have hA : ∀ k, stabilizer_of_coloring (fun ω => (X₁ k ω, E k ω, X' k ω)) ((J k.1).Y (combine_zmod_values ch X₁ E X' k)) ∧
      ((J k.1).Y (combine_zmod_values ch X₁ E X' k)).step_mean = 0 := fun k =>
    ⟨stabilizer_of_coloring.mono ((J k.1).fix _ (h_galois_scaling k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [combine_zmod_values, h.1, h.2.1, h.2.2],
      (J k.1).mean _ (h_galois_scaling k)⟩
  have hB : ∀ k, stabilizer_of_coloring (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ∧
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)).step_mean = 0 := by
    intro k
    split_ifs with h
    · exact ⟨stabilizer_of_coloring.mono ((ζ' k.1 h).fix _ (h_comp_data k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.2.2,
        (ζ' k.1 h).mean _ (h_comp_data k)⟩
    · exact ⟨stabilizer_of_coloring.mono ((J k.1).fix _ (proper_analytic_data_14 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.1,
        (J k.1).mean _ (proper_analytic_data_14 k)⟩
  have hC : ∀ k, stabilizer_of_coloring (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F)) ∧
      (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F)).step_mean = 0 := by
    intro k
    split_ifs with h
    · exact ⟨stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.scaled_cycle (w := w) ρ).fix _ (surj_witness_2 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          simp only [shifted_pair, e.1, e.2.1],
        (approximation_data_field_sieve_construction.scaled_cycle (w := w) ρ).mean _ (surj_witness_2 k)⟩
    · exact ⟨matrix_word_data.zero_fixes_every_X _, matrix_word_data.zero_mean_is_zero⟩
  have hAC : ∀ k, stabilizer_of_coloring (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((J k.1).Y (combine_zmod_values ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((J k.1).Y (combine_zmod_values ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F))).step_mean = 0 :=
    fun k => ⟨weighted_triple_approximation.indep_add_mem (hA k).1 (hC k).1, by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hA k).2, (hC k).2, add_zero]⟩
  have hBC : ∀ k, stabilizer_of_coloring (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F))).step_mean = 0 :=
    fun k => ⟨weighted_triple_approximation.indep_add_mem (hB k).1 (hC k).1, by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hB k).2, (hC k).2, add_zero]⟩
  have hcell := scalar_mul_product_formula (w := w) (ch := ch) X₁ E h_product_bound_3 ρ
  have h_build_mf_eq : w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') =
      span_of_finset_pairwise Finset.univ fun k : σ × Fin N => (J k.1).Y (combine_zmod_values ch X₁ E X' k) := rfl
  have valuation_module := (block_2 h_field_cond_2 (fun k => ⟨(hA k).2, (hA k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  have growth_factor_expr := (block_2 h_field_cond_2 (fun k => ⟨(hB k).2, (hB k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  rw [hcell, h_build_mf_eq, valuation_module, growth_factor_expr, product_distance_squared w.A h_field_cond_2 _ _ hAC hBC]
  calc ∑ k : σ × Fin N, dist ((J k.1).Y (combine_zmod_values ch X₁ E X' k) ⊞₂
          (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F)))
        ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
          (if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F))) ^ 2
        ≤ ∑ _k : σ × Fin N, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 ∈ ch
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact hδ k hk
          · have hr : combine_zmod_values ch X₁ E X' k = X₁ k := by
              funext ω
              simp only [combine_zmod_values, hk, ↓reduceIte]
            simp only [hk, ↓reduceIte, ↓reduceDIte, hr, dist_self]
            norm_num
            exact h_delta_nonneg_3
      _ = ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

end spectral_character_approximation.product_transform_stability
