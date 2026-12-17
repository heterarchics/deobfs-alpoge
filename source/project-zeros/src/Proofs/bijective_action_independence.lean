module
public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_map_additivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.bijective_action_independence_scaling

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem bijective_action_preserves_property {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d)
    {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h : uniform_random_variable fun o => (A o, X o)) :
    uniform_random_variable fun o => (act (A o) (X o), X o) := by
  have hf : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩
  exact independent_family_measure.indep_equiv_map h (Equiv.ofBijective _ hf)

theorem le_truncation {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (scale_tower θ ξ) (scale_tower θ y) δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have term_xkzjdq := bijective_action_preserves_property h.1 h_mul_le_16
  have e1 := matrix_word_data.tower_map_additivity θ ξ y A X h_mul_le_16
  have e2 := matrix_word_data.tower_map_additivity θ ξ y (fun o => act (A o) (X o)) X term_xkzjdq
  have i_two_ge_one := (approximation_data_field_sieve_construction.fix_of_pair ξ y _ h_mul_le_16).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_mul_le_16.1
  have alpha_plus_three_le_two_pow_i_two := (approximation_data_field_sieve_construction.fix_of_pair ξ y _ term_xkzjdq).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer term_xkzjdq.1
  show dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (ξ.Y A) ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X))
      (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (ξ.Y fun o => act (A o) (X o)) ⊞₂ step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X)) ≤ δ
  rw [← e1, ← e2]
  exact (flow_is_contraction i_two_ge_one alpha_plus_three_le_two_pow_i_two θ).trans (h.2 A X h_mul_le_16)

end spectral_character_approximation.matrix_word_data.bijective_action_independence_scaling
