module

public import Proofs.sieve_predicate_ops
public import Proofs.shear_matrix_equidistribution
public import Proofs.action_distance_zmod_shift
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem box_le_action {Γ₁ Γ₂ Θ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Θ] {act : Γ₂ → Θ → Γ₂}
    (L : approximation_data_field_sieve_construction w Γ₁) {R : approximation_data_field_sieve_construction w Γ₂} {y : approximation_data_field_sieve_construction w Θ} {β : ℝ} (h : Le act R y β) :
    Le (fun p c => (p.1, act p.2 c)) (approximation_data_field_sieve_construction.box L R) y β := by
  have hb : ∀ c, Function.Bijective fun p : Γ₁ × Γ₂ => (p.1, act p.2 c) := fun c =>
    Function.Bijective.prodMap Function.bijective_id (h.1 c)
  have h0 : Le (fun p c => (p.1, act p.2 c)) (preimage_2 Prod.fst (prod_fst_is_valid (Φ := Γ₂)) L) (zero_2 : approximation_data_field_sieve_construction w Θ) 0 := by
    refine ⟨hb, fun A X _ => ?_⟩
    simp [preimage_2, approximation_data_field_sieve_construction.preimage_2, zero_2]
  have h1 : Le (fun p c => (p.1, act p.2 c)) (preimage_2 Prod.snd (prod_snd_is_valid (Φ := Γ₁)) R) y β := by
    refine ⟨hb, fun A X h_mul_le_16 => ?_⟩
    have hu : uniform_random_variable fun o => ((A o).2, X o) :=
      composition_preserves_property_predicate_height_bounds (prod_snd_is_valid (Φ := Γ₁)) _
        (composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.prodAssoc Γ₁ Γ₂ Θ)) _ h_mul_le_16)
    exact h.2 (fun o => (A o).2) X hu
  have h2 := le_approximate_triangle_y (le_additivity h0 h1) (y' := y) (e := 0) (fun X _ => by simp [add, approximation_data_field_sieve_construction.cycle_add, zero_2])
  exact le_monotone_in_delta h2 (by simp)

end spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities
