module

public import Proofs.box_surjectivity_constructions
public import Proofs.zmod_sieve_equidistribution
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

section Gen
variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ Θ tiling_type : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype tiling_type]

theorem le_act_map_postcompose {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0)
    (φ : Δ → Θ) : Le act ξ (perturbed_element_construction ρ φ y) δ := by
  have h1 := le_monotone_under_add_right h (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Δ))
  have hn : corner_distance_structure (add y (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Δ))) (perturbed_element_construction ρ φ y) 0 := by
    intro X _
    simp [add, perturbed_element_construction, zero_2, approximation_data_field_sieve_construction.cycle_add, midpoint_zero_left]
  simpa using le_approximate_triangle_y h1 hn

theorem le_act_bijection_transfer {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → tiling_type)
    (b : tiling_type → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (perturbed_element_construction ρ φ ξ) (perturbed_element_construction ρ ψ y) δ := by
  have h1 := le_additivity h (le_entropy_transfer (w := w) hact ρ φ ψ b hb hφ)
  have hn : corner_distance_structure (add ξ (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ))) (perturbed_element_construction ρ φ ξ) 0 := by
    intro X _
    simp [add, perturbed_element_construction, zero_2, approximation_data_field_sieve_construction.cycle_add, midpoint_zero_left]
  have hn' : corner_distance_structure (add y (perturbed_element_construction ρ ψ (zero_2 : approximation_data_field_sieve_construction w Δ))) (perturbed_element_construction ρ ψ y) 0 := by
    intro X _
    simp [add, perturbed_element_construction, zero_2, approximation_data_field_sieve_construction.cycle_add, midpoint_zero_left]
  simpa using le_approximate_triangle_y (le_approximate_triangle h1 hn) hn'

end Gen

section continuous_automorphism_extension
variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)

def box_add_at_index {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') : Box Q' := fun α =>
  match e.symm α with
  | Sum.inl (π, j) => if j = i then b α + ((c π : ℤ) : ZMod (Q' α)) else b α
  | Sum.inr _ => b α

def box_sum_mod_quotient {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  (((b (e.up π)).val % a + (d (e.up π)).val % a) / a : ℕ)

def box_diff_mod_quotient {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  ((((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ) + (((d (e.up π)).val % a : ℕ) : ℤ)) / (a : ℤ)

end continuous_automorphism_extension

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
