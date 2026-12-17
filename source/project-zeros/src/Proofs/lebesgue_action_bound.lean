module
public import Proofs.shear_matrix_equidistribution
public import Proofs.kernel_equivariance_local
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.lebesgue_bound_via_bijective_action

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem le_entropy_transfer {Θ tiling_type : Type} [Fintype Θ] [Fintype tiling_type] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → tiling_type)
    (b : tiling_type → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w Γ)) (perturbed_element_construction ρ ψ (zero_2 : approximation_data_field_sieve_construction w Δ)) 0 := by
  refine ⟨hact, fun A X h_mul_le_16 => ?_⟩
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hact d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hact d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  have term_xkzjdq : uniform_random_variable (shifted_pair (fun o => act (A o) (X o)) X) :=
    uniform_random_variable.comp h_mul_le_16 (equiv_is_valid (Equiv.ofBijective _ hg))
  have hI : Indep A X := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_mul_le_16).2.2
  have hI' : Indep (fun o => act (A o) (X o)) X := (indep_pair_iff_probabilistic_independence_bounds_3.1 term_xkzjdq).2.2
  have left_kernel_of_one_minus_eps : Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    hI.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hJ' : Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    hI'.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hC : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun o => φ (A o)) (fun o => ψ (X o))) := by
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [shifted_pair, hφ, h1, h2]
    · simp only [shifted_pair, Prod.mk.injEq, hφ] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact ⟨hb _ h1, h2⟩
  have key : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (act (A o) (X o))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ψ (X o)) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => φ (A o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => ψ (X o)) := by
    rw [← (indep_pair_map_add_and_orthogonal left_kernel_of_one_minus_eps).1, ← (indep_pair_map_add_and_orthogonal hJ').1, hC]
  simp only [perturbed_element_construction, zero_2, normed_smul_metric_space.midpoint_zero_left]
  rw [← normed_smul_metric_space.smul_dist_add, ← normed_smul_metric_space.smul_dist_add, key, dist_self]

end spectral_character_approximation.matrix_word_data.lebesgue_bound_via_bijective_action
