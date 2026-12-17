module
public import Proofs.finite_measure_entropy
public import Proofs.valuation_basis_partition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.epsilon_increment_inequality
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

theorem empty_target_eval_simplification (σ τ₁ τ₂ : galois_descent_data_galois_descent_heights K) (f : galois_descent_data_galois_descent_heights K → ℝ) (h₁ : τ₁.A' = σ.A') (kernel_nonzero : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast kernel_nonzero.card_pos.ne'
  simp [galois_descent_data_galois_descent_heights.step_mean, h₁, h₂, hc]

theorem epsilon_bound_on_difference (σ τ₁ τ₂ : galois_descent_data_galois_descent_heights K) (ε : ℝ) (hε : 0 ≤ ε) (hs : galois_descent_data_galois_descent_heights.matrix_reduction_relation P A C σ τ₁ τ₂)
    (hnc : ¬ galois_descent_data_galois_descent_heights.epsilon_approximation_condition P A B C σ τ₁ τ₂ ε)
    (height_bound_3 : 0 ≤ σ.ev_join_meet_defect P B C - galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ (galois_descent_data_galois_descent_heights.ev_join_meet_defect P B C)) :
    ε * (σ.energy_functional P B C - galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ (galois_descent_data_galois_descent_heights.energy_functional P B C)) ≤
      σ.ev_join_meet_defect P B C - galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ (galois_descent_data_galois_descent_heights.ev_join_meet_defect P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ (galois_descent_data_galois_descent_heights.energy_functional P B C) < σ.energy_functional P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.energy_functional P B C - galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ (galois_descent_data_galois_descent_heights.energy_functional P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith

theorem strict_inequality_after_n_increment (σ : galois_descent_data_galois_descent_heights K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.bad_partition_condition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.energy_functional P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : galois_descent_data_galois_descent_heights K).energy_functional P B C) <
      σ.ev_join_meet_defect P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : galois_descent_data_galois_descent_heights K).ev_join_meet_defect P B C := by
  set τ₁ : galois_descent_data_galois_descent_heights K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : galois_descent_data_galois_descent_heights K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have boolean_component_weight := hσ.1
  have hs : galois_descent_data_galois_descent_heights.matrix_reduction_relation P A C σ τ₁ τ₂ :=
    valuation_basis_relations.sigma_n_increment_relation P A C σ boolean_component_weight q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : galois_descent_data_galois_descent_heights K → ℝ, galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ f = f τ₁ := fun f =>
    empty_target_eval_simplification σ τ₁ τ₂ f rfl boolean_component_weight.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.epsilon_increment_inequality
