module
public import Proofs.box_coordinate_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
private theorem entropy_constant_function_is_zero {Γ : Type} (c₀ : Γ) : H (fun _ : product_finite_type => c₀) = 0 := by
  unfold H
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  by_cases hc : c₀ = c
  · rw [probability_of_true_event (fun _ => hc)]
    simp
  · rw [probability_of_false_event (fun _ => hc)]
    simp

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
theorem entropy_subadditivity_entropy_box_overflow_bounds {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (Λ : ι → product_finite_type → Γ) (h : ∀ i, Loc (Λ i)) :
    H (fun o i => Λ i o) ≤ ∑ i, H (Λ i) := by
  classical
  have hF : Loc (fun o i => Λ i o) := Loc.iInf_mem_x h
  let M : Finset ι → product_finite_type → ι → Option Γ := fun s o i => if i ∈ s then some (Λ i o) else none
  have hM : ∀ s, Loc (M s) := fun s =>
    Loc.comp hF (fun x i => if i ∈ s then some (x i) else none)
  have key : ∀ s : Finset ι, H (M s) ≤ ∑ i ∈ s, H (Λ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : M ∅ = fun _ => fun _ => none := by
        funext o i; simp [M]
      rw [this, entropy_constant_function_is_zero]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have h_sum_elim_eq : measurable_wrt (M (insert i s)) (shifted_pair (M s) (Λ i)) := by
        intro ω ω' algebra_map_omega_eq
        simp only [shifted_pair, Prod.mk.injEq] at algebra_map_omega_eq
        obtain ⟨h1, h2⟩ := algebra_map_omega_eq
        funext j
        by_cases hj : j = i
        · subst hj; simp [M, h2]
        · have := congrFun h1 j
          simp [M, hj] at this ⊢
          split_ifs with hjs
          · simp [hjs] at this; rw [this]
          · rfl
      calc H (M (insert i s)) ≤ H (shifted_pair (M s) (Λ i)) := entropy_deterministic_map (Loc.shifted_pair (hM s) (h i)) h_sum_elim_eq
        _ ≤ H (M s) + H (Λ i) := entropy_pair_subadditivity (hM s) (h i)
        _ ≤ H (Λ i) + ∑ x ∈ s, H (Λ x) := by linarith
  have h_sum_elim_eq : measurable_wrt (fun o i => Λ i o) (M Finset.univ) := by
    intro ω ω' algebra_map_omega_eq
    funext i
    have := congrFun algebra_map_omega_eq i
    simpa [M] using this
  calc H (fun o i => Λ i o) ≤ H (M Finset.univ) := entropy_deterministic_map (hM _) h_sum_elim_eq
    _ ≤ ∑ i, H (Λ i) := key _

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds
