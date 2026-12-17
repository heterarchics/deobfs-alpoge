module

public import Proofs.coefficient_condition_sieve
public import Proofs.weight_perturbation_sieve
public import Proofs.approximation_bound_monotonicity
public import Proofs.uniform_random_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.independence_preservation_under_embedding

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ₀ σ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ] [DecidableEq σ]

theorem independence_preserved_under_injection (q : σ → ℕ) [∀ β, NeZero (q β)] (pos : σ₀ → σ) (hpos : Function.Injective pos)
    (X : (β : σ) → product_finite_type → ZMod (q β)) (h : uniform_random_variable (fun o β => X β o)) : uniform_random_variable (fun o α => X (pos α) o) := by
  let f : ((β : σ) → ZMod (q β)) →+ ((α : σ₀) → ZMod (q (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun β => if hβ : ∃ a, pos a = β then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : σ₀) (e : pos a = pos α),
        cast (congrArg (fun β => ZMod (q β)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hβ : ∃ a, pos a = pos α then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact uniform_random_variable.comp h (surjective_add_hom_is_measurable f hf)

theorem extend_preserves_bounded_coefficient_condition {ω : prime_weight_structure} {S : ℝ} {n : ℕ} (hS : 0 ≤ S) (emb : σ₀ ↪ σ)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    additive_combinatorics_sieve.bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Function.extend emb (a P) 0 := by
  refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, ha.2.2⟩ <;> beta_reduce
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).1 α
    · rw [Function.extend_apply' _ _ _ hβ]
      exact additive_combinatorics_sieve.base_case_base_case_and_polynomial_bound n
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).2 α m μ
    · rw [Function.extend_apply' _ _ _ hβ]
      simpa using hS

theorem extend_preserves_weighted_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} (emb : σ₀ ↪ σ) {q₀ : σ₀ → ℕ} {q : σ → ℕ}
    [∀ α, NeZero (q₀ α)] [∀ β, NeZero (q β)] (h_approx_3 : ∀ α, q (emb α) = q₀ α)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) {B e : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a q₀ B e) : w.compatibility_condition_extension_data_boundedness ω S n (fun P => Function.extend emb (a P) 0) q B e := by
  classical
  obtain rfl : q₀ = fun α => q (emb α) := funext fun α => (h_approx_3 α).symm
  intro X hX
  have hX' : uniform_random_variable (fun o α => X (emb α) o) := independence_preserved_under_injection q emb emb.injective X hX
  have h1 := h (fun α => X (emb α)) hX'
  let τ := {b : σ // b ∈ (Set.range emb)ᶜ}
  have h2 := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.approx_sum_elim ha h1 (fun x : τ => lift_vec_to_O (X x.1))
  let eq : σ₀ ⊕ τ ≃ σ :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl τ)).trans (Equiv.Set.sumCompl _)
  have h_emb_eq : ∀ α, eq (Sum.inl α) = emb α := fun α => rfl
  have eq_inr_apply : ∀ x : τ, eq (Sum.inr x) = x.1 := fun x => rfl
  have hcard : (Fintype.card (σ₀ ⊕ τ) : ℝ) ≤ S := by rw [Fintype.card_congr eq]; exact hσ
  have hst : additive_combinatorics_sieve.bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0)) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, hcard, ha.2.2⟩
    · rintro (α | x)
      · exact (ha.1 P hP).1 α
      · exact additive_combinatorics_sieve.base_case_base_case_and_polynomial_bound n
    · rintro (α | x) m μ
      · exact (ha.1 P hP).2 α m μ
      · have : (0 : ℝ) ≤ S := le_trans (Nat.cast_nonneg _) hcard
        simpa using this
  have h3 := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.equiv_reindex hst h2 eq
  have e1 : (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0) ∘ eq.symm) =
      fun P => Function.extend emb (a P) 0 := by
    funext P β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [h_emb_eq, emb.injective.extend_apply]; rfl
    · rw [eq_inr_apply, Function.extend_apply']
      · rfl
      · rintro ⟨α, hα⟩
        exact x.2 ⟨α, hα⟩
  have e2 : (Sum.elim (fun α => lift_vec_to_O (X (emb α))) (fun x : τ => lift_vec_to_O (X x.1))) ∘ eq.symm = fun β => lift_vec_to_O (X β) := by
    funext β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [h_emb_eq]; rfl
    · rw [eq_inr_apply]; rfl
  rw [e1, e2] at h3
  exact h3

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.independence_preservation_under_embedding
