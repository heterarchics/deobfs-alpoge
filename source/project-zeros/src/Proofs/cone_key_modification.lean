module

public import Proofs.cone_decomposition_validity
public import Proofs.modular_decomposition_lemmas

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.key_modification_cone_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space additive_combinatorics_sieve

def param_matrix {κ T : Type} [DecidableEq κ] {m : ℕ} (k : κ) (X : product_finite_type → κ × T → ZMod m) : product_finite_type → κ × T → ZMod m :=
  fun ω α => if α.1 = k then X ω α else X ω α - X ω (k, α.2)

def finset_key_modification {κ T : Type} [DecidableEq κ] [DecidableEq T] {m : ℕ} (k : κ) (s : Finset (κ × T))
    (X : product_finite_type → κ × T → ZMod m) : product_finite_type → κ × T → ZMod m :=
  fun ω α => if α ∈ s then X ω α - X ω (k, α.2) else X ω α

theorem bijective_update_subtract {σ : Type} [DecidableEq σ] {m : ℕ} {α γ : σ} (h : γ ≠ α) :
    Function.Bijective fun v : σ → ZMod m => Function.update v α (v α - v γ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun v => Function.update v α (v α + v γ), fun v => ?_, fun v => ?_⟩
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]
  · funext β
    by_cases hβ : β = α
    · subst hβ
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne hβ]

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem cone_invariant_under_restriction [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : product_finite_type → κ × T → ZMod (p ^ n)} (hX : uniform_random_variable X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hle : ∀ i τ m, ∀ μ ∈ open_interval_one_to_p p, A (i, τ) m μ ≤ A (k, τ) m μ)
    (s : Finset (κ × T)) (hs : ∀ α ∈ s, α.1 ≠ k) :
    uniform_random_variable (finset_key_modification k s X) ∧ additive_combinatorics_sieve.Cone.cone_module_from_family S n A (finset_key_modification k s X) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A X := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : finset_key_modification k (∅ : Finset (κ × T)) X = X := by
      funext ω α
      simp [finset_key_modification]
    rw [h0]
    exact ⟨hX, rfl⟩
  | insert α s alpha_shift_formula ih =>
    have h_scaled_lifting_map : α.1 ≠ k := hs α (Finset.mem_insert_self α s)
    obtain ⟨hU, hM⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    have h_intro_40 : ((k, α.2) : κ × T) ≠ α := fun h => h_scaled_lifting_map (by rw [← h])
    have hγs : ((k, α.2) : κ × T) ∉ s := fun h => hs _ (Finset.mem_insert_of_mem h) rfl
    have h_update_col : finset_key_modification k (insert α s) X = fun ω => Function.update (finset_key_modification k s X ω) α
        ((((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * finset_key_modification k s X ω α +
          (p : ZMod (p ^ n)) ^ (((0 : Fin 2) : ℕ)) * (-1) * finset_key_modification k s X ω (k, α.2)) := by
      funext ω β
      by_cases hβ : β = α
      · subst hβ
        simp [finset_key_modification, alpha_shift_formula, hγs, sub_eq_add_neg]
      · rw [Function.update_of_ne hβ]
        simp [finset_key_modification, Finset.mem_insert, hβ]
    have hcomp : finset_key_modification k (insert α s) X =
        (fun v : κ × T → ZMod (p ^ n) => Function.update v α (v α - v (k, α.2))) ∘ finset_key_modification k s X := by
      rw [h_update_col]
      funext ω β
      simp [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact additive_combinatorics_sieve.Field.modular_arithmetic_decomposition.bijection_preserves_independence hU (bijective_update_subtract h_intro_40)
    · rw [h_update_col, additive_combinatorics_sieve.Cone.invariant_under_update S hA h_intro_40.symm 0 (fun m μ hμ => by simpa using hle α.1 α.2 m μ hμ) 1 (-1) hU]
      exact hM

theorem cone_invariant_under_projection [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (k : κ) {X : product_finite_type → κ × T → ZMod (p ^ n)} (hX : uniform_random_variable X) {A : κ × T → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hle : ∀ i τ m, ∀ μ ∈ open_interval_one_to_p p, A (i, τ) m μ ≤ A (k, τ) m μ) :
    uniform_random_variable (param_matrix k X) ∧ additive_combinatorics_sieve.Cone.cone_module_from_family S n A (param_matrix k X) = additive_combinatorics_sieve.Cone.cone_module_from_family S n A X := by
  have h : param_matrix k X = finset_key_modification k (Finset.univ.filter fun α : κ × T => α.1 ≠ k) X := by
    funext ω α
    by_cases hα : α.1 = k <;> simp [param_matrix, finset_key_modification, hα]
  rw [h]
  exact cone_invariant_under_restriction S k hX hA hle _ fun α hα => (Finset.mem_filter.1 hα).2

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.key_modification_cone_invariance
