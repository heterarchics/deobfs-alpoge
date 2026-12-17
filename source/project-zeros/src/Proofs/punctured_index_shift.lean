module
public import Proofs.frequency_window_major_arc

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {m : ℕ}

def punctured_index_type (m s : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // (α.2 : ℕ) ≠ s ∧ (α.2 : ℕ) ≠ s + 1}

def punctured_index_equiv (m s : ℕ) (hs : s < m) (Λ : Type) [DecidableEq Λ] : root_continuity_and_factorization Λ (punctured_index_type m s Λ) (Λ × Fin (m + 1)) where
  toFun := fun x => match x with
    | Sum.inl (ℓ, i) => (ℓ, if i = 0 then ⟨s + 1, by omega⟩ else ⟨s, by omega⟩)
    | Sum.inr a => a.1
  invFun := fun α =>
    if h1 : (α.2 : ℕ) = s + 1 then Sum.inl (α.1, 0)
    else if h0 : (α.2 : ℕ) = s then Sum.inl (α.1, 1) else Sum.inr ⟨α, h0, h1⟩
  left_inv := by
    intro x
    rcases x with ⟨ℓ, i⟩ | ⟨α, h0, h1⟩
    · fin_cases i <;> simp
    · simp [h0, h1]
  right_inv := by
    intro α
    obtain ⟨ℓ, i⟩ := α
    by_cases h1 : (i : ℕ) = s + 1
    · simp only [h1, dite_true]
      simp [Fin.ext_iff, h1]
    · by_cases h0 : (i : ℕ) = s
      · simp [h1, h0, Fin.ext_iff]
      · simp [h1, h0]

def shift_exponents_at_s (e : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  Function.update (Function.update e (s + 1) (e (s + 1) + 1)) s (e s - 1)

theorem equiv_up_lo_maps (s : ℕ) (hs : s < m) (ℓ : Λ) :
    (punctured_index_equiv m s hs Λ).up ℓ = (ℓ, ⟨s + 1, by omega⟩) ∧ (punctured_index_equiv m s hs Λ).lo ℓ = (ℓ, ⟨s, by omega⟩) := by
  constructor
  · first
      | rfl
      | simp [root_continuity_and_factorization.up, punctured_index_equiv]
  · first
      | rfl
      | simp [root_continuity_and_factorization.lo, punctured_index_equiv]

theorem equiv_preserves_weighted_structure (s : ℕ) (hs : s < m) {e : ℕ → ℕ} (he : 1 ≤ e s) :
    (punctured_index_equiv m s hs Λ).parameter_constraints_modular_lift_approximations 2 (power_of_two_from_index m e) ∧
      (punctured_index_equiv m s hs Λ).rescale_modulus 2 (power_of_two_from_index m e) = power_of_two_from_index m (shift_exponents_at_s e s) := by
  obtain ⟨k, hk⟩ : ∃ k, e s = k + 1 := ⟨e s - 1, by omega⟩
  refine ⟨⟨by norm_num, fun π => ?_⟩, ?_⟩
  · rw [(equiv_up_lo_maps (Λ := Λ) s hs π).2]
    show 2 ∣ 2 ^ e s
    rw [hk, pow_succ]
    exact dvd_mul_left 2 _
  · funext α
    obtain ⟨ℓ, i⟩ := α
    have hsymm : (punctured_index_equiv m s hs Λ).symm (ℓ, i) =
        if h1 : (i : ℕ) = s + 1 then Sum.inl (ℓ, 0)
        else if h0 : (i : ℕ) = s then Sum.inl (ℓ, 1) else Sum.inr ⟨(ℓ, i), h0, h1⟩ := rfl
    by_cases h1 : (i : ℕ) = s + 1
    · have kernel_nonzero_2 : s + 1 ≠ s := by omega
      simp only [root_continuity_and_factorization.rescale_modulus, hsymm, h1, dite_true, power_of_two_from_index, shift_exponents_at_s, Function.update_apply, kernel_nonzero_2,
        if_false, if_true]
      rw [pow_succ, mul_comm]
    · by_cases h0 : (i : ℕ) = s
      · simp only [root_continuity_and_factorization.rescale_modulus, hsymm, h1, h0, dite_true, dite_false, power_of_two_from_index, shift_exponents_at_s,
          Function.update_apply, if_true]
        rw [hk, pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
        simp
      · simp only [root_continuity_and_factorization.rescale_modulus, hsymm, h1, h0, dite_false, power_of_two_from_index, shift_exponents_at_s, Function.update_apply,
          if_false]

theorem equiv_function_transfer (s : ℕ) (hs : s < m) (f : Λ → ℤ → ℕ) (ℓ : Λ) (k : ℤ) :
    let g : Λ × Fin (m + 1) → ℤ → ℕ := fun α k => f α.1 k + α.2 - m
    g ((punctured_index_equiv m s hs Λ).lo ℓ) k ≤ g ((punctured_index_equiv m s hs Λ).up ℓ) k ∧
      g ((punctured_index_equiv m s hs Λ).up ℓ) k ≤ g ((punctured_index_equiv m s hs Λ).lo ℓ) k + 1 := by
  intro g
  obtain ⟨hu, hl⟩ := equiv_up_lo_maps (Λ := Λ) s hs ℓ
  simp only [g, hu, hl, Fin.val_mk]
  constructor <;> omega

end spectral_character_approximation.subexponential_matrix
