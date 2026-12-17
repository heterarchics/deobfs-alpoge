module
public import Auxiliary.boolean_branch_agreement

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure descent_data_structure_valuation_derivation_core_2 (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : descent_data_structure_valuation_derivation_core_2 W z}

def descent_data_structure_valuation_derivation_core_2.S_bound (Γ : descent_data_structure_valuation_derivation_core_2 W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def descent_data_structure_valuation_derivation_core_2.up (Γ : descent_data_structure_valuation_derivation_core_2 W z) (c : ℕ) : descent_data_structure_valuation_derivation_core_2 W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.S_bound c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma pow_two_mono_sorting_network_permutation_bounds (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma c_bound (h : c ≤ c') : Γ.S_bound c ≤ Γ.S_bound c' := Nat.mul_le_mul (pow_two_mono_sorting_network_permutation_bounds h) (by have := pow_le_pow_of_le_sorting_network_permutation_bounds (z := z) h; omega)
lemma z_pow_le_gamma_bound : z ^ c ≤ Γ.S_bound c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma S_bound_mul_le_shift (n) : n * Γ.S_bound c ≤ Γ.S_bound (n + c) := by
  unfold descent_data_structure_valuation_derivation_core_2.S_bound; rw [pow_add 2, mul_assoc]
  have := pow_le_pow_of_le_sorting_network_permutation_bounds (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma S_bound_add_le_shift {a b} (h : a ≤ Γ.S_bound c) (h' : b ≤ Γ.S_bound c') : a + b ≤ Γ.S_bound (2 + (c + c')) := by
  have := c_bound (Γ := Γ) (c.le_add_right c'); have := c_bound (Γ := Γ) (c'.le_add_left c)
  have := S_bound_mul_le_shift (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {matrix_bundle_def : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (matrix_bundle_def → O → W) → E} {channel_compatible : (matrix_bundle_def ⊕ R → O → W) → (X → Λ → W) → E}

end
end sorting_network_permutation_bounds
