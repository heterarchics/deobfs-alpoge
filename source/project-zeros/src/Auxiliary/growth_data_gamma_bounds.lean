module
public import Auxiliary.boolean_branch_agreement

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure growth_data_sorting_network_permutation_bounds (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : growth_data_sorting_network_permutation_bounds W z}

def growth_data_sorting_network_permutation_bounds.S_bound (Γ : growth_data_sorting_network_permutation_bounds W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def growth_data_sorting_network_permutation_bounds.up (Γ : growth_data_sorting_network_permutation_bounds W z) (c : ℕ) : growth_data_sorting_network_permutation_bounds W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.S_bound c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma pow_two_monotone_sorting_network_permutation_bounds (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  exact Nat.pow_le_pow_right (by norm_num) h
lemma c_le_C_S_plus_z_pow_C (h : c ≤ c') : Γ.S_bound c ≤ Γ.S_bound c' := by
  have := hz.out
  unfold growth_data_sorting_network_permutation_bounds.S_bound
  gcongr <;> omega
lemma z_le_gamma : z ^ c ≤ Γ.S_bound c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma n_mul_gamma_le_gamma_shifted (n) : n * Γ.S_bound c ≤ Γ.S_bound (n + c) := by
  have := hz.out
  unfold growth_data_sorting_network_permutation_bounds.S_bound
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  · omega
lemma sum_gamma_bound {a b} (h : a ≤ Γ.S_bound c) (h' : b ≤ Γ.S_bound c') : a + b ≤ Γ.S_bound (2 + (c + c')) := by
  have h1 := c_le_C_S_plus_z_pow_C (Γ := Γ) (Nat.le_add_right c c')
  have h2 := c_le_C_S_plus_z_pow_C (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := n_mul_gamma_le_gamma_shifted (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {matrix_bundle_def : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (matrix_bundle_def → O → W) → E} {channel_compatible : (matrix_bundle_def ⊕ R → O → W) → (X → Λ → W) → E}

end
end sorting_network_permutation_bounds
