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

def growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms (Γ : growth_data_sorting_network_permutation_bounds W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def growth_data_sorting_network_permutation_bounds.up (Γ : growth_data_sorting_network_permutation_bounds W z) (c : ℕ) : growth_data_sorting_network_permutation_bounds W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.weight_function_sieve_bilinear_intersection_axioms c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma pow_two_mono_sorting_network_permutation_bounds (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma c_bound (h : c ≤ c') : Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c' := Nat.mul_le_mul (pow_two_mono_sorting_network_permutation_bounds h) (by have := pow_le_pow_of_le_sorting_network_permutation_bounds (z := z) h; omega)
lemma z_pow_le_gamma_bound : z ^ c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma S_bound_mul_le_shift (n) : n * Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (n + c) := by
  unfold growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms; rw [pow_add 2, mul_assoc]
  have := pow_le_pow_of_le_sorting_network_permutation_bounds (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma S_bound_add_le_shift {a b} (h : a ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c) (h' : b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c') : a + b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (2 + (c + c')) := by
  have := c_bound (Γ := Γ) (c.le_add_right c'); have := c_bound (Γ := Γ) (c'.le_add_left c)
  have := S_bound_mul_le_shift (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {matrix_bundle_def : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (matrix_bundle_def → O → W) → E} {channel_compatible : (matrix_bundle_def ⊕ R → O → W) → (X → Λ → W) → E}

end
end sorting_network_permutation_bounds
