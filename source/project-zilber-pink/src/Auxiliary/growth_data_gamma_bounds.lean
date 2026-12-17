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
lemma p_ne_two_jet_integral_uniqueness (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  exact Nat.pow_le_pow_right (by norm_num) h
lemma and_le_E6 (h : c ≤ c') : Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c' := by
  have := hz.out
  unfold growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms
  gcongr <;> omega
lemma z_le_gamma : z ^ c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma weighted_coeff_mul_bound (n) : n * Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (n + c) := by
  have := hz.out
  unfold growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  · omega
lemma sum_gamma_bound {a b} (h : a ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c) (h' : b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c') : a + b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (2 + (c + c')) := by
  have h1 := and_le_E6 (Γ := Γ) (Nat.le_add_right c c')
  have h2 := and_le_E6 (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := weighted_coeff_mul_bound (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {matrix_bundle_def : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (matrix_bundle_def → O → W) → E} {germ_data_structure : (matrix_bundle_def ⊕ R → O → W) → (X → Λ → W) → E}

end
end sorting_network_permutation_bounds
