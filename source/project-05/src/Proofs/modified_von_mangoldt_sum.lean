module
public import Proofs.squarefree_sieve_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3

namespace modified_von_mangoldt

def modified_von_mangoldt_2 (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem modified_von_mangoldt_nonneg (n : ℕ) : 0 ≤ modified_von_mangoldt_2 n := by
  unfold modified_von_mangoldt_2
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem modified_von_mangoldt_summable : Summable fun n : ℕ => modified_von_mangoldt_2 n / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  convert h using 2 with n
  unfold modified_von_mangoldt_2
  congr 1
  split_ifs
  · rfl
  · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem modified_von_mangoldt_power_nonneg (x : ℝ) (n : ℕ) : 0 ≤ modified_von_mangoldt_2 n / (n : ℝ) ^ x :=
  div_nonneg (modified_von_mangoldt_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) x)

theorem weight_kernel_upper_bound (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    modified_von_mangoldt_2 n / (n : ℝ) ^ x ≤ modified_von_mangoldt_2 n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [modified_von_mangoldt_2]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (modified_von_mangoldt_nonneg n) hpos
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le h1 hx

end modified_von_mangoldt

open modified_von_mangoldt in
theorem main_theorem_19 : modified_von_mangoldt := by
  refine ⟨∑' n : ℕ, modified_von_mangoldt_2 n / (n : ℝ), fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => modified_von_mangoldt_2 n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (modified_von_mangoldt_power_nonneg x) (weight_kernel_upper_bound x hx.le) modified_von_mangoldt_summable
  exact ⟨hs, hs.tsum_le_tsum (weight_kernel_upper_bound x hx.le) modified_von_mangoldt_summable⟩

end bounded_height_framework.squarefree_value_density_3
