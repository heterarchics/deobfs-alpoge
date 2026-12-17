module
public import Proofs.squarefree_gap_density_4

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

namespace pell_solution_identities

theorem pell_difference_identity {B D a c a' c' : ℤ} (h : D * c ^ 2 = B * a ^ 2 + 1)
    (h' : D * c' ^ 2 = B * a' ^ 2 + 1) :
    D * ((c * a' - c' * a) * (c * a' + c' * a)) = a' ^ 2 - a ^ 2 := by
  linear_combination a' ^ 2 * h - a ^ 2 * h'

theorem pell_solution_bound {B D a c : ℤ} (hB : 1 ≤ B) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (h : D * c ^ 2 = B * a ^ 2 + 1) : a < D * c := by
  by_contra hle
  push Not at hle
  have hsq : (D * c) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg c)]

end pell_solution_identities

open pell_solution_identities in
theorem pell_module_instance : pell_solution_identities := by
  intro a b c d a' c' ha hb hd h h' h_idempotent_4
  have hB : (1 : ℤ) ≤ (b : ℤ) ^ 3 := by exact_mod_cast Nat.one_le_pow _ _ hb
  have hD : (1 : ℤ) ≤ (d : ℤ) ^ 3 := by exact_mod_cast Nat.one_le_pow _ _ hd
  have hz : (d : ℤ) ^ 3 * (c : ℤ) ^ 2 = (b : ℤ) ^ 3 * (a : ℤ) ^ 2 + 1 := by exact_mod_cast h
  have hz' : (d : ℤ) ^ 3 * (c' : ℤ) ^ 2 = (b : ℤ) ^ 3 * (a' : ℤ) ^ 2 + 1 := by exact_mod_cast h'
  have hlt : (a : ℤ) < a' := by exact_mod_cast h_idempotent_4
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have key := pell_difference_identity hz hz'
  have hsum : (0 : ℤ) ≤ c * a' + c' * a := by positivity
  have hdiff : (1 : ℤ) ≤ c * a' - c' * a := by
    by_contra hle
    push Not at hle
    have hle' : (c : ℤ) * a' - c' * a ≤ 0 := by omega
    have : (d : ℤ) ^ 3 * ((c * a' - c' * a) * (c * a' + c' * a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hle' hsum)
    nlinarith
  have hbound : (d : ℤ) ^ 3 * (c * a' + c' * a) ≤ a' ^ 2 - a ^ 2 := by
    rw [← key]
    have : (0 : ℤ) ≤ (d : ℤ) ^ 3 * (c * a' + c' * a) := by positivity
    nlinarith
  have hc := pell_solution_bound hB hD (by positivity) hz
  have hc' := pell_solution_bound hB hD (by positivity) hz'
  have : (2 * a : ℤ) ≤ a' := by nlinarith
  exact_mod_cast this

end bounded_height_framework.squarefree_gap_density
