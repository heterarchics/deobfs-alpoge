module
public import Proofs.sl2_filtered_module
public import Proofs.submodule_invariant_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def shifted_antitone_bound (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop := ∀ j, (P j).sub_map_by_endomorphism f ≤ P (j - n)

namespace shifted_antitone_bound
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem mono (anti : Antitone P) (h : shifted_antitone_bound P m f) (hmn : m ≤ n) : shifted_antitone_bound P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one_2 : shifted_antitone_bound P 0 1 := fun j => by rw [(P j).sub_map_by_endomorphism_one, Nat.cast_zero, sub_zero]

theorem integrable_zero_2 : shifted_antitone_bound P n 0 := fun j => (P j).sub_map_by_endomorphism_zero.trans_le bot_le

theorem add (hf : shifted_antitone_bound P n f) (hg : shifted_antitone_bound P n g) : shifted_antitone_bound P n (f + g) :=
  fun j => ((P j).sub_map_by_endomorphism_add_le f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : shifted_antitone_bound P n f) : shifted_antitone_bound P n (c • f) := fun j => by
  rintro _ ⟨x, hx, rfl⟩
  exact (P (j - n)).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : shifted_antitone_bound P m f) (hg : shifted_antitone_bound P n g) : shifted_antitone_bound P (m + n) (f * g) := fun j => by
  rw [(P j).sub_map_by_endomorphism_mul, show j - ((m + n : ℕ) : ℤ) = j - n - m by push_cast; ring]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support f (hg j)).trans (hf (j - n))
end shifted_antitone_bound

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {P : ℤ → M.Sub Unit}

theorem sum_of_map {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, shifted_antitone_bound P n (G.of_Over_pair (f a))) :
    shifted_antitone_bound P n (G.of_Over_pair (∑ a ∈ s, f a)) := by
  have h0 : G.of_Over_pair 0 = 0 := by simpa using G.operator_smul_linear 0 0
  exact Finset.sum_induction f (fun g => shifted_antitone_bound P n (G.of_Over_pair g))
    (fun a b ha hb => G.operator_additive_filtration_shift_and_stabilization a b ▸ ha.add hb) (h0 ▸ shifted_antitone_bound.integrable_zero_2) h

theorem base_zero (a b : ℤ) : binomial_coefficient_seq K a b 0 = 1 :=
  funext fun i => by delta binomial_coefficient_seq; simp

theorem neg_one_recurrence (n : ℕ) : binomial_coefficient_seq K (-1) 0 (n + 1) = binomial_coefficient_seq K (-1) (-1) n + binomial_coefficient_seq K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta binomial_coefficient_seq
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

theorem convolution_identity_filtration_bounds_and_binomial_weights (n : ℕ) : binomial_coefficient_seq K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), binomial_coefficient_seq K 1 1 a * binomial_coefficient_seq K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta binomial_coefficient_seq
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_right v.symm]
  push_cast
  ring

theorem val_neg_one_zero_bound (anti : Antitone P) (h : ∀ n, shifted_antitone_bound P n (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n))) (n : ℕ) :
    shifted_antitone_bound P n (G.of_Over_pair (binomial_coefficient_seq K (-1) 0 n)) := by
  cases n with
  | zero => rw [base_zero, G.operator_preserves_one]; exact shifted_antitone_bound.one_2
  | succ n => rw [neg_one_recurrence, G.operator_additive_filtration_shift_and_stabilization]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem eval_neg_one_eq_eval_one (h : ∀ n, shifted_antitone_bound P n (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n))) (n : ℕ) :
    shifted_antitone_bound P n (G.of_Over_pair (binomial_coefficient_seq K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [base_zero, G.operator_preserves_one]; exact shifted_antitone_bound.one_2
    | succ n =>
      rw [convolution_identity_filtration_bounds_and_binomial_weights, G.operator_smul_linear]
      refine shifted_antitone_bound.smul _ (sum_of_map G _ fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have := (ih a (by omega)).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.operator_multiplicative] at this

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
