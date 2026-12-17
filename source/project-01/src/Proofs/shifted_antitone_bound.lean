module

public import Proofs.graded_ring_sl2_structure
public import Proofs.submodule_invariance

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def shifted_antitone_bound (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop := ∀ j, (P j).map_algEndo f ≤ P (j - n)

namespace shifted_antitone_bound
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem mono (anti : Antitone P) (h : shifted_antitone_bound P m f) (hmn : m ≤ n) : shifted_antitone_bound P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one_2 : shifted_antitone_bound P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem zero_2 : shifted_antitone_bound P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem add (hf : shifted_antitone_bound P n f) (hg : shifted_antitone_bound P n g) : shifted_antitone_bound P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : shifted_antitone_bound P n f) : shifted_antitone_bound P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : shifted_antitone_bound P m f) (hg : shifted_antitone_bound P n g) : shifted_antitone_bound P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end shifted_antitone_bound

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {P : ℤ → M.Sub Unit}

theorem val_finset_sum_filtration_bounds_and_binomial_weights {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, shifted_antitone_bound P n (G.fin_succ_is_type_fn (f a))) :
    shifted_antitone_bound P n (G.fin_succ_is_type_fn (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => shifted_antitone_bound P n (G.fin_succ_is_type_fn g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.lift_additive_filtration_shift_and_stabilization]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.lift_smul_filtration_shift_and_stabilization, zero_smul]; exact shifted_antitone_bound.zero_2

theorem binom_base_case (a b : ℤ) : binomial_coefficient_sequence K a b 0 = 1 := by
  funext i; simp [binomial_coefficient_sequence]

theorem binom_neg_one_recurrence (n : ℕ) : binomial_coefficient_sequence K (-1) 0 (n + 1) = binomial_coefficient_sequence K (-1) (-1) n + binomial_coefficient_sequence K (-1) (-1) (n + 1) := by
  funext i
  simp only [binomial_coefficient_sequence, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem binom_convolution_identity (n : ℕ) : binomial_coefficient_sequence K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), binomial_coefficient_sequence K 1 1 a * binomial_coefficient_sequence K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [binomial_coefficient_sequence, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

theorem val_neg_one_zero_bound (anti : Antitone P) (h : ∀ n, shifted_antitone_bound P n (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) (-1) n))) (n : ℕ) :
    shifted_antitone_bound P n (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) 0 n)) := by
  cases n with
  | zero => rw [binom_base_case, G.lift_one_x]; exact shifted_antitone_bound.one_2
  | succ n => rw [binom_neg_one_recurrence, G.lift_additive_filtration_shift_and_stabilization]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem val_one_one_bound (h : ∀ n, shifted_antitone_bound P n (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) (-1) n))) (n : ℕ) :
    shifted_antitone_bound P n (G.fin_succ_is_type_fn (binomial_coefficient_sequence K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [binom_base_case, G.lift_one_x]; exact shifted_antitone_bound.one_2
    | succ n =>
      rw [binom_convolution_identity, G.lift_smul_filtration_shift_and_stabilization]
      refine (val_finset_sum_filtration_bounds_and_binomial_weights G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.lift_multiplicative_filtration_shift_and_stabilization] at this

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
