module
public import Proofs.zmod_approximation_equidistribution
public import Proofs.event_probability_bounds

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable (n k m : ℕ) (a c : ℤ)

def backward_recurrence (g : Fin (n + 1) → ZMod m) : ℕ → ZMod m
  | 0 => (c : ZMod m) * g (Fin.last n)
  | d + 1 => g ⟨n - (d + 1), by omega⟩ + (a : ZMod m) * backward_recurrence g d

def partial_unit_update (g : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if (j : ℕ) ≤ k ∨ (j : ℕ) = n then g j else backward_recurrence n m a c g (n - j)

def inverse_of_extend (e : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if h : (j : ℕ) ≤ k ∨ (j : ℕ) = n then e j else
    e j - (a : ZMod m) * (if (j : ℕ) + 1 = n then (c : ZMod m) * e (Fin.last n) else
      e ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

variable {n k m a c}

theorem backward_recurrence_unfold (g : Fin (n + 1) → ZMod m) {j : ℕ} (hj : j < n) :
    backward_recurrence n m a c g (n - j) = g ⟨j, by omega⟩ + (a : ZMod m) * backward_recurrence n m a c g (n - j - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
  rw [hd, backward_recurrence, show d + 1 - 1 = d by omega]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem backward_recurrence_additive (g h : Fin (n + 1) → ZMod m) (d : ℕ) :
    backward_recurrence n m a c (g + h) d = backward_recurrence n m a c g d + backward_recurrence n m a c h d := by
  induction d with
  | zero => simp [backward_recurrence, mul_add]
  | succ d ih => simp only [backward_recurrence, Pi.add_apply, ih]; ring

theorem backward_recurrence_zero (d : ℕ) : backward_recurrence n m a c 0 d = 0 := by
  induction d with
  | zero => simp [backward_recurrence]
  | succ d ih => simp [backward_recurrence, ih]

theorem extend_inverse_roundtrip (g : Fin (n + 1) → ZMod m) : inverse_of_extend n k m a c (partial_unit_update n k m a c g) = g := by
  funext j
  have hjl := j.isLt
  by_cases h : (j : ℕ) ≤ k ∨ (j : ℕ) = n
  · simp [inverse_of_extend, partial_unit_update, h]
  · have hjn : (j : ℕ) < n := by omega
    have hlast : partial_unit_update n k m a c g (Fin.last n) = g (Fin.last n) := by simp [partial_unit_update]
    simp only [inverse_of_extend, h, dite_false, hlast]
    simp only [partial_unit_update, h, if_false]
    rw [backward_recurrence_unfold g hjn]
    by_cases h1 : (j : ℕ) + 1 = n
    · rw [if_pos h1, show n - (j : ℕ) - 1 = 0 by omega, backward_recurrence]
      simp
    · rw [if_neg h1]
      have h2 : ¬ ((j : ℕ) + 1 ≤ k ∨ (j : ℕ) + 1 = n) := by omega
      simp only [h2, if_false, show n - ((j : ℕ) + 1) = n - (j : ℕ) - 1 by omega]
      simp

def shift_add_hom : (Fin (n + 1) → ZMod m) →+ (Fin (n + 1) → ZMod m) where
  toFun := partial_unit_update n k m a c
  map_zero' := by funext j; simp [partial_unit_update, backward_recurrence_zero]
  map_add' g h := by funext j; simp only [partial_unit_update, Pi.add_apply]; split_ifs <;> simp [backward_recurrence_additive]

theorem shift_add_hom_surjective [NeZero m] : Function.Surjective (partial_unit_update n k m a c) :=
  Finite.injective_iff_surjective.mp (Function.LeftInverse.injective (extend_inverse_roundtrip (k := k) (a := a) (c := c)))

theorem shift_preserves_property_additive_combinatorics_sieve [NeZero m] {G : product_finite_type → (Fin (n + 1) → ZMod m)} (hG : uniform_random_variable G) :
    uniform_random_variable (fun ω => partial_unit_update n k m a c (G ω)) :=
  uniform_random_variable.comp hG (surjective_add_hom_is_measurable (shift_add_hom (n := n) (k := k) (m := m) (a := a) (c := c)) shift_add_hom_surjective)

theorem recurrence_solution_formula (g : Fin (n + 1) → ZMod m) (ℓ H : ℕ → ℤ)
    (htop : g (Fin.last n) = (H n : ZMod m))
    (hg : ∀ i (hi : i < n), k < i → g ⟨i, by omega⟩ = (ℓ i : ZMod m))
    (hH : ∀ j, k < j → j < n → H j = ℓ j + a * (if j + 1 = n then c * H n else H (j + 1)))
    {j : ℕ} (hkj : k < j) (hjn : j < n) : backward_recurrence n m a c g (n - j) = (H j : ZMod m) := by
  have key : ∀ t j, j + t + 1 = n → k < j → backward_recurrence n m a c g (n - j) = (H j : ZMod m) := by
    intro t
    induction t with
    | zero =>
      intro j hj hkj
      rw [backward_recurrence_unfold g (by omega), hg j (by omega) hkj, show n - j - 1 = 0 by omega, backward_recurrence, htop,
        hH j hkj (by omega), if_pos (by omega)]
      push_cast
      ring
    | succ t ih =>
      intro j hj hkj
      rw [backward_recurrence_unfold g (by omega), hg j (by omega) hkj, show n - j - 1 = n - (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), hH j hkj (by omega), if_neg (by omega)]
      push_cast
      ring
  exact key (n - j - 1) j (by omega) hkj

theorem outer_measure_subadditivity_finite_independence_outer_measure {ι : Type} (s : Finset ι) (A : ι → product_finite_type → Prop) :
    probability_x (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, probability_x (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [modular_update_probability.prob_of_false fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine le_trans (modular_update_probability.measure_subadditivity_union (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC h => ?_)
      (add_le_add le_rfl ih)
    obtain ⟨i, hi, hA⟩ := h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hB hA
    · exact hC ⟨i, hi, hA⟩
end additive_combinatorics_sieve
