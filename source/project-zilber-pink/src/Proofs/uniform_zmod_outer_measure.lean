module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.uniform_zmod_outer_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem outer_measure_monotone_uniform_zmod_outer_measure {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B :=
  measureReal_mono fun ω hω => h ω hω

theorem measure_union_subadditivity (A B : saturation_set → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem outer_measure_additive_disjoint_uniform_zmod_outer_measure {A B : saturation_set → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    probability_x (fun ω => A ω ∨ B ω) = probability_x A + probability_x B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (loc_event_measurable hB)

theorem zmod_filter_card_eq_range {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_filter, ZMod.val_lt, hx]
  · intro x _ y _ h
    exact ZMod.val_injective r h
  · intro v boolean_component_weight
    simp only [Finset.mem_filter, Finset.mem_range] at boolean_component_weight
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt boolean_component_weight.1, boolean_component_weight.2], ZMod.val_cast_of_lt boolean_component_weight.1⟩

theorem uniform_zmod_outer_measure_2 {r : ℕ} [NeZero r] {X : saturation_set → ZMod r} (hX : proper_analytic_action_data X) (P : ℕ → Prop) [DecidablePred P] :
    probability_x (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [probability_of_preimage hX (fun x => P x.val), holomorphic_function.probability_x, ZMod.card]
  congr 2
  convert zmod_filter_card_eq_range (r := r) P using 2
  ext x
  simp

theorem uniform_zmod_below_threshold {r t : ℕ} [NeZero r] {X : saturation_set → ZMod r} (hX : proper_analytic_action_data X) (ht : t ≤ r) :
    probability_x (fun ω => (X ω).val < t) = t / r := by
  rw [uniform_zmod_outer_measure_2 hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem uniform_zmod_above_threshold {r t : ℕ} [NeZero r] {X : saturation_set → ZMod r} (hX : proper_analytic_action_data X) (ht : t ≤ r) :
    probability_x (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [uniform_zmod_outer_measure_2 hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem residue_class_count {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v boolean_component_weight
      simp only [Finset.mem_filter, Finset.mem_range] at boolean_component_weight
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul boolean_component_weight.1), ?_⟩
      rw [← boolean_component_weight.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem ratio_inequality_from_cross {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end additive_combinatorics_sieve.uniform_zmod_outer_measure
