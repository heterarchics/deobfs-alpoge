module
public import Proofs.zmod_tuple_bijections
public import Proofs.pairwise_independence_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.modular_polynomial_evaluation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun o ho => h o ho)

theorem density_subadditive_union (A B : product_finite_type → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B := by
  unfold probability_x
  rw [show {o | A o ∨ B o} = {o | A o} ∪ {o | B o} from Set.ofPred_or]
  exact measureReal_union_le _ _

theorem outer_measure_subadditivity_2 {ι : Type} [Fintype ι] (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  unfold probability_x
  rw [show {o | ∃ i, A i o} = ⋃ i, {o | A i o} by ext; simp]
  exact measureReal_iUnion_fintype_le _

theorem outer_measure_finite_set_bound {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : gl_index_type.probability_x P ≤ (s.card : ℝ) / n := by
  classical
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem zmod_tail_event_bound {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {D : ℝ} (hD : 0 ≤ D) :
    probability_x (fun o => ((X o).val : ℝ) < D ∨ (q : ℝ) - D ≤ (X o).val) ≤ 2 * (D + 1) / q := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ := ⌈D⌉₊ with hc
  have h_entropy_bound_8 : (c : ℝ) < D + 1 := Nat.ceil_lt_add_one hD
  have hdc_2 : D ≤ c := Nat.le_ceil D
  rw [independent_family_measure.probability_of_preimage hX (fun y => (y.val : ℝ) < D ∨ (q : ℝ) - D ≤ y.val)]
  refine le_trans (outer_measure_finite_set_bound (Finset.range c ∪ Finset.Ico (q - c) q) ?_) ?_
  · intro y hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by exact_mod_cast hy.trans_le hdc_2))
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩)
      have : (q : ℝ) ≤ y.val + c := by linarith
      have : q ≤ y.val + c := by exact_mod_cast this
      omega
  · have hcard : ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) ≤ 2 * c := by
      have h1 := Finset.card_union_le (Finset.range c) (Finset.Ico (q - c) q)
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : c + (q - (q - c)) ≤ 2 * c := by omega
      exact_mod_cast h1.trans h2
    calc ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) / q ≤ 2 * c / q :=
          div_le_div_of_nonneg_right hcard hq.le
      _ ≤ 2 * (D + 1) / q := by gcongr

def weighted_binomial_tail_sum {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (b : ℤ) (X : ultrametric_germ_davenport (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l), ((l : ℕ).choose i : ℤ) * b ^ ((l : ℕ) - i) *
    ((X (k, l)).val : ℤ)

theorem weighted_tail_sum_bounded {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 ≤ K)
    (hF : modulus_growth_condition_sieve_constructions K Q) {b : ℤ} (hb : |b| ≤ 2) (X : ultrametric_germ_davenport (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) :
    K * |((weighted_binomial_tail_sum b X k i : ℤ) : ℝ)| ≤ Q i := by
  have hb' : |(b : ℝ)| ≤ 3 := by
    have : ((|b| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hb
    rw [← Int.cast_abs]; linarith
  have habs : |((weighted_binomial_tail_sum b X k i : ℤ) : ℝ)| ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by
    unfold weighted_binomial_tail_sum
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have boolean_component_weight : (((X (k, l)).val : ℕ) : ℝ) ≤ Q l := by exact_mod_cast (ZMod.val_lt (X (k, l))).le
    have hp : |(b : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (abs_nonneg _) hb' _
    gcongr
  calc K * |((weighted_binomial_tail_sum b X k i : ℤ) : ℝ)|
      ≤ K * ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := mul_le_mul_of_nonneg_left habs hK
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Q i := hF i

theorem eval_mod_eq_val_plus_tail {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : ultrametric_germ_davenport (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) :
    zmod_polynomial_update b X (k, i) = ((((X (k, i)).val : ℤ) + weighted_binomial_tail_sum b X k i : ℤ) : ZMod (Q i)) := by
  simp only [zmod_polynomial_update, weighted_binomial_tail_sum]
  push_cast
  simp

theorem eval_val_eq_sum_in_range {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : ultrametric_germ_davenport (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) (h0 : 0 ≤ ((X (k, i)).val : ℤ) + weighted_binomial_tail_sum b X k i)
    (h1 : ((X (k, i)).val : ℤ) + weighted_binomial_tail_sum b X k i < Q i) :
    ((zmod_polynomial_update b X (k, i)).val : ℤ) = ((X (k, i)).val : ℤ) + weighted_binomial_tail_sum b X k i := by
  rw [eval_mod_eq_val_plus_tail, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem eval_out_of_range_prob_bound {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : modulus_growth_condition_sieve_constructions K Q) {b : ℤ} (hb : |b| ≤ 2) {B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q} (hB : uniform_random_variable B) (k : Fin κ)
    (i : Fin (m + 1)) :
    probability_x (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + weighted_binomial_tail_sum b (B o) k i ∧
      ((B o (k, i)).val : ℤ) + weighted_binomial_tail_sum b (B o) k i < Q i)) ≤ 2 / K + 2 / Q i := by
  have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hBc : uniform_random_variable fun o => B o (k, i) := (indep_pi_iff.1 hB).1 (k, i)
  have hD : 0 ≤ (Q i : ℝ) / K := div_nonneg hQ.le hK.le
  calc _ ≤ probability_x (fun o => (((B o (k, i)).val : ℕ) : ℝ) < (Q i : ℝ) / K ∨
        (Q i : ℝ) - (Q i : ℝ) / K ≤ (((B o (k, i)).val : ℕ) : ℝ)) := by
        refine filter_measure_monotone_filter_measure_lattice fun o ho => ?_
        have hs := weighted_tail_sum_bounded hK.le hF hb (B o) k i
        have hs' : |((weighted_binomial_tail_sum b (B o) k i : ℤ) : ℝ)| ≤ (Q i : ℝ) / K := by
          rw [le_div_iff₀ hK]; linarith
        have hab := abs_le.mp hs'
        by_contra hc
        push Not at hc
        apply ho
        constructor
        · have : (0 : ℝ) ≤ (((B o (k, i)).val : ℕ) : ℝ) + ((weighted_binomial_tail_sum b (B o) k i : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (((B o (k, i)).val : ℕ) : ℝ) + ((weighted_binomial_tail_sum b (B o) k i : ℤ) : ℝ) < Q i := by linarith
          exact_mod_cast this
    _ ≤ 2 * ((Q i : ℝ) / K + 1) / Q i := zmod_tail_event_bound hBc hD
    _ = 2 / K + 2 / Q i := by field_simp

theorem eval_disagreement_prob_bound {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : modulus_growth_condition_sieve_constructions K Q) {b : ℤ} (hb : |b| ≤ 2) {B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q} (hB : uniform_random_variable B) {M : ℕ} [NeZero M]
    {τ : ℝ} {E : is_norm_on_R2 κ m → product_finite_type → ZMod M} (hE : valid_modular_assignment τ E (fun α o => ((B o α).val : ℤ))) (k : Fin κ)
    (i : Fin (m + 1)) :
    probability_x (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) (k, i) ≠
                   slice_by_fixed_q M (lift_vec_to_O fun o => zmod_polynomial_update b (B o) (k, i)) o) ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
  classical
  calc _ ≤ probability_x (fun o => (∃ l : Fin (m + 1), E (k, l) o ≠ slice_by_fixed_q M (fun o => ((B o (k, l)).val : ℤ)) o) ∨
        ¬ (0 ≤ ((B o (k, i)).val : ℤ) + weighted_binomial_tail_sum b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + weighted_binomial_tail_sum b (B o) k i < Q i)) := by
        refine filter_measure_monotone_filter_measure_lattice fun o ho => ?_
        by_contra hc
        push Not at hc
        obtain ⟨hl, h0, h1⟩ := hc
        apply ho
        simp only [slice_by_fixed_q] at hl
        simp only [slice_by_fixed_q, lift_vec_to_O]
        rw [eval_val_eq_sum_in_range b (B o) k i h0 h1, eval_mod_eq_val_plus_tail (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) k i]
        simp only [weighted_binomial_tail_sum]
        push_cast
        simp [hl]
    _ ≤ probability_x (fun o => ∃ l : Fin (m + 1), E (k, l) o ≠ slice_by_fixed_q M (fun o => ((B o (k, l)).val : ℤ)) o) +
        probability_x (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + weighted_binomial_tail_sum b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + weighted_binomial_tail_sum b (B o) k i < Q i)) := density_subadditive_union _ _
    _ ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
        gcongr
        · refine (outer_measure_subadditivity_2 _).trans ?_
          calc ∑ l : Fin (m + 1), probability_x (fun o => E (k, l) o ≠ slice_by_fixed_q M (fun o => ((B o (k, l)).val : ℤ)) o)
              ≤ ∑ _l : Fin (m + 1), τ := Finset.sum_le_sum fun l _ => hE.2 (k, l)
            _ = (m + 1) * τ := by simp
        · exact eval_out_of_range_prob_bound hK hF hb hB k i

end spectral_character_approximation.modular_polynomial_evaluation_bounds
