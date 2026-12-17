module

public import Proofs.weighted_coloring_extension
public import Proofs.weighted_sum_divisibility
import Proofs.kernel_localization_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
set_option linter.unusedSectionVars false
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)] {m ν : ℕ}
  {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v) {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : independent_pair_structure V m, Fin ν → X s.1.2) → ℚ :=
  weighted_sum_over_extensions (Ξ := fun v => Fin ν → X v) r θ fun t => feasible_set_def Y E ν (c t)

variable (Y E θ) in
def truncated_pattern_sum (k : ℝ) : (∀ s : independent_pair_structure V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem sum_of_rationals_divisible_by_D {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp only [hn, Int.cast_sum, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

theorem truncated_pattern_sum_is_integral (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (truncated_pattern_sum Y E r θ k) := fun x => by
  rw [truncated_pattern_sum, Finset.sum_apply]
  refine (sum_of_rationals_divisible_by_D (D := 1) fun c => ?_).imp fun n hn => hn.trans (one_mul _)
  split_ifs
  · simpa [pattern] using divisibility_truncated_pattern_sum_bounds r hθ (fun t => integral_comb_divisibility (N := 1) hY (fun w => by simpa using hE w) ν (c t)) x
  · exact ⟨0, by simp⟩

theorem difference_divisible_by_N_power_e (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : independent_pair_structure V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, weighted_sum_over_extensions (Ξ := fun v => Fin ν → X v) r θ (fun _ => power_2 ν (Y + E)) x - truncated_pattern_sum Y E r θ k x = N ^ e * n := by
  rw [full_sum_decomposition, sum_decomposition_of, truncated_pattern_sum, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine sum_of_rationals_divisible_by_D fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  obtain ⟨n, hn⟩ := divisibility_truncated_pattern_sum_bounds r hθ (fun t => integral_comb_divisibility hY hE ν (c t)) x
  have hsum : ((∑ t, (ν - c t) : ℕ) : ℝ) = ν * (m + 1) ^ Fintype.card V - ∑ t, ((c t : ℕ) : ℝ) := by
    simp [Nat.cast_sub (Nat.le_of_lt_succ (c _).2), mul_comm]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show e ≤ ∑ t, (ν - c t) from Nat.cast_le (α := ℝ).1 (by linarith))
  exact ⟨N ^ d * n, by rw [hn, hd]; simp [pow_add, mul_assoc]⟩

theorem truncated_pattern_sum_absolute_bound {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (omega1_relation : 0 ≤ M) (k : ℝ)
    (x : ∀ s : independent_pair_structure V m, Fin ν → X s.1.2) : |(truncated_pattern_sum Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  have one (c) : |(pattern Y E r θ c x : ℝ)| ≤ (Fintype.card A : ℝ) ^ m ^ Fintype.card V *
      (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
    refine (triangle_inequality_truncated_pattern_sum_bounds r hθ _ x).trans ((sum_le_sum fun z _ => prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun t _ => integral_comb_bound hM ν (c t) _).trans_eq ?_)
    simp
  have count : (ν + 1 : ℝ) ≤ 2 ^ ν := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  have term (c) :
      |((if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0) x : ℝ)| ≤ |(pattern Y E r θ c x : ℝ)| := by
    split_ifs <;> simp
  rw [truncated_pattern_sum, Finset.sum_apply, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => (term c).trans (one c)).trans ?_)
  rw [← pow_mul (2 * M), mul_comm _ ν, pow_mul, mul_pow, mul_pow, nsmul_eq_mul, mul_left_comm]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  gcongr

end integers

theorem flat_val_bound_on_truncated_pattern_sum (F : Flat) (y : V → euclidean_plane) {β η : ℝ} (hη : 0 ≤ η) (hY : Y ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant Y y) ≤ β - η)
    (hE : E ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant E y) ≤ β) {k : ℝ} (h : truncated_pattern_sum Y E r θ k ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (truncated_pattern_sum Y E r θ k) fun s => weighted_sum_with_vertex y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : independent_pair_structure V m => weighted_sum_with_vertex y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ (fun c hc => ?_) h).trans_eq (by simp; rfl)
  split_ifs at hc ⊢ with hk
  · refine (flat_val_bound r θ y F hc).trans
      ((sum_le_sum fun t _ => integral_comb_height_bound F.tovaluation_class_entropy_decomposition_determinant_2 y hY hE (nonvanishing_implies_nonvanishing_G r θ hc t)).trans ?_)
    rw [sum_sub_distrib, ← sum_mul _ _ η, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (ν : ℝ)]
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    gcongr
  · exact absurd rfl hc

theorem flat_g_equals_flat {U : Type} [Fintype U] [DecidableEq U] (F : Flat) (y : U → euclidean_plane) : F.g y = Flat.eval_subst_valuation y := by
  rcases isEmpty_or_nonempty U with hU | hU
  · rw [valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => hU.elim u, zero_div, Subsingleton.elim y fun _ => 0, length_constant_map_zero]
  · exact F.f_g_eq y

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
