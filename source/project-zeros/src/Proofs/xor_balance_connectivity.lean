module

public import Proofs.dyadic_decomposition_conjecture
import Auxiliary.character_sum_fourier

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

open cone_color_count circuit_complexity_encoding

variable {k D : ℕ}

private theorem xor_count_identity (S : bool_vec k → Prop) [DecidablePred S] {c : bool_vec k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ u) (g : bool_vec k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * molin_kernel_matrix ℝ k ξ g) := by
  obtain ⟨f, hf⟩ : ∃ f : bool_vec k → ℝ, ∀ u, f u = if S u then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key u : (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      f u + f (u + g) - 2 * (f u * f (u + g)) := by
    simp only [hf]; by_cases S u <;> by_cases S (u + g) <;> simp [*] <;> norm_num
  rw [sum_congr rfl fun u _ => key u, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    show ∑ u, f (u + g) = ∑ u, f u from Equiv.sum_comp (Equiv.addRight g) f, ← conv c g]
  simp only [hf, sum_boole]; simp only [hc]; ring

private theorem xor_count_lower_bound (g : Fin D → bool_vec k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, molin_kernel_matrix ℝ k ξ (g p) ≤ D)
    (S : bool_vec k → Prop) [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, hc0, hc⟩ := fourier_inversion fun u => if S u then (1 : ℝ) else 0
  have hs0 : c 0 * 2 ^ k = (#{u | S u} : ℝ) := by simpa using hc0
  have hP : (2 : ℝ) ^ k * ∑ ξ, c ξ ^ 2 = #{u | S u} := by
    have h := xor_count_identity S hc 0
    simp [symmetric_cone_color_count_3 _ (0 : bool_vec k), character_at_zero_cone_color_count] at h
    linarith
  have hb : 2 * ∑ p, ∑ ξ, c ξ ^ 2 * molin_kernel_matrix ℝ k ξ (g p) ≤ D * ∑ ξ, c ξ ^ 2 + D * c 0 ^ 2 := by
    rw [sum_comm, mul_sum]
    calc _ ≤ ∑ ξ, (D * c ξ ^ 2 + if ξ = 0 then D * c 0 ^ 2 else 0) := sum_le_sum fun ξ _ => ?_
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
    by_cases h : ξ = 0
    · subst h; simp [character_at_zero_cone_color_count]; nlinarith
    · have := mul_le_mul_of_nonneg_left (hg ξ h) (sq_nonneg (c ξ))
      simp only [h, if_false, add_zero, ← mul_sum]; linarith
  rw [sum_congr rfl fun p _ => xor_count_identity S hc (g p), sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  linear_combination (2 ^ k : ℝ) ^ 2 * hb + (D * 2 ^ k : ℝ) * hP +
    (D * (#{u | S u} + c 0 * 2 ^ k) : ℝ) * hs0

private theorem min_balance_inequality (g : Fin D → bool_vec k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, molin_kernel_matrix ℝ k ξ (g p) ≤ D)
    (S : bool_vec k → Prop) [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : bool_vec k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := xor_count_lower_bound g hg S
  have hN : (2 : ℝ) ^ k = #{u | S u} + #{u | ¬ S u} := by
    norm_cast; rw [card_filter_add_card_filter_not]; simp
  have hC : (#{p : bool_vec k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} : ℝ) =
      ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
    rw [← sum_boole, Fintype.sum_prod_type_right]; simp only [ite_not]
  rw [hN, add_sub_cancel_left] at h
  rw [← Nat.cast_le (α := ℝ)]; push_cast; rw [hC]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ k)
  rw [hN]
  linear_combination 2 * h + (D * #{u | S u} : ℝ) * min_le_right (#{u | S u} : ℝ) #{u | ¬ S u} +
    (D * #{u | ¬ S u} : ℝ) * min_le_left (#{u | S u} : ℝ) #{u | ¬ S u}

theorem connectivity_from_balance (hD : 0 < D) {g : Fin D → Fin k → zmod_two}
    (hg : ∀ (S : (Fin k → zmod_two) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → zmod_two) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → zmod_two) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → zmod_two) (hu : S u) :
    S v := by
  classical
  by_contra boolean_component_weight
  have h := hg S
  have h0 : #{p : (Fin k → zmod_two) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} = 0 := by simpa using hS
  rw [h0] at h
  exact (Nat.mul_pos hD (lt_min (card_pos.2 ⟨u, by simpa⟩) (card_pos.2 ⟨v, by simpa⟩))).not_ge h

theorem existence_balanced_generators (a : ℕ) :
    ∃ g : Fin (4 ^ a) → Fin (a * a) → zmod_two, Submodule.span zmod_two (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → zmod_two) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → zmod_two) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := def_dense_subspace_set a le_rfl
  have e := @min_balance_inequality _ _ g (by exact_mod_cast hg)
  refine ⟨g, Submodule.eq_top_iff'.2 fun v => ?_, e⟩
  let M := Submodule.span zmod_two (Set.range g)
  exact connectivity_from_balance (by positivity) e (· ∈ M)
    (fun u p => (M.add_mem_iff_left (Submodule.subset_span ⟨p, rfl⟩)).symm) 0 v M.zero_mem

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
