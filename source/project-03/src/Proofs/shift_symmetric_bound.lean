module

public import Proofs.dyadic_decomposition_conjecture
import Auxiliary.molin_pigeonhole_decomposition

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

open cone_color_count decomposition_data_ball_containment_transcendence

variable {k D : ℕ}

private theorem shift_symmetric_diff_formula (S : bool_vec k → Prop) [DecidablePred S] {c : bool_vec k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ u) (g : bool_vec k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * molin_kernel_matrix ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem shifted_set_boundary_bound_sign_decomposition_obstruction (g : Fin D → bool_vec k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, molin_kernel_matrix ℝ k ξ (g p) ≤ D) (S : bool_vec k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := step_5a17_reduction fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have fourier_energy : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := shift_symmetric_diff_formula S hc 0
    simp only [add_zero, ite_true, sum_const_zero, symmetric_cone_color_count_2 _ (0 : bool_vec k), character_at_zero_eq_one, mul_one] at this
    linarith
  have sieve_nonzero_cond : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, molin_kernel_matrix ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, character_at_zero_eq_one]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at sieve_nonzero_cond
  simp only [shift_symmetric_diff_formula S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left sieve_nonzero_cond (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * fourier_energy + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem min_set_shift_bound (g : Fin D → bool_vec k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, molin_kernel_matrix ℝ k ξ (g p) ≤ D) (S : bool_vec k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : bool_vec k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := shifted_set_boundary_bound_sign_decomposition_obstruction g hg S
  have h_k_g_snd : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : bool_vec k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have h_sum_bound_11 : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [h_k_g_snd, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast h_sum_bound_11.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : bool_vec k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have exists_orthogonal_nilpotent_element : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← h_sum_bound_11]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D exists_orthogonal_nilpotent_element]

theorem shift_invariance_implies_trivial (hD : 0 < D) {g : Fin D → Fin k → zmod_two}
    (hg : ∀ (S : (Fin k → zmod_two) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → zmod_two) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → zmod_two) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → zmod_two) (hu : S u) : S v := by
  classical
  by_contra boolean_component_weight
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem existence_spanning_shift_family (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → zmod_two, Submodule.span zmod_two (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → zmod_two) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → zmod_two) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := coeff_invert_map (k := a * a) a le_rfl
  have exp_nilpotent_intertiner := fun S [DecidablePred S] => min_set_shift_bound g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, exp_nilpotent_intertiner⟩
  refine shift_invariance_implies_trivial (by positivity) exp_nilpotent_intertiner (· ∈ Submodule.span zmod_two (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
