module

public import Proofs.local_consistency_domain
public import Auxiliary.combinatorial_variance_bound
import Proofs.fiber_count_encoding
import Proofs.indicator_encoding_identity

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open uniform_bounded_frequency

private def bounded_walk_property_bounded_approximation_arrays_2 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H) (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, count_in_set fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, count_in_set (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * count_in_set (pos m · = v) ^ 2 ≤ 1000 * ∑ u, count_in_set (loc · = u) ^ 2 + c₀

private lemma exists_bounded_walk_for_small_k_bounded_approximation_arrays_2 {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → bool_vec k) (m c₀ : ℕ), bounded_walk_property_bounded_approximation_arrays_2 g m c₀ := by
  obtain ⟨g, m, c₀, h⟩ := @combinatorial_variance_and_discrepancy.main_combinatorial_conjecture ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, c₀, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := h E loc
  simp only [← eq_card] at load top
  refine ⟨pos, mv, start, step, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 load
  · simpa using top v

private lemma bounded_walk_implies_dispersion {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {g : G → H} {m c₀ : ℕ}
    (hb : bounded_walk_property_bounded_approximation_arrays_2 g m c₀) {C d β ld : ℕ} (hβ : 0 < β) (hC : ld * d ≤ C * β) :
    height_function_structure_valuation_module_main_theorems (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  obtain ⟨h, hh⟩ : ∃ h, h = card H := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (h * h) + h * β := ⟨_, rfl⟩
  refine ⟨(8 * m + 9) + h * (t + 2) + (2 * c₀ + C ^ 2 * (2 * c₀ + 2 * (h * t ^ 2))), fun J _ a b => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  obtain ⟨c, hc⟩ := existence_of_balancing_function (pos m)
  obtain ⟨v, -, frame_derivative_formula⟩ := exists_max_image univ (fun v => count_in_set (pos m · = v)) univ_nonempty
  obtain ⟨r, r₁, r₂⟩ := multiplicative_approximation_existence (count_in_set (pos m · = v) + 2 * (h * h)) h0 hβ
  rw [add_assoc, ← ht] at r₂
  rw [← hh] at hc top
  obtain ⟨s, inj, hs⟩ := curry_at_pair (p := pos m) (c := fun e => c e.1) (r := r) (β := β) fun u w =>
    Nat.le_of_mul_le_mul_left ((hc u w).trans ((Nat.add_le_add_right (frame_derivative_formula u (mem_univ _)) _).trans r₁)) h0
  have two_element_finset : ∀ p : J × Bool → Prop, count_in_set p ≤ 2 * card J := fun p => (card_le_univ _).trans (by simp [mul_comm])
  have cells : h * (h * (r * β)) ≤ h * (t + 2) * (card J + 1) := by
    have := two_element_finset (pos m · = v)
    rw [mul_assoc h (t + 2)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨r, fun p => ∑ i : Fin m, count_in_set fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_, ?_,
    fun 𝓦 Λ cl h_in_closure_3 => ?_⟩
  ·
    have : r ≤ h * (h * (r * β)) := (Nat.le_mul_of_pos_right r hβ).trans
      ((Nat.le_mul_of_pos_left _ h0).trans (Nat.le_mul_of_pos_left _ h0))
    simp only [add_mul _ _ (card J + 1)]
    omega
  ·
    have : ∑ i : Fin m, count_in_set (fun e => pos i e = p.1 ∧ mv i e = some p.2) ≤ (8 * m + 9) * (card J + 1) := by
      refine (sum_le_card_nsmul _ _ _ fun _ _ => two_element_finset _).trans ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
    simp only [add_mul _ _ (card J + 1)] at this ⊢
    omega
  ·
    have threshold_power := degree_bound_inequality_fiber_count_polynomial_encoding hC r₂
    have hQ := cond_fiber_count_bound a b
    have frame_derivative_formula := top v
    rw [← hh]
    generalize ∑ u, count_in_set (a · = u) ^ 2 + ∑ u, count_in_set (b · = u) ^ 2 = Z at *
    have := Nat.mul_le_mul_left (C ^ 2) (by omega : 2 * (h * count_in_set (pos m · = v) ^ 2) + 2 * (h * t ^ 2) ≤
      4000 * Z + (2 * c₀ + 2 * (h * t ^ 2)))
    rw [mul_add _ (4000 * Z)] at this
    rw [add_mul, mul_assoc (C ^ 2)]
    dsimp only
    omega
  ·
    obtain ⟨f, hf, value⟩ := existence_polynomial_encoding (start ▸ apply_swaps_along_list (𝓦 := 𝓦) g step m) inj hs cl h_in_closure_3
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, value⟩
    have : (4 * m + 3) * (card J * 2) + 3 * card J ≤ (8 * m + 9) * (card J + 1) := by nlinarith
    simp only [← hh, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, add_mul _ _ (card J + 1)] at this ⊢
    omega

theorem main_uniform_bounded_frequency : uniform_bounded_frequency := by
  refine fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => ?_⟩
  obtain ⟨g, m, c₀, hb⟩ := exists_bounded_walk_for_small_k_bounded_approximation_arrays_2 hk
  exact ⟨_, bounded_walk_implies_dispersion hb hβ hC⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
