module

public import Proofs.local_consistency_domain
public import Auxiliary.variance_discrepancy_concentration
import Proofs.fiber_counting_coloring
import Proofs.indicator_linear_form_extension

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open uniform_bounded_frequency

private def bounded_walk_property_bounded_approximation_arrays_3 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H)
    (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, count_in_set fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, count_in_set (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * count_in_set (pos m · = v) ^ 2 ≤ 1000 * ∑ u, count_in_set (loc · = u) ^ 2 + c₀

private lemma exists_bounded_walk_for_small_k_bounded_approximation_arrays_3 {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → bool_vec k) (m c₀ : ℕ), bounded_walk_property_bounded_approximation_arrays_3 g m c₀ := by
  obtain ⟨g, m, C, hC⟩ := @finite_class_number_property.on_implies ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, C, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hC E loc
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by simpa only [eq_card] using h2)
  · simpa [eq_card] using h3 v

private lemma bounded_walk_implies_covering_bound {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {g : G → H} {m c₀ : ℕ} (hb : bounded_walk_property_bounded_approximation_arrays_3 g m c₀) {C d β ld : ℕ} (hβ : 0 < β)
    (hC : ld * d ≤ C * β) :
    compatible_subring_structure (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  have hH : 0 < card H := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (card H * card H) + card H * β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * m + 9 + card H * (t + 2) + 2 * c₀ +
    C ^ 2 * (2 * c₀ + 2 * (card H * t ^ 2)) := ⟨_, rfl⟩
  refine ⟨c, fun J _ a b => ?_⟩
  have h_extra_7 : (8 * m + 9) * (card J + 1) + card H * (t + 2) * (card J + 1) ≤
      c * (card J + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have mul_le_mul_pow_add : ∀ p : J × Bool → Prop, count_in_set p ≤ card J * 2 := fun p => by
    unfold count_in_set; exact (card_filter_le _ _).trans_eq (by simp)
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  beta_reduce at h2 h3
  obtain ⟨cc, hcc⟩ := exists_coloring_fiber_bound (pos m)
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun u => count_in_set (pos m · = u)) univ_nonempty
  obtain ⟨r, hr1, norm_inv_two_real_le_one⟩ := exists_r_bounding_M (count_in_set (pos m · = v₀) + 2 * (card H * card H)) hH hβ
  obtain ⟨s, inj, hs⟩ := curry_at_pair (r := r) (p := pos m) (c := fun e => cc e.1) fun u w =>
    Nat.le_of_mul_le_mul_left
      (((hcc u w).trans (by have := hv₀ u (mem_univ _); omega)).trans hr1) hH
  have hX : card H * (r * β) ≤ count_in_set (pos m · = v₀) + t := by omega
  have term_tltcpd : card H * (r * β) ≤ card J * 2 + t := hX.trans (by have := mul_le_mul_pow_add (pos m · = v₀); omega)
  have hS := conditional_sum_squared_bound a b
  refine ⟨r, fun p => ∑ i : Fin m, count_in_set fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_,
    ?_, fun 𝓦 Λ cl h_in_closure_2 => ?_⟩
  · have := (Nat.le_mul_of_pos_right r hβ).trans ((Nat.le_mul_of_pos_left _ hH).trans term_tltcpd)
    nlinarith [Nat.le_mul_of_pos_left t hH, Nat.zero_le (card H * (t + 2) * card J)]
  · refine (sum_le_sum fun i _ => mul_le_mul_pow_add _).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * card J), Nat.zero_le (card H * (t + 2) * (card J + 1))]
  · dsimp only
    have k := polynomial_bound_from_constraints (M := count_in_set (pos m · = v₀)) hC hX
    have matrix_left_inverse : C ^ 2 * (2 * (card H * count_in_set (pos m · = v₀) ^ 2) + 2 * (card H * t ^ 2)) ≤
        C ^ 2 * (4000 * (∑ u, count_in_set (a · = u) ^ 2 + ∑ u, count_in_set (b · = u) ^ 2) +
          (2 * c₀ + 2 * (card H * t ^ 2))) :=
      Nat.mul_le_mul_left _ (by have := h3 v₀; omega)
    nlinarith [Nat.zero_le (card H * (t + 2)), Nat.zero_le m]
  · have hw := stepwise_additive_walk (𝓦 := 𝓦) g h1 m
    rw [h0] at hw
    obtain ⟨f, hf, he⟩ := exists_extension_indicator_equality (c := cc) hw inj hs cl h_in_closure_2
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, he⟩
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (card H) term_tltcpd, Nat.zero_le (card H * t * card J)]

theorem uniform_bounded_frequency_holds : uniform_bounded_frequency := fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => by
  obtain ⟨g, m, c₀, hb⟩ := exists_bounded_walk_for_small_k_bounded_approximation_arrays_3 hk
  exact ⟨_, bounded_walk_implies_covering_bound hb hβ hC⟩⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
