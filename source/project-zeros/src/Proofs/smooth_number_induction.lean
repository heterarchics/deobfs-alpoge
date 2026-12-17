module
public import Proofs.circuit_complexity_witness
public import Proofs.smooth_number_box_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
noncomputable section

lemma exists_decomposition_bound {x c c₂ C η k W G w v : ℕ} (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂) (hC : c₂ ≤ 2 ^ C)
    (hG : c₂ ≤ G) (hw : 0 < w) (hη : 2 * η ≤ k + 1) (hW : W * 2 ^ k * (x * w) ≤ v) (boolean_component_weight : G * 2 ^ η * (x * w) ≤ v) :
    ∃ W₁ W' k', W * (2 * 2 ^ η) ≤ W₁ ∧ G ≤ W₁ ∧ x * (W₁ * (3 * 2 ^ η) * w) ≤ 12 * v ∧
      v ≤ x * (W₁ * (3 * 2 ^ η) * w) ∧ c * W₁ ≤ c₂ * W' ∧ c₂ * (3 * 2 ^ η) ≤ 2 ^ k' ∧ k' ≤ η + 2 + C ∧
      W' * 2 ^ k' * w ≤ v := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ η * (x * w) := ⟨_, rfl⟩
  have hx0 : 0 < x := by omega
  have hD0 : 0 < D := by rw [hD]; positivity
  have h1 : 4 * v / D * D ≤ 4 * v := Nat.div_mul_le_self _ _
  have h2 : 4 * v < 4 * v / D * D + D := Nat.lt_div_mul_add hD0
  have h_group : G * D ≤ v := by rw [hD]; calc G * (2 ^ η * (x * w)) = G * 2 ^ η * (x * w) := by ring
    _ ≤ v := boolean_component_weight
  have h_dim_bound_3 : G ≤ 4 * v / D := (Nat.le_div_iff_mul_le hD0).2 (by linarith)
  have c2_bound : c₂ ≤ c * (4 * v / D) := by nlinarith
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c₂ ≤ 2 ^ Nat.clog 2 c₂ := Nat.le_pow_clog (by norm_num) c₂
  have h_final_bound_2 : 2 ^ Nat.clog 2 c₂ ≤ 2 * c₂ := two_pow_clog_le_two_mul h0
  have hW' : (c * (4 * v / D) / c₂ + 1) * c₂ ≤ 2 * (c * (4 * v / D)) := by
    have := Nat.div_mul_le_self (c * (4 * v / D)) c₂
    rw [add_mul, one_mul]; linarith
  have eval_rename_sum_inr_eq_aeval_map : ∀ W₁, x * (W₁ * (3 * 2 ^ η) * w) = 3 * (W₁ * D) := fun W₁ => by rw [hD]; ring
  refine ⟨4 * v / D, c * (4 * v / D) / c₂ + 1, η + 2 + Nat.clog 2 c₂, ?_, h_dim_bound_3, ?_, ?_,
    (Nat.lt_mul_div_succ _ h0).le, ?_, ?_, ?_⟩
  · refine (Nat.le_div_iff_mul_le hD0).2 ?_
    have hk : 2 ^ η * 2 ^ η ≤ 2 * 2 ^ k := by
      rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc W * (2 * 2 ^ η) * D = 2 * (2 ^ η * 2 ^ η) * (W * (x * w)) := by rw [hD]; ring
      _ ≤ 2 * (2 * 2 ^ k) * (W * (x * w)) := by gcongr
      _ = 4 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 4 * v := by linarith
  · rw [eval_rename_sum_inr_eq_aeval_map]; linarith
  · have h_etale_chart : D ≤ v := le_trans (Nat.le_mul_of_pos_left D (by omega)) h_group
    rw [eval_rename_sum_inr_eq_aeval_map]; linarith
  · calc c₂ * (3 * 2 ^ η) ≤ 2 ^ Nat.clog 2 c₂ * (4 * 2 ^ η) := Nat.mul_le_mul nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (by omega)
      _ = 2 ^ (η + 2 + Nat.clog 2 c₂) := by rw [pow_add, pow_add]; ring
  · have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 hC; omega
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < x by omega)
    calc x * ((c * (4 * v / D) / c₂ + 1) * 2 ^ (η + 2 + Nat.clog 2 c₂) * w)
        = 4 * ((c * (4 * v / D) / c₂ + 1) * 2 ^ Nat.clog 2 c₂) * D := by rw [hD, pow_add, pow_add]; ring
      _ ≤ 4 * ((c * (4 * v / D) / c₂ + 1) * (2 * c₂)) * D := by gcongr
      _ = 8 * ((c * (4 * v / D) / c₂ + 1) * c₂) * D := by ring
      _ ≤ 8 * (2 * (c * (4 * v / D))) * D := by gcongr
      _ = 16 * c * (4 * v / D * D) := by ring
      _ ≤ 16 * c * (4 * v) := by gcongr
      _ = 64 * c * v := by ring
      _ ≤ x * v := by gcongr

variable {x c c₂ C : ℕ} {V : Val} {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {T h i₀ i₁ v₀ K n v M : ℕ}

lemma threshold_time (H : inductive_step_propagation x c c₂ C) (E : flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {i W N k η τ w : ℕ} {p : box_parameter} (hi : i₀ ≤ i)
    (hi' : i + (3 + p.bounded_complexity_in_range) ≤ i₁) (hN : N ≤ 2 ^ k) (hk : k ≤ 2 * η) (hη : 2 * η ≤ k + 1) (hτ : (τ + η + 1) ^ 5 ≤ w)
    (hτ' : C * (2 * (η + 2) + 1) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w) (hW : W * 2 ^ k * (x * w) ≤ v)
    (boolean_component_weight : 2 ^ (T / 2 + C) * 2 ^ η * (x * w) ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * is_pow_of_succ w) ≤ M)
    (next : ∀ W' k', k' ≤ η + 2 + C → W' * 2 ^ k' * w ≤ v → box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h (i + 3) p W' (2 ^ k') (2 * (η + 2) + C) w) :
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (⟨3, M, M, 0, 12 * v⟩ + p) W N τ (x * w) := by
  have ⟨hF, _, cast_expansion_eq, _, norm_eq_self_2, hK, _⟩ := E
  have hw0 : 0 < w := by omega
  have hx0 : 0 < x := by omega
  have hlg := positivity_smooth_number_induction w
  obtain ⟨W₁, W', k', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ :=
    exists_decomposition_bound (G := 2 ^ (T / 2 + C)) hx hc h0 hC
      (le_trans hC (Nat.pow_le_pow_right (by norm_num) (by omega))) hw0 hη hW boolean_component_weight
  have hv₁ : W₁ * (3 * 2 ^ η) * w ≤ v := by
    have : 64 * (W₁ * (3 * 2 ^ η) * w) ≤ x * (W₁ * (3 * 2 ^ η) * w) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hS := H V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ v₀ K n E i W₁ W' (3 * 2 ^ η) (η + 2) (2 * (η + 2)) w p hi (by omega)
    (by rw [pow_add]; omega) le_rfl hτ' hn (by omega) h2
    (calc C * (W₁ * (3 * 2 ^ η)) ≤ C * (W₁ * (3 * 2 ^ η) * w) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hw0)
      _ ≤ C * v := Nat.mul_le_mul_left _ hv₁
      _ ≤ 2 ^ T := hT)
    (le_trans (by omega) (Nat.le_mul_of_pos_left w (by positivity)))
    (Nat.le_of_mul_le_mul_left (le_trans hv₀ h4) hx0) h5 (monotone_decrease_smooth_number_induction (next W' k' h7 z_sub_x_ne_zero) le_rfl reduction_coordinate_height_dichotomy le_rfl le_rfl)
  have house_pow_le_pow_house : 2 ^ (2 * η) ≤ 2 * 2 ^ k := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hη
  have hC' := step_up_smooth_number_induction_4 (m := 2 * v) (le_trans hN (Nat.pow_le_pow_right (by norm_num) hk))
    (le_trans hτ (Nat.le_mul_of_pos_left w hx0))
    (calc W * 2 ^ (2 * η) * (x * w) ≤ W * (2 * 2 ^ k) * (x * w) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ house_pow_le_pow_house)
      _ = 2 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 2 * v := by omega)
    (monotone_decrease_smooth_number_induction hS h1 le_rfl (by omega) le_rfl)
  refine replace_prime_smooth_number_induction_2 hC' ?_ (hF.comp_2 hi (by omega) hi')
  have hA : C * K * (W₁ * (3 * 2 ^ η) * w) * is_pow_of_succ w ≤ C * (K * v * is_pow_of_succ w) := by
    calc C * K * (W₁ * (3 * 2 ^ η) * w) * is_pow_of_succ w = C * (K * (W₁ * (3 * 2 ^ η) * w) * is_pow_of_succ w) := by ring
      _ ≤ C * (K * v * is_pow_of_succ w) := by gcongr
  have hB : v ≤ K * v * is_pow_of_succ w := by
    calc v = 1 * v * 1 := by ring
      _ ≤ K * v * is_pow_of_succ w := by gcongr <;> omega
  rw [add_mul] at hM
  refine ⟨by show 3 + p.bounded_complexity_in_range + 0 ≤ 3 + p.bounded_complexity_in_range; omega, ?_, ?_, by show 0 + p.α + 0 ≤ 0 + p.α; omega, ?_⟩
  · show C * K * (W₁ * (3 * 2 ^ η) * w) * is_pow_of_succ w + p.cm + 40 * (2 * v) ≤ M + p.cm
    linarith
  · show C * K * (W₁ * (3 * 2 ^ η) * w) * is_pow_of_succ w + p.s + (2 * 10 ^ 15 * (2 * v) + 40 * (2 * v)) ≤ M + p.s
    linarith
  · show x * (W₁ * (3 * 2 ^ η) * w) + p.S + 0 ≤ 12 * v + p.S
    linarith

lemma inductive_step_iterated (H : inductive_step_propagation x c c₂ C) (E : flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n) (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {B R w u : ℕ} (hB : 2 * C + 5 ≤ B) (hR : 2 * B ≤ R)
    (h_choose_r : (R + 2 * B + 4) ^ 5 ≤ w) (bdd_above_witness : C * (B + 6) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w)
    (boolean_component_weight : 2 ^ (T / 2 + C) * 2 ^ B * u ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * is_pow_of_succ u) ≤ M)
    (hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ M) (l : ℕ) :
    ∀ i W N k τ, i₀ ≤ i → i + 3 * l ≤ i₁ → N ≤ 2 ^ k → k ≤ 2 ^ l + 2 * C + 5 → k ≤ B → τ ≤ R → x ^ l * w ≤ u →
      W * 2 ^ k * (x ^ l * w) ≤ v → box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ W N τ (x ^ l * w) := by
  have hF := E.1
  have hx0 : 0 < x := by omega
  have prop_preserved_equiv : R + 2 * B + 4 ≤ w := le_trans (Nat.le_self_pow (by norm_num) _) h_choose_r
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk h_orthogonal_8 hτ hu aeval_sum_elim_eq
    simp only [pow_zero, one_mul] at hu aeval_sum_elim_eq hk ⊢
    have h_size_component_2 : W * N * w ≤ v := le_trans (by gcongr) aeval_sum_elim_eq
    have from_membership : k + 1 ≤ 2 * C + 7 := by omega
    refine replace_prime_smooth_number_induction_2 (base_existence_smooth_number_induction (k := k) (b := 2 * w) hN (by omega)) ?_
      (hF.comp_2 hi (by omega) (by show i + 3 * 0 ≤ i₁; omega))
    refine ⟨by show 0 ≤ 3 * 0; omega, by show 0 ≤ (0 + 1) * M; omega, ?_, le_rfl, by show 0 ≤ 12 * 0 * v; omega⟩
    show W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) ≤ (0 + 1) * M
    calc W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) = 2004 * ((W * N * w) * (k + 1) ^ 2) := by ring
      _ ≤ 2004 * (v * (2 * C + 7) ^ 2) := by gcongr
      _ = 2004 * (2 * C + 7) ^ 2 * v := by ring
      _ ≤ M := hM'
      _ = (0 + 1) * M := by ring
  | succ l ih =>
    intro i W N k τ hi hi' hN hk h_orthogonal_8 hτ hu aeval_sum_elim_eq
    have hw1 : w ≤ x ^ l * w := Nat.le_mul_of_pos_left w (by positivity)
    have hxl : x ^ l * w ≤ x ^ (l + 1) * w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right hx0 (Nat.le_succ l))
    have hxu : x * (x ^ l * w) ≤ u := by rw [← mul_assoc, ← pow_succ']; exact hu
    have intertwining_structured_decomposition_partition_3 : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
    have e : (⟨3 * (l + 1), (l + 1 + 1) * M, (l + 1 + 1) * M, 0, 12 * (l + 1) * v⟩ : box_parameter) =
        ⟨3, M, M, 0, 12 * v⟩ + ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ := by
      show _ = box_parameter.mk (3 + 3 * l) (M + (l + 1) * M) (M + (l + 1) * M) (0 + 0) (12 * v + 12 * l * v)
      congr 1 <;> ring
    rw [e, show x ^ (l + 1) * w = x * (x ^ l * w) by ring]
    refine threshold_time (η := (k + 1) / 2) H E hx hc h0 hC hv₀ hT hi (by show i + (3 + 3 * l) ≤ i₁; omega) hN
      (by omega) (by omega) ?_ ?_ (Dvd.dvd.mul_left hn _) (le_trans hw hw1)
      (by rw [← mul_assoc x, ← pow_succ']; exact aeval_sum_elim_eq) ?_
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rank_monotone_in_naturals (le_trans hxl hu)))) hM) ?_
    · calc (τ + (k + 1) / 2 + 1) ^ 5 ≤ (R + 2 * B + 4) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ ≤ w := h_choose_r
        _ ≤ x ^ l * w := hw1
    · exact le_trans (Nat.mul_le_mul_left C (by omega)) (le_trans bdd_above_witness hw1)
    · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hxu) boolean_component_weight
    · intro W' k' hk' hW'
      exact ih (i + 3) W' (2 ^ k') k' (2 * ((k + 1) / 2 + 2) + C) (by omega) (by omega) le_rfl (by omega)
        (by omega) (by omega) (le_trans hxl hu) hW'

end
end entropy_decomposition_determinant.circuit_complexity_encoding.smooth_number_induction
