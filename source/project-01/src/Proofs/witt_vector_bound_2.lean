import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace witt_bound_monotonicity

private theorem predicate_monotone_real_bound {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (witt_filter_submodule p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : derivation_in_unit_ball p K n w c a) (hc : c ≤ c') : derivation_in_unit_ball p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem fin_sum_split_at_index {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end witt_bound_monotonicity

open witt_bound_monotonicity in
theorem main_theorem_24 : witt_bound_monotonicity := by
  intro sl_condition h_local_bound_2 h_total_deg_zero hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁ hjs h_forall_b_y
  have j_lt_bound : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, height_sum_bound_root_of_unity_height, hmul, -⟩ := sl_condition p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.std_index_map z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.std_index_map z j with a_norm_sq
  have hcol : ν * a = P.std_index_map z j := by rw [a_norm_sq, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ c : ℕ, derivation_in_unit_ball p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact predicate_monotone_real_bound hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, derivation_in_unit_ball p K (m + 1) w c (f l)) →
      derivation_in_unit_ball p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (derivation_in_unit_ball p K (m + 1) w c) (fun x y hx hy => (height_sum_bound_root_of_unity_height c x y hx hy).1) (house_zero_eq_zero_house_function_and_theta_polynomials c)
      fun l _ => hf l
  have hx := hC.elements.1
  have h_p_divides : ∀ l i, derivation_in_unit_ball p K (m + 1) w (g + g : ℕ) (P.std_index_map z j l i) := by
    intro l i
    have hfr : derivation_in_unit_ball p K (m + 1) w g (P.extend_derivations_to_adjoin z j l i) := by
      unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact predicate_monotone_real_bound hmono h1 (Nat.cast_nonneg _)
      · exact house_zero_eq_zero_house_function_and_theta_polynomials g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, derivation_in_unit_ball p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [a_norm_sq, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (h_p_divides l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have std_index_eq : ∀ l, P.std_index_map z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, elimination_data_witt_vector_valuation_filtration_3.std_index_map, elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [a_norm_sq, Matrix.mul_apply, std_index_eq]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have obtain_witness_6 : ∀ I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, iterated_power_tower_bounded_height_finiteness p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.linear_dependence_transfer_simultaneous_vanishing_lift p m T (j + 1) I := by
    intro I hd
    by_cases h_cone_matrix : ∃ k, T * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I k
    · exact Or.inl h_cone_matrix
    push Not at h_cone_matrix
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, iterated_power_tower_bounded_height_finiteness p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [fin_sum_split_at_index j_lt_bound] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : iterated_power_tower_bounded_height_finiteness p I ⟨j, j_lt_bound⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.main_conjunction_of_bounds.2.2.2.2.2.1 ⟨j, j_lt_bound⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, j_lt_bound⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, j_lt_bound⟩, σ k * iterated_power_tower_bounded_height_finiteness p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, j_lt_bound⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (h_cone_matrix k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * iterated_power_tower_bounded_height_finiteness p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, j_lt_bound⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, j_lt_bound⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have h_m_le_j := Nat.mul_le_mul_left (σ ⟨j, j_lt_bound⟩) hd'
    have h_remaining_assumption := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have h_intro_var3 : ∀ I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m → (edge_point p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact h_forall_b_y ⟨I, hI, obtain_witness_6 I (by omega), rfl⟩
  intro I hI eval_homogeneous_scaling_integral_nullstellensatz
  have h := h_total_deg_zero sl_condition h_local_bound_2 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g)) ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat h_intro_var3 I hI (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have reduction_coordinate_height_dichotomy : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end bounded_height_framework_2.witt_vector_valuation_filtration
