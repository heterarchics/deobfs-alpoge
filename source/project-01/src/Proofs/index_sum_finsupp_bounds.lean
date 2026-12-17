import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace main_theorem_part7_hypotheses

theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : spanning_communicator_condition dep) :
    ∑ l, iterated_power_tower_bounded_height_finiteness p b l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) b := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem index_sum_inequality {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (I : spanning_communicator_condition fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, iterated_power_tower_bounded_height_finiteness p I l ≤ index p m Γ I := by
  rw [sum_equals_finsupp_weight_finsupp_weight_graded_submodule]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))


theorem index_sum_bound_from_numerical_condition {s r : ℕ} {φ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) {p m W T θ g : ℕ} (hnum : P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g)
    (I : spanning_communicator_condition fun _ : Fin (s + r) => m + 1) (hN : ∑ k, iterated_power_tower_bounded_height_finiteness p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.linear_dependence_transfer_simultaneous_vanishing_lift p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold elimination_data_witt_vector_valuation_filtration_3.linear_dependence_transfer_simultaneous_vanishing_lift
  by_cases h1 : ∃ k, T * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val, iterated_power_tower_bounded_height_finiteness p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have h_intro_127 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← h_intro_127, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, iterated_power_tower_bounded_height_finiteness p I k + ∑ k ∈ U, iterated_power_tower_bounded_height_finiteness p I k = ∑ k, iterated_power_tower_bounded_height_finiteness p I k := by
    rw [h_intro_127, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (iterated_power_tower_bounded_height_finiteness p I k : ℤ)) with h_ratio_quantity_eq
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (iterated_power_tower_bounded_height_finiteness p I k : ℤ) := by
    rw [h_ratio_quantity_eq, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have h_exp_le_x : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, iterated_power_tower_bounded_height_finiteness p I k : ℕ) : ℤ) + ((∑ k ∈ U, iterated_power_tower_bounded_height_finiteness p I k : ℕ) : ℤ) = ((∑ k, iterated_power_tower_bounded_height_finiteness p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, iterated_power_tower_bounded_height_finiteness p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have phi_preserves_sum_condition : ((∑ k, iterated_power_tower_bounded_height_finiteness p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 phi_preserves_sum_condition
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * iterated_power_tower_bounded_height_finiteness p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (iterated_power_tower_bounded_height_finiteness p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have ideal_restriction_norm_bound : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (iterated_power_tower_bounded_height_finiteness p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (iterated_power_tower_bounded_height_finiteness p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (iterated_power_tower_bounded_height_finiteness p I k : ℤ)) := by rw [h_ratio_quantity_eq, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (iterated_power_tower_bounded_height_finiteness p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have zero_character_bounded_denominator : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left h_exp_le_x ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) zero_character_bounded_denominator
  zify
  push_cast at hG' hsum ideal_restriction_norm_bound ⊢
  rw [hsum]
  linarith

theorem sum_bound_from_index_bound {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = gamma_bound m D n) (hθ : θ' ≤ theta_prime_bound_witt_vector_valuation_filtration_3_2 m D n) (I : spanning_communicator_condition fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, iterated_power_tower_bounded_height_finiteness p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, gamma_bound, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : theta_prime_bound_witt_vector_valuation_filtration_3_2 m D n = Γ * (E + 1) := by rw [theta_prime_bound_witt_vector_valuation_filtration_3_2, hΓ]
      omega
    have h_step_infimum : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, gamma_bound]
    rw [hG]
    refine h0.trans ?_
    rw [h_step_infimum]
    nlinarith
  have h1 := index_sum_inequality (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, iterated_power_tower_bounded_height_finiteness p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, iterated_power_tower_bounded_height_finiteness p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem sin_pi_shifted_bound {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2) (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end main_theorem_part7_hypotheses

open main_theorem_part7_hypotheses in
theorem main_theorem_50 : main_theorem_part7_hypotheses := by
  intro sl_condition h_local_bound_2 a_in_o h_intro_49 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk h_forall_b_y I hI
  have hjs : P.j₁ ≤ s := hC.main_conjunction_of_bounds.2.1
  obtain ⟨M, -, h_span_insert, h_last_23⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have h_std_index_eq : P.std_index_map z P.j₁ * M = 1 := h_span_insert
  have h_two_m_plus_one_le_gamma : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, gamma_bound]; omega
  obtain ⟨height_bound_exponent_core_height_inequality, combined_geometry_hyp, aeval_homogeneous_scaling_independence_valuation⟩ := h_local_bound_2 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have h_approx_cond_2 : (shift p m z.x Q).coeff I = (edge_point p m z.x (P.std_index_map z P.j₁ * M) Q).coeff I := by
    rw [h_std_index_eq, a_in_o]
  rw [h_approx_cond_2, (aeval_homogeneous_scaling_independence_valuation S M I).1 _ z.x (P.std_index_map z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : height_bound_exponent_core_height_inequality I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := combined_geometry_hyp I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (edge_point p m z.x (P.std_index_map z P.j₁) Q).coeff I' ∈ 𝔅 :=
    h_forall_b_y ⟨I', hI', index_sum_bound_from_numerical_condition P hC.main_conjunction_of_bounds I' (sum_bound_from_index_bound hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have h_mem_ideal_4 : ∑ l, iterated_power_tower_bounded_height_finiteness p I l ≤ (θ' + 1) * p ^ m := by
    have := index_sum_inequality (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : height_bound_exponent_core_height_inequality I' I ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine h_intro_49 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (height_bound_exponent_core_height_inequality I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, h_const_apply, -⟩ := combined_geometry_hyp I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [h_const_apply] using h_mem_ideal_4
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (height_bound_exponent_core_height_inequality I' I) ∈
      witt_filter_submodule p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (sl_condition p K (m + 1) η S w).2.2.2.2.2.2.2 _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => h_last_23 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast sin_pi_shifted_bound (by omega)
  exact Submodule.mul_mem_mul hmem ((sl_condition p K (m + 1) η S w).1 hle hJ2)

end bounded_height_framework_2.witt_vector_valuation_filtration
