import Proofs.recurrence_approximation
import Proofs.int_primitive_recursive_2

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem main_implication_chain_wrapper : main_implication_computable_dichotomy := by
  rintro h_param_6 ⟨galois_height_and_weighted_combinations, h_family_bound_2, h_intro_vars_4⟩ ⟨nilpotent_triple, W, log_abs_ideal_bound, hW, neg_witness_pair⟩ ⟨N', hN', computable_bound_fn⟩
  have hN : Computable₂ fun k H => max (galois_height_and_weighted_combinations k H) (nilpotent_triple k H) := Primrec.nat_max.to_comp.comp₂ h_family_bound_2 log_abs_ideal_bound
  refine ⟨fun k H => max (galois_height_and_weighted_combinations k H) (nilpotent_triple k H),
    fun k H => max (max (galois_height_and_weighted_combinations k H) (nilpotent_triple k H) + W k H) (N' (max (galois_height_and_weighted_combinations k H) (nilpotent_triple k H), k, H)), hN, ?_, ?_⟩
  · have h_computable_12 : Computable₂ fun k H => N' (max (galois_height_and_weighted_combinations k H) (nilpotent_triple k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) h_computable_12
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : eventually_nonneg_dominant β Q
  · exact Or.inl fun m hm => h_intro_vars_4 k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases h_theta_5 : some_negative_dominant β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, exponential_inverse_for_level_two, m_ge_three⟩ :=
        neg_witness_pair k H a u hu r hr s β Q hf h_theta_5 (max (galois_height_and_weighted_combinations k H) (nilpotent_triple k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans exponential_inverse_for_level_two.le (le_max_left _ _), m_ge_three⟩
    · obtain ⟨m, hm1, -, m_ge_three⟩ := neg_witness_pair k H a u hu r hr s β Q hf h_theta_5 (max M (nilpotent_triple k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, m_ge_three⟩
  obtain ⟨reduction_coordinate_height_dichotomy, h7⟩ := h_param_6 k H a u hu r hr s β Q hf hs hSt h_theta_5
  have hD : total_degree_plus_one β Q = 6 ∧ ¬c_special_form 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h h_theta_5
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, exponential_inverse_for_level_two, m_ge_three⟩ :=
      computable_bound_fn (max (galois_height_and_weighted_combinations k H) (nilpotent_triple k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans exponential_inverse_for_level_two (le_max_right _ _), m_ge_three⟩
  · obtain ⟨m, hm1, -, m_ge_three⟩ := computable_bound_fn M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, m_ge_three⟩

theorem sign_pattern_dichotomy {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : dichotomy_property P N N') {a init : List ℤ} (hl : valid_initial_segment a init)
    (hP : property_holds_for_all_representations P a.length (iterate_head_value a init)) {r : ℕ}
    (hr : r < double_factorial_bound_height_and_lattice_definitions a.length) :
    (∀ q, N a.length (max_nat_abs_bound a init) ≤ q →
        0 ≤ iterate_head_value a init (double_factorial_bound_height_and_lattice_definitions a.length * q + r)) ∨
      ((∃ q, N a.length (max_nat_abs_bound a init) ≤ q ∧ q ≤ N' a.length (max_nat_abs_bound a init) ∧
          iterate_head_value a init (double_factorial_bound_height_and_lattice_definitions a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ iterate_head_value a init (double_factorial_bound_height_and_lattice_definitions a.length * q + r) < 0) := by
  have hu := list_to_sequence_property_main a init hl
  obtain ⟨s, β, Q, hf, -⟩ := complex_approximation_conjugate_symmetry_main _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (iterate_head_value a init (double_factorial_bound_height_and_lattice_definitions a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [weighted_polynomial_eval_sum]
    have k_nonneg : iterate_head_value a init (double_factorial_bound_height_and_lattice_definitions a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem property_decomposition_wrapper : property_decomposition := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => max_nat_abs_bound p.1 p.2 :=
    primrec_of_pair_fn.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => double_factorial_bound_height_and_lattice_definitions p.1.length :=
    (computability_of_key_bound_functions (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have h_n_ne_zero : Computable fun p : List ℤ × List ℤ => N p.1.length (max_nat_abs_bound p.1 p.2) :=
    hN.comp hk hH
  have h_coeff_bind : Computable fun p : List ℤ × List ℤ => N' p.1.length (max_nat_abs_bound p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have h_all_nonneg_computable : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => all_nonneg_in_range p b.1 b.2 :=
    primrec_all_nonneg_in_range.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      double_factorial_bound_height_and_lattice_definitions p.1.length * N p.1.length (max_nat_abs_bound p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL h_n_ne_zero
  have hhi : Computable fun p : List ℤ × List ℤ =>
      double_factorial_bound_height_and_lattice_definitions p.1.length * (N' p.1.length (max_nat_abs_bound p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL h_coeff_bind
  have hmax : Computable fun p : List ℤ × List ℤ => double_factorial_bound_height_and_lattice_definitions p.1.length *
      max (N p.1.length (max_nat_abs_bound p.1 p.2)) (N' p.1.length (max_nat_abs_bound p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp h_n_ne_zero h_coeff_bind)
  constructor
  · refine ⟨_, h_all_nonneg_computable.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [all_nonneg_in_range_iff]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := fun r (hr : r < double_factorial_bound_height_and_lattice_definitions a.length) =>
      sign_pattern_dichotomy hD hl hP hr
    set L := double_factorial_bound_height_and_lattice_definitions a.length
    set K := N a.length (max_nat_abs_bound a init)
    set K' := N' a.length (max_nat_abs_bound a init)
    have l_pos : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m l_pos
    have analytic_approx : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have iterated_tower_bounds_2 : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
    · by_cases hq : K ≤ m / L
      · have := h1 (m / L) hq
        rw [hm] at this
        exact absurd hneg (not_lt.2 this)
      · have hlt : m / L + 1 ≤ K := by omega
        have h3 : L * (m / L + 1) ≤ L * K := Nat.mul_le_mul_left L hlt
        rw [mul_add_one] at h3
        exact absurd hneg (not_lt.2 (h m (Nat.zero_le _) (by omega)))
    · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
      rw [mul_add_one] at h3
      exact absurd hq' (not_lt.2 (h _ (Nat.zero_le _) (by omega)))
  · refine ⟨_, h_all_nonneg_computable.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [all_nonneg_in_range_iff, Filter.eventually_atTop]
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := fun r (hr : r < double_factorial_bound_height_and_lattice_definitions a.length) =>
      sign_pattern_dichotomy hD hl hP hr
    set L := double_factorial_bound_height_and_lattice_definitions a.length
    set K := N a.length (max_nat_abs_bound a init)
    set K' := N' a.length (max_nat_abs_bound a init)
    have l_pos : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m minpoly_nat_degree_ne_zero => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m l_pos
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le l_pos).2 (by rw [Nat.mul_comm]; exact minpoly_nat_degree_ne_zero)
      rcases nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ hr with h1 | ⟨⟨q, h_q_eval_y_in_k, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L h_q_eval_y_in_k
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, omega1_relation⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m l_pos
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le l_pos).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q l_pos
        exact absurd norm_inv_two_rat_le_one (not_lt.2 (omega1_relation _ (by omega)))

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
