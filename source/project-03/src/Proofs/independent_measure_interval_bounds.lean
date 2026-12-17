module
public import Proofs.entropy_sumset_balance

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_interval_independence
open Finset Real
open scoped Classical

variable {Ω α : Type}

private theorem measure_sum_swap (μ : finitely_supported_weighted_measure Ω) (s : Finset ℤ) (E : ℤ → Ω → Prop) [∀ k ω, Decidable (E k ω)] :
    ∑ k ∈ s, μ.measure_of_event (E k) = ∑ ω ∈ μ.supp, μ.w ω * (#(s.filter fun k => E k ω) : ℝ) := by
  unfold finitely_supported_weighted_measure.measure_of_event
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : E k ω <;> simp [h]

private theorem indicator_measure_factorization (μ : finitely_supported_weighted_measure Ω) (E : Ω → Prop) [DecidablePred E] (c : ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then c else 0) = c * μ.measure_of_event E := by
  unfold finitely_supported_weighted_measure.measure_of_event
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h, mul_comm]

private theorem measure_nonneg_conditional_expectation_and_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem fin_interval_card (a : ℤ) (n : ℕ) : (Finset.Ico a (a + n)).card = n := by
  rw [Int.card_Ico]; omega

private theorem interval_filter_upper_bound (a : ℤ) (n r R : ℕ) (h_main_apply : (R : ℤ) ≤ a) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (k < z ∧ ¬ k < z + v) ∧ P) : ℝ) ≤
      (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ v < -(r : ℤ) then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have h_norm_lower : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have zero_in_ball_3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => k < z ∧ ¬ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => k < z ∧ ¬ k < z + v)
    rw [fin_interval_card] at this
    exact_mod_cast this
  by_cases hz : (R : ℝ) < (z : ℝ)
  swap
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    have : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h
      simp only [Finset.mem_Ico] at hk
      omega
    rw [this, ite_eq_right (fun h => hz h.1), ite_eq_right hz]
    simp
  by_cases boolean_component_weight : v < -(r : ℤ)
  · rw [ite_eq_left ⟨hz, boolean_component_weight⟩, ite_eq_left hz]
    linarith
  · have hsub : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) ⊆ Finset.Ico (z - r) z := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      omega
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Ico] at h1
    have h2 : (z - (z - r)).toNat = r := by omega
    rw [h2] at h1
    rw [ite_eq_right (fun h => boolean_component_weight h.2), ite_eq_left hz, zero_add]
    exact_mod_cast h1

private theorem interval_filter_lower_bound (a : ℤ) (n r R : ℕ) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (¬ k < z ∧ k < z + v) ∧ P) : ℝ) ≤
      (if P ∧ a - R < v then (n : ℝ) else 0) +
        (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ (r : ℤ) < v then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have h_norm_lower : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have zero_in_ball_3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => ¬ k < z ∧ k < z + v)
    rw [fin_interval_card] at this
    exact_mod_cast this
  have hi1 : (0 : ℝ) ≤ if a - R < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have norm_inv_two_i_complex_le_one : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have map_inv_three : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) then (r : ℝ) else 0 := by split_ifs <;> linarith
  by_cases hz : (R : ℝ) < (z : ℝ)
  · by_cases boolean_component_weight : (r : ℤ) < v
    · rw [ite_eq_left (show (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v from ⟨hz, boolean_component_weight⟩)]
      linarith
    · have hsub : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) ⊆ Finset.Ico z (z + r) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        omega
      have h1 := Finset.card_le_card hsub
      rw [Int.card_Ico] at h1
      have h2 : (z + r - z).toNat = r := by omega
      rw [h2] at h1
      have h3 : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ r := by
        exact_mod_cast h1
      rw [ite_eq_left hz]
      linarith
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    by_cases boolean_component_weight : a - R < v
    · rw [ite_eq_left boolean_component_weight]
      linarith
    · have : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) = ∅ := by
        apply Finset.filter_false_of_mem
        intro k hk h
        simp only [Finset.mem_Ico] at hk
        omega
      rw [this]
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith

theorem independent_measure_interval_sum_bound (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.measure_of_event (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.measure_of_event (fun ω => P (lam ω) (Z ω)) * μ.measure_of_event (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (h_main_apply : R ≤ a) (θ : ℝ) (hV₁ : μ.measure_of_event (fun ω => V ω < -(r : ℤ)) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.measure_of_event (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) ≤
      (n * θ + r) * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  have h_r_le_a_prime : (R : ℤ) ≤ (a : ℤ) := by exact_mod_cast h_main_apply
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.measure_of_event (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        measure_sum_swap μ _ (fun k ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ) then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (interval_filter_upper_bound (a : ℤ) n r R h_r_le_a_prime (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.measure_of_event (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) +
          r * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [indicator_measure_factorization μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)),
          indicator_measure_factorization μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.measure_of_event (fun ω => V ω < -(r : ℤ))) +
          r * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
    _ ≤ n * (μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = (n * θ + r) * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by ring

theorem independent_measure_interval_sum_bound_dual (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.measure_of_event (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.measure_of_event (fun ω => P (lam ω) (Z ω)) * μ.measure_of_event (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (θ : ℝ) (hV₂ : μ.measure_of_event (fun ω => (r : ℤ) < V ω) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.measure_of_event (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) ≤
      n * (μ.measure_of_event (fun ω => lam ω = l) * μ.measure_of_event (fun ω => (a : ℤ) - R < V ω)) +
        (n * θ + r) * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.measure_of_event (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        measure_sum_swap μ _ (fun k ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if lam ω = l ∧ (a : ℤ) - R < V ω then (n : ℝ) else 0) +
            (if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (interval_filter_lower_bound (a : ℤ) n r R (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.measure_of_event (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω) +
          n * μ.measure_of_event (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
          r * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [indicator_measure_factorization μ (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω),
          indicator_measure_factorization μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω),
          indicator_measure_factorization μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.measure_of_event (fun ω => lam ω = l) * μ.measure_of_event (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.measure_of_event (fun ω => (r : ℤ) < V ω)) +
          r * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' _ => l' = l) (fun v => (a : ℤ) - R < v),
          hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
    _ ≤ n * (μ.measure_of_event (fun ω => lam ω = l) * μ.measure_of_event (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = _ := by ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_interval_independence
