module

public import Proofs.galois_triple_sum

@[expose] public section

noncomputable section

open MeasureTheory

namespace spectral_character_approximation.log_integral_indicator_bounds.exponential_threshold_sequence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem interval_is_Ioc (E : main_structure_spectral_character_approximation L) (j : ℕ) :
    E.union_of_sets_for_block j = Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) := by
  have hmono : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ E.g.beta_pos_x.le
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) E.g.h_eta_pos_4.le
  have h := hmono.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have hN : 1 ≤ E.N₁ := le_trans (by norm_num) E.h_n1_lower_bound
  have e1 : E.exponential_threshold_diophantine_approximation_main_10 j = E.g.β * Real.exp (((j * E.N₁ : ℕ) : ℝ) * E.g.η) := by
    simp only [main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10]; push_cast; ring_nf
  have e2 : E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one =
      E.g.β * Real.exp ((((j + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) := by
    have hle : 1 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
    simp only [main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10, main_structure_spectral_character_approximation.eta_times_n1_minus_one]
    rw [Nat.cast_sub hle, mul_assoc, ← Real.exp_add]
    push_cast; ring_nf
  rw [e2, e1]
  refine Eq.trans ?_ h
  ext μ
  simp [main_structure_spectral_character_approximation.union_of_sets_for_block, main_structure_spectral_character_approximation.index_block, additive_combinatorics_sieve.Parameters.pairing_map, Finset.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Order.succ_eq_add_one, and_assoc, and_left_comm]

theorem sequence_positive (E : main_structure_spectral_character_approximation L) (j : ℕ) : 0 < E.exponential_threshold_diophantine_approximation_main_10 j := by
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10; exact mul_pos E.g.beta_pos_x (Real.exp_pos _)

theorem sequence_zero_eq_beta (E : main_structure_spectral_character_approximation L) : E.exponential_threshold_diophantine_approximation_main_10 0 = E.g.β := by
  simp [main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10]

theorem sequence_recurrence (E : main_structure_spectral_character_approximation L) (j : ℕ) :
    E.exponential_threshold_diophantine_approximation_main_10 (j + 1) = E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η := by
  simp only [main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10, main_structure_spectral_character_approximation.eta_times_n1_minus_one, mul_assoc, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

theorem sequence_strictly_increasing (E : main_structure_spectral_character_approximation L) {i i' : ℕ} (h : i < i') : E.exponential_threshold_diophantine_approximation_main_10 i < E.exponential_threshold_diophantine_approximation_main_10 i' := by
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
  apply mul_lt_mul_of_pos_left _ E.g.beta_pos_x
  apply Real.exp_lt_exp.2
  have hN : (0 : ℝ) < E.N₁ := by have := E.h_n1_lower_bound; positivity
  have hi : (i : ℝ) < i' := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right hi (mul_pos hN E.g.h_eta_pos_4)
  nlinarith

theorem sequence_monotone_exponential_threshold_sequence (E : main_structure_spectral_character_approximation L) {i i' : ℕ} (h : i ≤ i') : E.exponential_threshold_diophantine_approximation_main_10 i ≤ E.exponential_threshold_diophantine_approximation_main_10 i' := by
  rcases h.lt_or_eq with h | h
  · exact (sequence_strictly_increasing E h).le
  · rw [h]

theorem sequence_periodic_scaling_exponential_threshold_sequence (E : main_structure_spectral_character_approximation L) (j k : ℕ) :
    E.exponential_threshold_diophantine_approximation_main_10 (j + k * E.m₁) = (E.P : ℝ) ^ k * E.exponential_threshold_diophantine_approximation_main_10 j := by
  have hP : (0 : ℝ) < E.P := by exact_mod_cast E.p.1.P.prop.pos
  have hm := E.eta_decay_rate
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
  have e : ((j + k * E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + k * Real.log E.P := by
    push_cast
    rw [show ((E.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) from rfl, ← hm]; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]; ring

theorem exp_minus_one_le_x_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h hx.le
  nlinarith

theorem telescoping_sum_identity_exponential_threshold_sequence (E : main_structure_spectral_character_approximation L) (M : ℕ) :
    (Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η - 1) * ∑ j ∈ Finset.range M, E.exponential_threshold_diophantine_approximation_main_10 j = E.exponential_threshold_diophantine_approximation_main_10 M - E.g.β := by
  induction M with
  | zero => simp [main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10]
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, sequence_recurrence E M]; ring

theorem filter_card_bound_exponential_threshold_sequence {A B : ℕ → ℝ} (hAB : ∀ i i', i < i' → B i' < A i) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (s : Finset ℝ) (M : ℕ) :
    ((Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j))).card ≤ s.card := by
  classical
  have hsub : (Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j)) ⊆
      s.biUnion (fun v => (Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))) := by
    intro j hj
    obtain ⟨h_j_invariant, v, boolean_component_weight, h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨v, boolean_component_weight, Finset.mem_filter.2 ⟨h_j_invariant, h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ v ∈ s, ((Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))).card
      ≤ ∑ _v ∈ s, 1 := Finset.sum_le_sum fun v _ => by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        by_contra kernel_nonzero_2
        rcases lt_or_gt_of_ne kernel_nonzero_2 with h | h
        · have := hAB _ _ (hφ h); linarith
        · have := hAB _ _ (hφ h); linarith
    _ = s.card := by simp

theorem log_ratio_inequality (E : main_structure_spectral_character_approximation L) {a₀ : ℝ} (ha : 0 < a₀) {i i' : ℕ} (hii : i < i') :
    Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 i') < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one)) := by
  have ideal_restriction_norm_bound := sequence_positive E
  have h_exp_log_j : 1 < Real.exp E.eta_times_n1_minus_one := by
    have : 0 < E.eta_times_n1_minus_one := by
      unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one
      have := E.h_n1_lower_bound
      have h2 : (1 : ℝ) < E.N₁ := by exact_mod_cast this
      exact mul_pos (by linarith) E.g.h_eta_pos_4
    linarith [Real.add_one_le_exp E.eta_times_n1_minus_one]
  have h1 : E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one < E.exponential_threshold_diophantine_approximation_main_10 i' := by
    have h2 : E.exponential_threshold_diophantine_approximation_main_10 (i + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 i' := sequence_monotone_exponential_threshold_sequence E hii
    have h3 : 1 < Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η, E.g.h_eta_pos_4]
    have h4 : 0 < E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one := mul_pos (ideal_restriction_norm_bound i) (Real.exp_pos _)
    rw [sequence_recurrence] at h2
    have := mul_lt_mul_of_pos_left h3 h4
    linarith
  apply Real.log_lt_log (div_pos ha (ideal_restriction_norm_bound i'))
  rw [div_lt_div_iff₀ (ideal_restriction_norm_bound i') (mul_pos (ideal_restriction_norm_bound i) (Real.exp_pos _))]
  exact mul_lt_mul_of_pos_left h1 ha

theorem crt_collision_bound (E : main_structure_spectral_character_approximation L) {a₀ : ℝ} (ha : 0 < a₀) (s s' : Finset ℝ) (d M : ℕ) :
    ((Finset.range M).filter (fun j => ¬((∀ v ∈ s, v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨
        Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v) ∧ (∀ v ∈ s', v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 (j + d) *
        Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 (j + d)) < v)))).card ≤ s.card + s'.card := by
  classical
  have hAB := fun i i' (h : i < i') => log_ratio_inequality E ha h
  have c1 := filter_card_bound_exponential_threshold_sequence (A := fun i => Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one)))
    (B := fun i => Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 i)) hAB id strictMono_id s M
  have c2 := filter_card_bound_exponential_threshold_sequence (A := fun i => Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one)))
    (B := fun i => Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 i)) hAB (fun j => j + d) (fun a b h => Nat.add_lt_add_right h _) s' M
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  intro j hj
  obtain ⟨h_j_invariant, hn⟩ := Finset.mem_filter.1 hj
  rcases not_and_or.1 hn with h | h
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, boolean_component_weight, h1, h2⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h_j_invariant, v, boolean_component_weight, h1, h2⟩)
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, boolean_component_weight, h1, h2⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h_j_invariant, v, boolean_component_weight, h1, h2⟩)

end spectral_character_approximation.log_integral_indicator_bounds.exponential_threshold_sequence
