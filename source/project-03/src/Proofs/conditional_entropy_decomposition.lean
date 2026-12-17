module
public import Proofs.pushforward_disagreement_bound
public import Proofs.independent_measure_interval_bounds
public import Proofs.neg_mul_log_entropy_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.conditional_expectation_and_entropy_decomposition
open Finset Real entropy_sumset_definitions conditional_entropy_decomposition neg_mul_log_estimates measure_interval_independence
open scoped Classical

variable {Ω α β γ : Type}

def conditional_expectation_def (μ : finitely_supported_weighted_measure Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l) *
    entropy_like_function (μ.measure_of_event (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.measure_of_event (fun ω => lam ω = l))

private theorem measure_nonneg_conditional_expectation_and_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem measure_monotone_conditional_expectation_and_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem measure_congr_conditional_expectation_and_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.measure_of_event E = μ.measure_of_event F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl

private theorem measure_ratio_le_one (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.measure_of_event E / μ.measure_of_event F ∧ μ.measure_of_event E / μ.measure_of_event F ≤ 1 :=
  ⟨div_nonneg (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ E) (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ F), div_le_one_of_le₀ (measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ h) (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ F)⟩

theorem conditional_expectation_nonneg (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ conditional_expectation_def μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _) ?_
  obtain ⟨h0, h1⟩ := measure_ratio_le_one μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (lower_bound_on_unit_interval h0 h1)

theorem measure_decomposition_by_label_conditional_expectation_and_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals B Y = ∑ y ∈ μ.supp.image Y,
      neg_mul_log_def (μ.measure_of_event fun ω => B ω ∧ Y ω = y) (μ.measure_of_event fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  rw [neg_mul_log_pair_sum_decomposition]
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := measure_split_by_event_conditional_entropy_decomposition μ B (fun ω => Y ω = y)
  unfold neg_mul_log_def
  rw [h]

theorem measure_decomposition_with_boolean (μ : finitely_supported_weighted_measure Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (neg_mul_log_def (μ.measure_of_event fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.measure_of_event fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        neg_mul_log_def (μ.measure_of_event fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.measure_of_event fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [measure_decomposition_by_label_conditional_expectation_and_entropy_decomposition]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply measure_congr_conditional_expectation_and_entropy_decomposition; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.measure_of_event E = 0 := by
      intro E hE
      unfold finitely_supported_weighted_measure.measure_of_event
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [neg_mul_log_def]

theorem conditional_expectation_bound_conditional_expectation_and_entropy_decomposition (hL : entropy_axioms) {ε θ : ℝ} (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1)
    (hθ : epsilon_theta_condition ε θ) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.y_determines_x W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.measure_of_event (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.measure_of_event (fun ω => P (lam ω) (Z ω)) * μ.measure_of_event (fun ω => Q (V ω)))
    (h_norm_inequality : ∀ l, 2 * μ.measure_of_event (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.measure_of_event fun ω => lam ω = l)
    (h_n_ne_zero_2 : ∀ k : ℤ, 0 ≤ k → μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => k < Z ω) lam < μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => k < Z ω) W)
    (R a n r : ℕ) (h_main_apply : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.measure_of_event (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.measure_of_event (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.measure_of_event (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    conditional_expectation_def μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (conditional_expectation_def μ Z lam R + μ.measure_of_event (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.measure_of_event (fun ω => (a : ℤ) - R < V ω) with h_w_def
  set transcendence_degree := conditional_expectation_def μ Z lam ((a + n - 1 : ℕ) : ℝ) with term_rkcgvb
  set valuation_bound_condition_height_growth_bounds_2 := conditional_expectation_def μ Z lam R with h_valuation_bound_21
  have hw0 : 0 ≤ w := measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _
  have h_ring : 0 ≤ valuation_bound_condition_height_growth_bounds_2 := conditional_expectation_nonneg μ hμ Z lam _
  have h_siegel_exists : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with h_s_def
  have hs : s.card = n := by simp [h_s_def]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have norm_inv_two_real_le_one : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have h_sum_bound_19 : ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l) = 1 := by
    have h := measure_partition_by_map μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold finitely_supported_weighted_measure.measure_of_event
    simpa using hμ.2
  have bound_monotone_exponent : ∑ k ∈ s, μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => k < Z ω) W ≤ ε / 128 * n * (valuation_bound_condition_height_growth_bounds_2 + w) := by
    calc ∑ k ∈ s, μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (neg_mul_log_def (μ.measure_of_event fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.measure_of_event fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              neg_mul_log_def (μ.measure_of_event fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.measure_of_event fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have det_bound_divisibility : μ.y_determines_x W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' h_omega_ge_half h
            have h' := hW ω hω ω' h_omega_ge_half h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 det_bound_divisibility
          rw [measure_decomposition_with_boolean] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (neg_mul_log_def (μ.measure_of_event fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.measure_of_event fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              neg_mul_log_def (μ.measure_of_event fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.measure_of_event fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.measure_of_event (fun ω => lam ω = l) *
            entropy_like_function (μ.measure_of_event (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.measure_of_event (fun ω => lam ω = l)) +
            μ.measure_of_event (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have h_equiv := independent_measure_interval_sum_bound μ hμ Z V lam hind l R a n r h_main_apply θ hV₁
          have h_dual_bound_2 := independent_measure_interval_sum_bound_dual μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine combined_neg_mul_log_bound hε epsilon_minus_one_mem hθ s n hs _ _ _ _ _ _ w
            (fun k _ => measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _) (fun k _ => measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _)
            (fun k _ => measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _) (fun k _ => measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _) ?_ ?_ hp0
            (measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.measure_of_event (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.measure_of_event (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => measure_congr_conditional_expectation_and_entropy_decomposition μ fun ω => and_assoc.symm
              _ ≤ _ := h_equiv
              _ ≤ _ := mul_le_mul_of_nonneg_right norm_inv_two_real_le_one hp0
          · calc ∑ k ∈ s, μ.measure_of_event (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.measure_of_event (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => measure_congr_conditional_expectation_and_entropy_decomposition μ fun ω => and_assoc.symm
              _ ≤ _ := h_dual_bound_2
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right norm_inv_two_real_le_one hp0
                nlinarith
      _ = ε / 128 * n * (valuation_bound_condition_height_growth_bounds_2 + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h_sum_bound_19, one_mul]
          rfl
  have ideal_restriction_norm_bound : ∀ k ∈ s, transcendence_degree / 2 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => k < Z ω) lam := by
    intro k hk
    have transition_matrix_existence : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have h_length_bound_4 : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (conditional_entropy_sum_bound μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := measure_ratio_le_one μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := measure_ratio_le_one μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact monotone_on_unit_interval h0
        (div_le_div_of_nonneg_right (measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ himp) (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _)) h1
    · intro l
      refine le_trans ?_ (h_norm_inequality l)
      have := measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra phi_vanishes_on_const
  have hcon := not_le.mp phi_vanishes_on_const
  have h_obtain_6 : 0 < transcendence_degree := lt_of_le_of_lt (by positivity) hcon
  have kernel_nonzero : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (transcendence_degree / 2) < μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => k < Z ω) W := by
    intro k hk
    have hl := ideal_restriction_norm_bound k hk
    have transition_matrix_existence : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases h_n_ne_zero_2 k transition_matrix_existence with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty kernel_nonzero hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum bound_monotone_exponent
  have e1 : (n : ℝ) * (ε * (transcendence_degree / 2)) = (n * ε / 2) * transcendence_degree := by ring
  have e2 : ε / 128 * n * (valuation_bound_condition_height_growth_bounds_2 + w) = (n * ε / 2) * ((valuation_bound_condition_height_growth_bounds_2 + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.conditional_expectation_and_entropy_decomposition
