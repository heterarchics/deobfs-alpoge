module
public import Proofs.entropy_measure_bound
public import Proofs.measure_concentration_bounds
public import Proofs.measure_card_bound
public import Proofs.interval_filter_card

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.concentration_inequality
open Finset Real entropy_sumset_definitions
open scoped Classical

private lemma measure_mono_entropy_measure_bound {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma measure_nonneg_entropy_measure_bound {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem concentration_inequality_main (f_is_additive : entropy_axioms) (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : finitely_supported_weighted_measure Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.is_probability_measure_entropy_mutual_information_fundamentals →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.measure_of_event (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.measure_of_event (fun ω => A (c ω) (Z ω)) * μ.measure_of_event (fun ω => B (V ω))) →
    μ.y_determines_x W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.measure_of_event (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.measure_of_event (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.measure_of_event (fun ω => c ω = l) *
        entropy_like_function (μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l)) +
        μ.measure_of_event (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, h_log_bound, hW⟩ := entropy_decomposition_bounds.greedy_marginal_existence ε hε epsilon_minus_one_mem
  refine ⟨θ, hθ, h_log_bound, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind det_bound_divisibility r R hR hrR hneg h_intro_eta η hη
  have hw' := hμ.1
  have h_size_bound_5 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have h_s_c_ne_zero : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := measure_concentration_and_tail_bounds.half_shift_integer_ineq (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.measure_of_event (fun ω => (R : ℤ) < V ω) with h_w_def
  have hw0 : 0 ≤ w := measure_nonneg_entropy_measure_bound μ hμ _
  have wt_eq_prod_formula : w ≤ θ := (measure_concentration_and_tail_bounds.measure_monotone_event μ hw' fun ω _ h => by omega).trans h_intro_eta
  have hM : ∀ l, 0 ≤ μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l) ∧
      μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) (measure_nonneg_entropy_measure_bound μ hμ _), div_le_one_of_le₀ ?_ (measure_nonneg_entropy_measure_bound μ hμ _)⟩
    exact measure_mono_entropy_measure_bound μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (entropy_like_function (μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 wt_eq_prod_formula hη
  choose t q height_of_finite_family_nonneg height_eq_one_when_in_ring zero_character_bounded_denominator integral_valued_implies_bounded_denominator hbound using hex
  have step : ∀ j ∈ range R, μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => entropy_measure_bound.entropy_bound_with_parameters f_is_additive μ Z V c W hμ det_bound_divisibility _ t q height_of_finite_family_nonneg height_eq_one_when_in_ring zero_character_bounded_denominator integral_valued_implies_bounded_denominator
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have h_log_sum_bound_4 : ∑ l ∈ μ.supp.image c, μ.measure_of_event (fun ω => c ω = l) = 1 := by
    have := conditional_entropy_decomposition.measure_partition_by_map μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold finitely_supported_weighted_measure.measure_of_event
    simpa using hμ.2
  have affine_transform : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.measure_of_event fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.measure_of_event fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.measure_of_event fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.measure_of_event fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.measure_of_event (fun ω => c ω = l) * (3 * ε / 256 * (entropy_like_function
        (μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.measure_of_event (fun ω => c ω = l) with hm
    set A := μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with set_a_def
    set P := A / m with h_p_def_2
    have hm0 : 0 ≤ m := measure_nonneg_entropy_measure_bound μ hμ _
    have h_poly_coeff_nonneg : 0 ≤ A := measure_nonneg_entropy_measure_bound μ hμ _
    have h_key_result : A ≤ m := measure_mono_entropy_measure_bound μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_key_result) h_poly_coeff_nonneg
      · rw [h_p_def_2]; field_simp
    have ceiling_quotient_formula : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (height_of_finite_family_nonneg l).le (height_eq_one_when_in_ring l).le]
    have degree_formula_local_embedding_approximation : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [height_eq_one_when_in_ring l] : 0 ≤ 1 - t l) (by linarith [height_of_finite_family_nonneg l])]
    have unit_shift_lemma : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (zero_character_bounded_denominator l).le (integral_valued_implies_bounded_denominator l).le]
    have pair_four_eq_neg_2 : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [integral_valued_implies_bounded_denominator l] : 0 ≤ 1 - q l) (by linarith [zero_character_bounded_denominator l])]
    have Sc : ∑ j ∈ range R, (μ.measure_of_event fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.measure_of_event fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => measure_mono_entropy_measure_bound μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (h_s_c_ne_zero _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have implies_euclidean_plane : (μ.measure_of_event fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg h_poly_coeff_nonneg
    have weight_decomp_proximity : (μ.measure_of_event fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left h_intro_eta h_poly_coeff_nonneg
    have valuation_integrality_spectral_2 : (μ.measure_of_event fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have h_sum_measure_bound := sum_measure_cardinality.sum_measure_bound_by_card μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (sub_3.card_interval_filter_le_r R r (2 * R) (Z ω)))
    have h_count := sum_measure_cardinality.sum_measure_bound_by_card μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (sub_3.card_interval_filter_le_r R r (2 * R) (Z ω + r)))
    have spectral_height_and_semilinear_maps : ∑ j ∈ range R, (μ.measure_of_event fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.measure_of_event fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.measure_of_event fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.measure_of_event (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => measure_concentration_and_tail_bounds.measure_subadditive μ hw' fun ω _ h => by
          have h1 := (h_s_c_ne_zero _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((h_s_c_ne_zero _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_poly_coeff_nonneg
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left implies_euclidean_plane (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have index_type_sum_product : ∑ j ∈ range R, (μ.measure_of_event fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.measure_of_event fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.measure_of_event fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.measure_of_event (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.measure_of_event (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (measure_concentration_and_tail_bounds.measure_subadditive μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (measure_concentration_and_tail_bounds.measure_subadditive μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((h_s_c_ne_zero _ _).mpr h')
        have h2 := (h_s_c_ne_zero _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, valuation_integrality_spectral_2]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_poly_coeff_nonneg
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left weight_decomp_proximity (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← set_a_def, ← hm, ← h_p_def_2] at hb
    have f1 := mul_le_mul_of_nonneg_right spectral_height_and_semilinear_maps ceiling_quotient_formula
    have parametric_hypotheses_imply_cardinality_bound := mul_le_mul_of_nonneg_right Sc unit_shift_lemma
    have pair_four_eq_and := mul_le_mul_of_nonneg_right index_type_sum_product pair_four_eq_neg_2
    rw [hA] at f1 parametric_hypotheses_imply_cardinality_bound pair_four_eq_and
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (entropy_like_function P + w) + η)) =
        R * m * (3 * ε / 256 * (entropy_like_function P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.measure_of_event (fun ω => c ω = l) * (3 * ε / 256 * (entropy_like_function
        (μ.measure_of_event (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.measure_of_event (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum affine_transform
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_log_sum_bound_4, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.concentration_inequality
