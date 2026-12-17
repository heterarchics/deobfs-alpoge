import Proofs.flat_height_bound_proposal
import Proofs.house_bound_diophantine_approx
import Proofs.minkowski_bound_hypotheses

noncomputable section
namespace bounded_height_framework.Flat
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.house_and_place_bounds (house_le_uniform_bound_flat_one_log_place_bounds place_bounded_by_house weight_le_log_house_bound)
open scoped nonZeroDivisors

namespace flat_condition_a_defined
variable {F : Type} [Field F] [NumberField F]

theorem infinite_place_sub_triangle_ineq (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem infinite_place_add_triangle_ineq (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem infinite_place_nat_mul_homogeneous (w : InfinitePlace F) (n : ℕ) (x : F) : w ((n : F) * x) = n * w x := by
  rw [map_mul, InfinitePlace.map_natCast]

theorem house_le_exp_weight (x : 𝓞 F) : house (x : F) ≤ Real.exp (log_house x) := by
  unfold log_house
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem infinite_place_bound_by_mahler_measure (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (log_house x) :=
  (place_bounded_by_house w _).trans (house_le_exp_weight x)

theorem norm_bounded_by_house_pow_dim (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem no_two_small_values_distinct_indices (w : InfinitePlace F) (a b : F) (θ : ℝ)
    (hb : Real.exp (θ - 5) ≤ 8 * finrank ℚ F * w b) {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (b₁ : (finrank ℚ F : ℝ) * w (a + j₁ * b) < Real.exp (θ - 9))
    (b₂ : (finrank ℚ F : ℝ) * w (a + j₂ * b) < Real.exp (θ - 9)) : False := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨k, rfl⟩ : ∃ k, j₂ = j₁ + (k + 1) := ⟨j₂ - j₁ - 1, by omega⟩
  have e : ((k + 1 : ℕ) : F) * b = (a + ((j₁ + (k + 1) : ℕ) : F) * b) - (a + (j₁ : F) * b) := by
    push_cast; ring
  have h1 : ((k + 1 : ℕ) : ℝ) * w b ≤ w (a + ((j₁ + (k + 1) : ℕ) : F) * b) + w (a + (j₁ : F) * b) := by
    rw [← infinite_place_nat_mul_homogeneous, e]; exact infinite_place_sub_triangle_ineq w _ _
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have corollary_Q : 0 ≤ w b := apply_nonneg w b
  have hwb : w b ≤ w (a + ((j₁ + (k + 1) : ℕ) : F) * b) + w (a + (j₁ : F) * b) := by nlinarith
  have he : Real.exp (θ - 5) = Real.exp 4 * Real.exp (θ - 9) := by
    rw [← Real.exp_add]; ring_nf
  have pow_k_eq_16 : (16 : ℝ) < Real.exp 4 := by
    have h_exp_lower_bound_2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have eval_one_plus_three_sum_twelve : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h_exp_lower_bound_2 4
    rw [eval_one_plus_three_sum_twelve]; norm_num at hp; linarith
  have hE : 0 < Real.exp (θ - 9) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left hwb (by linarith : (0 : ℝ) ≤ finrank ℚ F)]

theorem unique_small_value_index_bounded (w : InfinitePlace F) (a b : F) (θ : ℝ) (hab : Real.exp (θ - 5) ≤ max (w a) (w b))
    {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 4 * finrank ℚ F)
    (b₁ : (finrank ℚ F : ℝ) * w (a + j₁ * b) < Real.exp (θ - 9))
    (b₂ : (finrank ℚ F : ℝ) * w (a + j₂ * b) < Real.exp (θ - 9)) : j₁ = j₂ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have corollary_Q : 0 ≤ w b := apply_nonneg w b
  have hE : 0 < Real.exp (θ - 9) := Real.exp_pos _
  have h_exp_bound_13 : Real.exp (θ - 9) ≤ Real.exp (θ - 5) / 2 := by
    have he : Real.exp (θ - 5) = Real.exp 4 * Real.exp (θ - 9) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : (2 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    rw [he]; nlinarith
  rcases lt_or_ge (8 * finrank ℚ F * w b) (w a) with h_j_bound_5 | h_det_norm_lower_bound
  ·
    exfalso
    have hmax : max (w a) (w b) = w a := max_eq_left (by nlinarith)
    rw [hmax] at hab
    have hj : ((j₁ : ℕ) : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast h₁
    have e : a = (a + (j₁ : F) * b) - (j₁ : F) * b := by ring
    have h1 : w a ≤ w (a + (j₁ : F) * b) + j₁ * w b := by
      rw [← infinite_place_nat_mul_homogeneous]; conv_lhs => rw [e]
      exact infinite_place_sub_triangle_ineq w _ _
    have h2 : (j₁ : ℝ) * w b ≤ w a / 2 := by nlinarith
    have h3 : w a / 2 ≤ w (a + (j₁ : F) * b) := by linarith
    have h4 : w (a + (j₁ : F) * b) ≤ finrank ℚ F * w (a + (j₁ : F) * b) :=
      le_mul_of_one_le_left (apply_nonneg _ _) hd
    linarith
  · have hb : Real.exp (θ - 5) ≤ 8 * finrank ℚ F * w b :=
      hab.trans (max_le h_det_norm_lower_bound (le_mul_of_one_le_left corollary_Q (by linarith)))
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (no_two_small_values_distinct_indices w a b θ hb h b₁ b₂).elim
    · exact h
    · exact (no_two_small_values_distinct_indices w a b θ hb h b₂ b₁).elim

theorem card_infinite_places_le_degree : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank F
  omega

theorem exists_good_tuple (a b : F) (θ : ℝ) (hab : ∀ w : InfinitePlace F, Real.exp (θ - 5) ≤ max (w a) (w b)) :
    ∃ j : ℕ, j ≤ 4 * finrank ℚ F ∧ ∀ w : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * w (a + j * b) := by
  by_contra h
  push_neg at h
  have h' : ∀ i : Fin (4 * finrank ℚ F + 1), ∃ w : InfinitePlace F,
      (finrank ℚ F : ℝ) * w (a + ((i : ℕ) : F) * b) < Real.exp (θ - 9) :=
    fun i => h i (Nat.lt_succ_iff.1 i.2)
  choose f hf using h'
  have hc : Fintype.card (InfinitePlace F) < Fintype.card (Fin (4 * finrank ℚ F + 1)) := by
    rw [Fintype.card_fin]; have := card_infinite_places_le_degree (F := F); omega
  obtain ⟨i, i', kernel_nonzero, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have h2 := hf i'
  rw [← heq] at h2
  exact kernel_nonzero (Fin.ext (unique_small_value_index_bounded (f i) a b θ (hab (f i)) (Nat.lt_succ_iff.1 i.2) (hf i) h2))

theorem exists_element_with_two_sided_place_bound (hB : bounded_approximation_property_algebraic_number_theory_minkowski) (a b Δ : 𝓞 F) (θ : ℝ) (hΔ : Δ ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (hN : 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ) :
    ∃ x y : 𝓞 F, ∀ w : InfinitePlace F,
      approximation_constant F * Real.exp (log_house Δ + θ / 4) ≤ w ((Δ * (x * a + y * b) : 𝓞 F) : F) ∧
      w ((Δ * (x * a + y * b) : 𝓞 F) : F) ≤ 3 * approximation_constant F * Real.exp (log_house Δ + θ / 4) := by
  have h_span_ne_bot_4 : Ideal.span ({a, b} : Set (𝓞 F)) ≠ ⊥ := by
    intro h
    have ha : a ∈ Ideal.span ({a, b} : Set (𝓞 F)) := Ideal.subset_span (by simp)
    have hb : b ∈ Ideal.span ({a, b} : Set (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at ha hb
    rcases hab with h' | h'
    · exact h' ha
    · exact h' hb
  have h_card_bound_14 : Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨by rw [Ideal.span_singleton_eq_bot]; exact hΔ, h_span_ne_bot_4⟩
  have hI0 : ((Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    intro h
    exact h_card_bound_14 (FractionalIdeal.coeIdeal_eq_zero.1 h)
  have h_bound_sq : ((Algebra.norm ℤ Δ).natAbs : ℝ) ≤ Real.exp (log_house Δ) ^ finrank ℚ F := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (norm_bounded_by_house_pow_dim Δ).trans (pow_le_pow_left₀ (house_nonneg _) (house_le_exp_weight Δ) _)
  have hab' : ((Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))) : ℕ) : ℝ) ≤ Real.exp (θ / 4) ^ finrank ℚ F := by
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · rw [← Real.exp_nat_mul]
      exact (Real.log_le_iff_le_exp hpos).1 (by linarith)
  have key : ((Algebra.norm ℤ Δ).natAbs : ℝ) * ((Ideal.absNorm (Ideal.span ({a, b} : Set (𝓞 F))) : ℕ) : ℝ) ≤
      Real.exp (log_house Δ + θ / 4) ^ finrank ℚ F := by
    rw [Real.exp_add, mul_pow]
    exact mul_le_mul h_bound_sq hab' (Nat.cast_nonneg _) (by positivity)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {Δ} * Ideal.span ({a, b} : Set (𝓞 F)) : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (log_house Δ + θ / 4) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, map_mul,
      Ideal.absNorm_span_singleton]
    exact_mod_cast key
  obtain ⟨u, h_u, hu⟩ := hB F _ (fun _ => Real.exp (log_house Δ + θ / 4)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_u
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hMI
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 hz
  exact ⟨x, y, hu⟩

end flat_condition_a_defined

open flat_condition_a_defined in
theorem infinite_place_structure_instance : flat_condition_a_defined := by
  intro hB hR F _ _ a b Δ θ hΔ ha hb h_witness_97 hθ hab hN
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hC := quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F
  have l_pos : 0 ≤ log_house Δ := height_bound_monomial_system.height_nonneg_number_field_approximation_and_witt_vectors_2 Δ
  have h_siegel_exists : 0 ≤ θ := by linarith
  have h_mu_prop : 2 * (finrank ℚ F : ℝ) ≤ approximation_constant F := by
    have h1 : (1 : ℝ) ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hC.1
    unfold approximation_constant; nlinarith
  have hK : 3 * approximation_constant F * Real.exp (log_house Δ) ≤ Real.exp (θ / 32) := by
    have h3 : 0 < 3 * approximation_constant F := by linarith
    calc 3 * approximation_constant F * Real.exp (log_house Δ) = Real.exp (Real.log (3 * approximation_constant F) + log_house Δ) := by
          rw [Real.exp_add, Real.exp_log h3]
      _ ≤ Real.exp (θ / 32) := Real.exp_le_exp.2 (by linarith)
  have h_cast_ne_zero : (1 : ℝ) ≤ Real.exp (log_house Δ) := Real.one_le_exp l_pos
  have d_le_e : (finrank ℚ F : ℝ) ≤ Real.exp (θ / 32) / 6 := by nlinarith
  have h_mul_eq_one : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have := hab w
    simp [h.1, h.2] at this <;> linarith [Real.exp_pos (θ - 5)]
  obtain ⟨x, y, hM⟩ := exists_element_with_two_sided_place_bound hB a b Δ θ hΔ h_mul_eq_one hN
  obtain ⟨j, hj, cone_satisfaction⟩ := exists_good_tuple (a : F) (b : F) θ hab
  obtain ⟨M, h_def_9⟩ : ∃ M : 𝓞 F, M = Δ * (x * a + y * b) := ⟨_, rfl⟩
  rw [← h_def_9] at hM
  have m_upper_bound : ∀ w : InfinitePlace F, w (M : F) ≤ Real.exp (θ / 32) * Real.exp (θ / 4) := by
    intro w
    refine (hM w).2.trans ?_
    have e : 3 * approximation_constant F * Real.exp (log_house Δ + θ / 4) = 3 * approximation_constant F * Real.exp (log_house Δ) * Real.exp (θ / 4) := by
      rw [Real.exp_add]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
  have omega1_relation : M ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro h0
    have h1 := (hM w).1
    rw [h0] at h1
    have h2 : 0 < approximation_constant F * Real.exp (log_house Δ + θ / 4) := mul_pos (by linarith) (Real.exp_pos _)
    simp at h1
    linarith
  refine ⟨j, M, hj, omega1_relation, Dvd.intro _ h_def_9.symm, ?_, ?_, ?_⟩
  · have h1 : log_house M ≤ Real.log (Real.exp (θ / 32) * Real.exp (θ / 4)) :=
      weight_le_log_house_bound M (by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith))
        (house_le_uniform_bound_flat_one_log_place_bounds _ (by positivity) m_upper_bound)
    rw [← Real.exp_add, Real.log_exp] at h1
    linarith
  · intro w
    have := cone_satisfaction w
    push_cast
    exact this
  · intro N h_scaled_bound_6
    have hT : ∀ z : ℝ, z ≤ 3 * θ + -(θ / 2) → Real.exp z ≤ N * Real.exp (-(θ / 2)) := fun z hz =>
      calc Real.exp z ≤ Real.exp (3 * θ + -(θ / 2)) := Real.exp_le_exp.2 hz
        _ = Real.exp (3 * θ) * Real.exp (-(θ / 2)) := Real.exp_add _ _
        _ ≤ N * Real.exp (-(θ / 2)) := mul_le_mul_of_nonneg_right h_scaled_bound_6 (Real.exp_pos _).le
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have analytic_approx : (1 : ℝ) ≤ N * Real.exp (-(θ / 2)) := by
      have := hT 0 (by linarith); rwa [Real.exp_zero] at this
    have h_log_abs_norm : Real.log (N * Real.exp (-(θ / 2))) = Real.log N - θ / 2 := by
      have h_intro_48 : (0 : ℝ) < N := by nlinarith [Real.exp_pos (-(θ / 2))]
      rw [Real.log_mul h_intro_48.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    obtain ⟨g, hg⟩ : ∃ g : 𝓞 F, g = a + j * b := ⟨_, rfl⟩
    rw [← hg]
    have h_approx_bound_14 : ∀ w : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * w (g : F) := by
      intro w; have := cone_satisfaction w; rw [hg]; push_cast; exact this
    have hg0 : g ≠ 0 := by
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      intro h0
      have := h_approx_bound_14 w
      rw [h0] at this
      simp at this
      linarith [Real.exp_pos (θ - 9)]
    have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp θ := fun w =>
      (infinite_place_bound_by_mahler_measure w a).trans (Real.exp_le_exp.2 ha)
    have hwb : ∀ w : InfinitePlace F, w (b : F) ≤ Real.exp θ := fun w =>
      (infinite_place_bound_by_mahler_measure w b).trans (Real.exp_le_exp.2 hb)
    have h_fourth_component_7 : ∀ w : InfinitePlace F, w (g : F) ≤ 5 * finrank ℚ F * Real.exp θ := by
      intro w
      rw [hg]
      push_cast
      have h1 := infinite_place_add_triangle_ineq w (a : F) ((j : F) * b)
      rw [infinite_place_nat_mul_homogeneous] at h1
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      nlinarith [hwa w, hwb w, apply_nonneg w (b : F), Real.exp_pos θ]
    obtain ⟨c₀, hc₀⟩ := hR F ((N : 𝓞 F) * Δ * (y - x * j)) (Δ * g) (mul_ne_zero hΔ hg0)
    obtain ⟨t, ht⟩ : ∃ t : 𝓞 F, t = (N : 𝓞 F) * Δ * (y - x * j) - c₀ * (Δ * g) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : 𝓞 F, s = Δ * ((N : 𝓞 F) * x + c₀ * b) := ⟨_, rfl⟩
    rw [← ht] at hc₀
    have fiber_product_construction : (N : 𝓞 F) * M = s * g + t * b := by rw [hs, ht, h_def_9, hg]; ring
    have h_const_apply : ∀ w : InfinitePlace F, w (t : F) ≤ Real.exp (θ / 32) ^ 2 * Real.exp θ := by
      intro w
      have h1 := hc₀ w
      have h2 : w ((Δ * g : 𝓞 F) : F) = w (Δ : F) * w (g : F) := by push_cast; exact map_mul w _ _
      rw [h2] at h1
      have hP : approximation_constant F * Real.exp (log_house Δ) ≤ Real.exp (θ / 32) / 3 := by linarith
      have h_delta_exp_bound : w (Δ : F) ≤ Real.exp (log_house Δ) := infinite_place_bound_by_mahler_measure w Δ
      have hg' := h_fourth_component_7 w
      have hμ0 : 0 ≤ approximation_constant F := by linarith
      calc w (t : F) ≤ approximation_constant F * (w (Δ : F) * w (g : F)) := h1
        _ ≤ approximation_constant F * (Real.exp (log_house Δ) * (5 * finrank ℚ F * Real.exp θ)) := by
            gcongr
        _ = (approximation_constant F * Real.exp (log_house Δ)) * (5 * finrank ℚ F) * Real.exp θ := by ring
        _ ≤ (Real.exp (θ / 32) / 3) * (5 * (Real.exp (θ / 32) / 6)) * Real.exp θ := by
            gcongr
        _ ≤ Real.exp (θ / 32) ^ 2 * Real.exp θ := by nlinarith [Real.exp_pos θ, sq_nonneg (Real.exp (θ / 32))]
    have implies_euclidean_plane : Real.exp (θ / 32) ^ 2 * Real.exp θ = Real.exp (θ / 16 + θ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have htT : ∀ w : InfinitePlace F, w (t : F) ≤ N * Real.exp (-(θ / 2)) := fun w =>
      (h_const_apply w).trans (by rw [implies_euclidean_plane]; exact hT _ (by linarith))
    have e : ((s : 𝓞 F) : F) * (g : F) = (N : F) * (M : F) - (t : F) * (b : F) := by
      have := congrArg (fun z : 𝓞 F => (z : F)) fiber_product_construction
      push_cast at this
      linear_combination -this
    have theta_series_eq : ∀ w : InfinitePlace F, w (s : F) ≤ N * Real.exp (-(θ / 2)) := by
      intro w
      obtain ⟨X, hX⟩ : ∃ X : ℝ,
          X = (N : ℝ) * (Real.exp (θ / 32) * Real.exp (θ / 4)) + Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ :=
        ⟨_, rfl⟩
      have hsg : w (s : F) * w (g : F) ≤ X := by
        rw [hX, ← map_mul, e]
        refine (infinite_place_sub_triangle_ineq w _ _).trans ?_
        rw [map_mul, map_mul, InfinitePlace.map_natCast]
        exact add_le_add (mul_le_mul_of_nonneg_left (m_upper_bound w) valuation_bound_submodule_2)
          (mul_le_mul (h_const_apply w) (hwb w) (apply_nonneg _ _) (by positivity))
      have h_log_height_nonneg_4 : 0 ≤ X := by rw [hX]; positivity
      have h2_applied : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hX1 : Real.exp (θ / 32) * Real.exp (θ / 4) * Real.exp (θ / 32) ≤ Real.exp (θ / 2 - 9) / 2 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : Real.exp (θ / 32 + θ / 4 + θ / 32) * Real.exp 1 ≤ Real.exp (θ / 2 - 9) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        nlinarith [Real.exp_pos (θ / 32 + θ / 4 + θ / 32)]
      have hX2 : Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) ≤
          N * Real.exp (θ / 2 - 9) / 2 := by
        have eval_one_neg_three_sum_twelve : Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) =
            Real.exp (3 * θ / 32 + 2 * θ) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [eval_one_neg_three_sum_twelve]
        have h1 : Real.exp (3 * θ / 32 + 2 * θ) * Real.exp 1 ≤ Real.exp (3 * θ) * Real.exp (θ / 2 - 9) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (3 * θ) * Real.exp (θ / 2 - 9) ≤ N * Real.exp (θ / 2 - 9) :=
          mul_le_mul_of_nonneg_right h_scaled_bound_6 (Real.exp_pos _).le
        nlinarith [Real.exp_pos (3 * θ / 32 + 2 * θ)]
      have h_one_le_t_pow : N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) = N * Real.exp (θ / 2 - 9) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      have hXE : X * Real.exp (θ / 32) ≤ N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) := by
        rw [h_one_le_t_pow, hX]
        calc ((N : ℝ) * (Real.exp (θ / 32) * Real.exp (θ / 4)) + Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ) *
              Real.exp (θ / 32)
            = N * (Real.exp (θ / 32) * Real.exp (θ / 4) * Real.exp (θ / 32)) +
                Real.exp (θ / 32) ^ 2 * Real.exp θ * Real.exp θ * Real.exp (θ / 32) := by ring
          _ ≤ N * (Real.exp (θ / 2 - 9) / 2) + N * Real.exp (θ / 2 - 9) / 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hX1 valuation_bound_submodule_2) hX2
          _ = N * Real.exp (θ / 2 - 9) := by ring
      have h_deriv_continuous : X * finrank ℚ F ≤ X * Real.exp (θ / 32) :=
        mul_le_mul_of_nonneg_left (by linarith [d_le_e, Real.exp_pos (θ / 32)]) h_log_height_nonneg_4
      have main_theorem_assembly_3 : 0 < (finrank ℚ F : ℝ) * w (g : F) := lt_of_lt_of_le (Real.exp_pos _) (h_approx_bound_14 w)
      have h_threshold_le_t : N * Real.exp (-(θ / 2)) * Real.exp (θ - 9) ≤ N * Real.exp (-(θ / 2)) * (finrank ℚ F * w (g : F)) :=
        mul_le_mul_of_nonneg_left (h_approx_bound_14 w) (by positivity)
      by_contra hlt
      push_neg at hlt
      have h3 := mul_lt_mul_of_pos_right hlt main_theorem_assembly_3
      have h4 : w (s : F) * w (g : F) * finrank ℚ F ≤ X * finrank ℚ F :=
        mul_le_mul_of_nonneg_right hsg (by linarith)
      have h5 : w (s : F) * ((finrank ℚ F : ℝ) * w (g : F)) = w (s : F) * w (g : F) * finrank ℚ F := by ring
      linarith
    refine ⟨s, t, Dvd.intro _ hs.symm, Dvd.intro ((N : 𝓞 F) * (y - x * j) - c₀ * g) (by rw [ht]; ring), fiber_product_construction, ?_, ?_⟩
    · rw [← h_log_abs_norm]
      exact weight_le_log_house_bound s analytic_approx (house_le_uniform_bound_flat_one_log_place_bounds _ (by linarith) theta_series_eq)
    · rw [← h_log_abs_norm]
      exact weight_le_log_house_bound t analytic_approx (house_le_uniform_bound_flat_one_log_place_bounds _ (by linarith) htT)

end bounded_height_framework.Flat
