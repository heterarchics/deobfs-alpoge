module
public import Proofs.height_bound_descent
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem set_property_monotone_in_degree {σ : Type} {S : galois_descent_data_galois_descent_heights σ} {g g' : ℕ} (h : g ≤ g') (hS : S.size_bound_class g) : S.size_bound_class g' :=
  ⟨hS.1.trans h, fun j => integrality_degree_monotone_polynomial_homogenization_lift h (hS.2.1 j), fun i => integrality_degree_monotone_polynomial_homogenization_lift h (hS.2.2 i)⟩

private theorem independence_monotone_in_degree {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : g ≤ g') (hX : X.size_bound_class g) : X.size_bound_class g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => eval_vanishes_monotone h (hX.size.1 j), fun l => eval_vanishes_monotone h (hX.size.2.1 l),
    fun i => eval_vanishes_monotone h (hX.size.2.2 i)⟩

private theorem property_monotone_nullstellensatz_lift_framework_4 {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (left_kernel_of_one_minus_eps : 0 ≤ J) (hX : X.height_bound_embedding_conditions_and_enumeration g J) :
    X.height_bound_embedding_conditions_and_enumeration g₁ J := by
  have hg : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) left_kernel_of_one_minus_eps
  exact ⟨fun l => (hX.1 l).trans hg, fun i => (hX.2 i).trans hg⟩

private theorem combined_monotone_in_degree_and_bound {X : filtration_data_structure_submodule_filtration_floor_decomposition} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.local_approximation e r) :
    X.local_approximation e' r' := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.local_approximation at h ⊢
  rcases h with h | ⟨H, h0, hd, hc, hz⟩
  · exact Or.inl (eval_vanishes_monotone he h)
  · exact Or.inr ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem poly_height_nonneg_iterate_growth_and_height_nonneg (x : ℚ) : 0 ≤ ht x := by unfold ht; positivity

private theorem inequality_e_one_plus_s_le_J_over_q {q e m N J s : ℝ} (hN : 0 < N) (abs_norm_pos_2 : N ≤ J) (hs : s * N ≤ m * J)
    (hq : 0 < q) (he : 0 ≤ e) (hA : q * e * (m + 1) ≤ N) : e * (1 + s) ≤ J / q := by
  rw [le_div_iff₀ hq]
  have left_kernel_of_one_minus_eps : 0 ≤ J := hN.le.trans abs_norm_pos_2
  have h1 : e * (1 + s) * q * N ≤ J * N :=
    calc e * (1 + s) * q * N = q * e * (N + s * N) := by ring
      _ ≤ q * e * (J + m * J) := mul_le_mul_of_nonneg_left (add_le_add abs_norm_pos_2 hs) (by positivity)
      _ = q * e * (m + 1) * J := by ring
      _ ≤ N * J := mul_le_mul_of_nonneg_right hA left_kernel_of_one_minus_eps
      _ = J * N := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hN

private def sequence_selector_def (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[3])^[i] g

private theorem iterated_triple_G_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : Monotone (sequence_selector_def G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [sequence_selector_def, Function.iterate_succ_apply']
    exact hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 _

private theorem iterated_G_bound_shift {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g i : ℕ} (d : ℕ) (hi : i ≤ g) :
    G^[99] (sequence_selector_def G g i + d) ≤ iterated_99_composition G (g + d) := by
  refine hG.iterate_bound_to_lift (x := fun j => sequence_selector_def G g j + d) ?_ (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 99 (g + d)) fun j _ => ?_
  · have := hG.sum_le_iterate_bound 97 (g + d)
    omega
  · simp only [sequence_selector_def, Function.iterate_succ_apply']
    have h₁ : G^[3] ((G^[3])^[j] g) ≤ G^[3] ((G^[3])^[j] g + d) :=
      hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl (Nat.le_add_right _ _)
    have h₂ : d ≤ G^[3] ((G^[3])^[j] g + d) :=
      (Nat.le_add_left _ _).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 _)
    exact hG.up (j := 99) (hG.c_plus_8_le_C h₁ h₂) (by norm_num)

theorem combined_height_bound_iteration : combined_height_bound_property := by
  intro G G' left_kernel_of_one_minus_eps h_bound_17 ih_applied X g g' J τ _ ω S c hX hT hτ hω hS hA hgg' quad_bound hc
  have hG := left_kernel_of_one_minus_eps.1
  have hJ' : ∀ b, iterated_99_composition G b ≤ G' b := fun b => by simpa using left_kernel_of_one_minus_eps.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans quad_bound.1
  have hq : ((g + d : ℕ) : ℝ) + 1 ≤ G' (g + d) := by
    have := (hG.lower_tail_sup (g + d)).trans_le ((hG.G_le_f_omega _).trans (hJ' _))
    exact_mod_cast this
  have hN : (0 : ℝ) < G' (g + d) := lt_of_lt_of_le (by positivity) hq
  have h_j_bound_2 : ∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c k) ≤ J := fun k =>
    (mul_le_mul_of_nonneg_right hq (poly_height_nonneg_iterate_growth_and_height_nonneg _)).trans (hc k)
  suffices key : ∀ m i (S₁ : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c₁ : S₁.γ → ℚ), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.size_bound_class (sequence_selector_def G g i) → rational_pair_above_threshold X ω S₁ c₁ → S₁.T = S.T → (∀ k', ∃ k, c₁ k' = c k) →
      X.local_approximation (G' g) (J / ((g + d : ℕ) + 1)) ∨ X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g (G' g) J ∨
        ∃ (S' : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.size_bound_class (G' g) ∧ rational_pair_above_threshold X ω S' c' ∧
          (∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by simpa using (Finset.card_le_univ S.U).trans hS.1) hS hA rfl fun k => ⟨k, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hA₁ hT₁ hc₁
  set s := sequence_selector_def G g i with h_s_def
  have hgs : g ≤ s := iterated_triple_G_monotone hG g (Nat.zero_le i)
  have hsg : G^[99] s ≤ G' g := by
    have := iterated_G_bound_shift hG (g := g) (i := i) 0 (by omega)
    simpa using this.trans (hJ' g)
  set b := s + d with b_def_2
  have hbg : G^[99] b ≤ G' (g + d) := (iterated_G_bound_shift hG d (by omega)).trans (hJ' _)
  have quadratic_form_bound_by_rank : s ≤ b := Nat.le_add_right _ _
  have hgb : g + d ≤ b := by omega
  have hnext : sequence_selector_def G g (i + 1) = G (G (G s)) := by
    simp only [sequence_selector_def, h_s_def, Function.iterate_succ_apply']
    rfl
  have h3 : G (G (G s)) ≤ G^[3] b := hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 3) le_rfl quadratic_form_bound_by_rank
  have wronskian_valuation_bounds_2 : G s ≤ G' g := (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 99) (by norm_num) le_rfl).trans hsg
  have term_wzxwjk : G (G s) ≤ G' g := (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (j := 99) (by norm_num) le_rfl).trans hsg
  have field_descent_to_valuation : G (G (G s)) ≤ G' g := (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 3) (j := 99) (by norm_num) le_rfl).trans hsg
  have h_g_dominates : g ≤ G s := hgs.trans (hG.lower_tail_sup s).le
  have h_ratio_in_oval : G (G s + (g + d)) ≤ G' (g + d) := by
    have h₁ : G s ≤ G^[1] b := hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 1) le_rfl quadratic_form_bound_by_rank
    have h₂ : g + d ≤ G^[1] b := hgb.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 b)
    exact (hG.up (hG.iterate_bound_apply_g (hG.c_plus_8_le_C h₁ h₂)) (by norm_num : 3 ≤ 99)).trans hbg
  have h_destruct : card S₁.γ ≤ s := hS₁.1
  have H_product_rule : ((g + d : ℕ) + 1) * G (G (G s)) * (card S₁.γ + 1) ≤ G' (g + d) := by
    have hb1 : b + 1 ≤ G^[1] b := hG.lower_tail_sup b
    have h₁ : (g + d) + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₂ : card S₁.γ + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₄ : ((g + d) + 1) * G (G (G s)) ≤ G^[4] b := hG.entropy_subadditive h₁ h3
    have h₅ : card S₁.γ + 1 ≤ G^[4] b := hG.up h₂ (by norm_num)
    exact (hG.up (hG.entropy_subadditive h₄ h₅) (by norm_num : 5 ≤ 99)).trans hbg
  have hXs : X.s + card τ ≤ G (G s) := by
    have h₁ : X.s ≤ s := (le_trans (by omega) hX.card_le).trans hgs
    have h₂ : X.s + card τ ≤ G^[1] s := hG.c_plus_8_le_C (i := 0) h₁ (hτ.trans hgs)
    exact h₂.trans (hG.lower_tail_sup _).le
  obtain ⟨X', ε, hadj, hX', h_intro_var_20, h_bound_9, h_last_component_5⟩ :=
    h_bound_17 X s τ ω S₁ c₁ (independence_monotone_in_degree hgs hX) (hτ.trans hgs) hS₁ hA₁
  by_cases h_intro_hypothesis_2 : X'.local_approximation (G (G s)) (J / ((G s + (g + d) : ℕ) + 1))
  swap
  ·
    refine Or.inr (Or.inl ⟨X', ε, G s, hadj, h_g_dominates, wronskian_valuation_bounds_2, hX', property_monotone_nullstellensatz_lift_framework_4 h_g_dominates j_squared_eq_neg_one (h_bound_9 g J hT hω),
      G s + (g + d), by omega, ⟨?_, fun k' => ?_⟩, h_intro_hypothesis_2⟩)
    · exact (Nat.cast_le.mpr (h_ratio_in_oval.trans le_rfl)).trans quad_bound.1
    · have hr : ((G (G s + (g + d)) : ℕ) : ℝ) ≤ G' (g + d) := by exact_mod_cast h_ratio_in_oval
      rcases h_intro_var_20 k' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        exact (mul_le_mul_of_nonneg_right hr (poly_height_nonneg_iterate_growth_and_height_nonneg _)).trans   (quad_bound.2 k)
      · obtain ⟨k₀, hk₀⟩ := hc₁ k
        rw [hk, hk₀]
        exact (mul_le_mul_of_nonneg_right hr (poly_height_nonneg_iterate_growth_and_height_nonneg _)).trans   (hc k₀)
  have hnx := ih_applied X (G (G s)) τ ω S₁ c₁ hXs (set_property_monotone_in_degree (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 s) hS₁) hA₁
  have hsize' : ∀ S' : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ), S'.size_bound_class (G (G (G s))) → S'.size_bound_class (G' g) := fun S' h =>
    set_property_monotone_in_degree field_descent_to_valuation h
  rcases h_last_component_5 _ _ h_intro_hypothesis_2 with hE | hR
  · rcases hnx.1 hE with hX₁ | ⟨S', c', hS', hA', hc', hT'⟩
    ·
      refine Or.inl (combined_monotone_in_degree_and_bound term_wzxwjk ?_ hX₁)
      refine inequality_e_one_plus_s_le_J_over_q hN quad_bound.1 (m := card S₁.γ) ?_ (by positivity) (by positivity) ?_
      · rw [Finset.sum_mul]
        calc ∑ k, ht (c₁ k) * G' (g + d) ≤ ∑ _k : S₁.γ, J := Finset.sum_le_sum fun k _ => by
              obtain ⟨k₀, hk₀⟩ := hc₁ k
              rw [hk₀, mul_comm]
              exact hc k₀
          _ = card S₁.γ * J := by simp
      · exact_mod_cast H_product_rule
    rcases hT' with hlt | ⟨h_t_filter_eq, h_witness_20⟩
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      obtain ⟨k₁, hk₁⟩ := hc' k
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      rw [hk₁, hk₀]
      exact h_j_bound_2 k₀
    · refine ih S'.U.card (hm ▸ h_witness_20) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hA' (h_t_filter_eq.trans hT₁) ?_
      intro k'
      obtain ⟨k₁, hk₁⟩ := hc' k'
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      exact ⟨k₀, hk₁.trans hk₀⟩
  · have log_height_division_bound : J / ((G s + (g + d) : ℕ) + 1) ≤ J / ((g + d : ℕ) + 1) :=
      div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity) (by push_cast; linarith [(Nat.cast_nonneg (G s) : (0:ℝ) ≤ _)])
    rcases hnx.2 _ hR with hX₁ | ⟨S', c', hS', hA', hc', hlt⟩
    · exact Or.inl (combined_monotone_in_degree_and_bound term_wzxwjk log_height_division_bound hX₁)
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      rcases hc' k with ⟨k₁, hk₁⟩ | hk
      · obtain ⟨k₀, hk₀⟩ := hc₁ k₁
        rw [hk₁, hk₀]
        exact h_j_bound_2 k₀
      · have zero_character_bounded_denominator : (0 : ℝ) < ((g + d : ℕ) : ℝ) + 1 := by positivity
        calc ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ ((g + d :    ℕ) + 1 : ℝ) * (J / ((g + d : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left (hk.trans log_height_division_bound) zero_character_bounded_denominator.le
          _ = J := by field_simp

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
