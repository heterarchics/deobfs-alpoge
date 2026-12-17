module
public import Proofs.height_reduction_transfer

public section

namespace bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem iterate_bound_two_b_plus_two (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem le_iterate_self (hG : good_function_structure_probabilistic_independence_bounds G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := iterate_bound_two_b_plus_two hG b; omega).trans (ih _)

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (le_iterate_self hG m b'))

private theorem iterate_le_approximation {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have h_iterate_bound_16 : G^[1] b ≤ G^[99] b := iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := iterate_bound_two_b_plus_two left_kernel_of_one_minus_eps.1 b
  exact (iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 (hn.trans (h1.trans h_iterate_bound_16)) le_rfl).trans (left_kernel_of_one_minus_eps.2 b)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem structure_degree_bound_monotone {σ : Type} {S : galois_descent_data_galois_descent_heights σ} {g g' : ℕ} (h : g ≤ g') (hS : S.bounded_complexity_framework g) :
    S.bounded_complexity_framework g' :=
  ⟨hS.1.trans h, fun j => poly_degree_monotone_algebraic_independence_bounding h (hS.2.1 j), fun i => poly_degree_monotone_algebraic_independence_bounding h (hS.2.2 i)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem condition_monotone_in_a {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : height_bound_condition_height_bound_generator_system g x v) :
    height_bound_condition_height_bound_generator_system g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem real_inequality_rs {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem to_fin_n : graph_property_transfer_height_reduction_main_theorem := by
  intro G G' left_kernel_of_one_minus_eps next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c h_w_exists_2 h_extra_22 hV hdisc hc
  have hG := left_kernel_of_one_minus_eps.1
  have h_card_le_injective : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have moller_character_formula : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_size_bound_3 : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (le_iterate_self hG 1 g').trans (iterate_le_approximation left_kernel_of_one_minus_eps (by omega))) hr0.le)
  have germ_weighted_count : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => real_inequality_rs h_size_bound_3 hr0.le (ht_nonneg_height_degree_bounds_3 y) hy
  have reduce_polynomial_identity_to_S : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact iterate_le_approximation left_kernel_of_one_minus_eps (by omega)
  have h_index_bound_2 : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast reduce_polynomial_identity_to_S
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := iterate_monotone_teichmuller_lift_construction_3 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := le_iterate_self hG _ _
    have h3 := iterate_bound_two_b_plus_two hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_iterate_self hG _ g') hr0.le)
  have round : ∀ k (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F), k ≤ g → S.bounded_complexity_framework (G^[2 * k] g) →
      S.extended_graph_type c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (has_small_degree_annihilator (G' g) (x ∘ .inl) ∨ ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G' g) ∧
          S'.extended_graph_type c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G^[2 * (k + 1)] g) ∧ S'.extended_graph_type c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS h_extra_22 hc
    have hgk : g ≤ G^[2 * k] g := le_iterate_self hG _ _
    have h_g_le_k : G^[2 * k] g ≤ G (G^[2 * k] g) := le_iterate_self hG 1 _
    have h_one_le_sz : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact iterate_le_approximation left_kernel_of_one_minus_eps (by omega)
    have h_iterated_bound_2 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have h_iterate_le_2 : G^[2 * (k + 1)] g ≤ G' g := iterate_le_approximation left_kernel_of_one_minus_eps (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (h_card_le_injective.trans (hgk.trans h_g_le_k))
      (structure_degree_bound_monotone h_g_le_k hS) h_extra_22
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => poly_degree_monotone_algebraic_independence_bounding hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c h_w_exists_2 h_extra_22 (condition_monotone_in_a hgk hV)
        ((mul_le_mul_of_nonneg_right h_index_bound_2 moller_character_formula).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right h_index_bound_2 (ht_nonneg_height_degree_bounds_3 _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (eval_vanishes_monotone h_one_le_sz hx))
    · obtain ⟨S', c', hS', h_extra_16, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', structure_degree_bound_monotone (h_iterated_bound_2 ▸ h_iterate_le_2) hS', h_extra_16, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact germ_weighted_count _ (hc j)
      · refine Or.inr ⟨S', c', h_iterated_bound_2 ▸ hS', h_extra_16, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', h_extra_16, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', structure_degree_bound_monotone (h_iterated_bound_2 ▸ h_iterate_le_2) hS', h_extra_16, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact germ_weighted_count _ (hc j)
      · exact hj
  have key : ∀ m k (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.bounded_complexity_framework (G^[2 * k] g) → S.extended_graph_type c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      has_small_degree_annihilator (G' g) (x ∘ .inl) ∨ ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G' g) ∧
        S'.extended_graph_type c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS h_extra_22 hc
      rcases round k S c (by omega) hS h_extra_22 hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS h_extra_22 hc
      rcases round k S c (by omega) hS h_extra_22 hc with h | ⟨S', c', hS', h_extra_16, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' h_extra_16 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) h_extra_22 hc

end bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
