module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data

namespace iterate_growth_and_height_nonneg

private theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem poly_height_nonneg_iterate_growth_and_height_nonneg {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _

private theorem minimal_existence {F : Type} [Field F] [NumberField F] {K : Type} [Field K]
    [Algebra F K] (n : ℕ) (h : ∃ (P : F[X][X]) (t y : K), entropy_axioms_full P t y ∧ bounded_bivariate_polynomial P n) :
    ∃ (P : F[X][X]) (t y : K), entropy_axioms_full P t y ∧ bounded_bivariate_polynomial P n ∧
      ∀ (P' : F[X][X]) (t' y' : K), entropy_axioms_full P' t' y' → bounded_bivariate_polynomial P' n →
        max_coeff_nat_abs P ≤ max 0 (max_coeff_nat_abs P' + 1) := by
  classical
  have hP : ∃ k : ℕ, ∃ (P : F[X][X]) (t y : K), entropy_axioms_full P t y ∧ bounded_bivariate_polynomial P n ∧
      max_coeff_nat_abs P ≤ k := by
    obtain ⟨P, t, y, hm, hd⟩ := h
    obtain ⟨k, hk⟩ := exists_nat_ge (max_coeff_nat_abs P)
    exact ⟨k, P, t, y, hm, hd, hk⟩
  obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP
  refine ⟨P, t, y, hm, hd, fun P' t' y' hm' hd' => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hk
    exact le_max_of_le_left hk
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    have hgt : ¬ max_coeff_nat_abs P' ≤ ((Nat.find hP - 1 : ℕ) : ℝ) := fun hle =>
      hlt ⟨P', t', y', hm', hd', hle⟩
    rw [Nat.cast_sub (show 1 ≤ Nat.find hP by omega), Nat.cast_one, not_le] at hgt
    exact le_max_of_le_right (by linarith)

private theorem log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast this
  exact Real.log_nonneg h1

private theorem iterate_strictly_increasing_iterate_growth_and_height_nonneg {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := le_self_pow (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (iterate_strictly_increasing_iterate_growth_and_height_nonneg hG b).le hij

private theorem iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij)

private theorem sum_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith

private theorem mul_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith [Nat.mul_le_mul hx hy]

private theorem apply_G_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem G_lower_bound_for_large_input {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} (hg : 2 ≤ g) :
    g_cubed_times_twelve g ≤ G g := by
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : 12 * g ^ 3 ≤ (g + 2) ^ 4 := by
    nlinarith [Nat.mul_le_mul hg hg, sq_nonneg (g * g)]
  exact (h.trans h4).trans (hG.2 g)

private theorem nested_G_expression_le_iterate_99 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {n b : ℕ} (hn : n ≤ G b) :
    G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[99] b := by
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := apply_G_le_iterate_bound hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact sum_le_iterate_bound hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := sum_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := apply_G_le_iterate_bound hG h4
  have reduction_coordinate_height_dichotomy : G (G (n + 2 * G n)) ≤ G^[6] b := apply_G_le_iterate_bound hG h5
  have h7 : n + 2 * G n + G (G (n + 2 * G n)) ≤ G^[7] b :=
    sum_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h4 (by norm_num)) reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[8] b := apply_G_le_iterate_bound hG h7
  have h_g3_fixed : G (G n) ≤ G^[3] b := apply_G_le_iterate_bound hG h2
  have h_a4_ne_zero : n + G (G n) ≤ G^[4] b := sum_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h1 (by norm_num)) h_g3_fixed
  have h_rank_bound : G (n + G (G n)) ≤ G^[5] b := apply_G_le_iterate_bound hG h_a4_ne_zero
  exact iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG (sum_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h_rank_bound (by norm_num)) z_sub_x_ne_zero) (by norm_num)

private theorem extended_nested_G_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {n b d : ℕ} (hn : n ≤ G b) (hd : d ≤ b)
    (hb : 2 ≤ b) :
    2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤
      G^[99] b := by
  have h0 : d ≤ G^[0] b := hd
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := apply_G_le_iterate_bound hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact sum_le_iterate_bound hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := sum_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := apply_G_le_iterate_bound hG h4
  have reduction_coordinate_height_dichotomy : G (n + 2 * G n) + d ≤ G^[6] b :=
    sum_le_iterate_bound hG h5 (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h0 (by norm_num))
  have h7 : G (G (n + 2 * G n) + d) ≤ G^[7] b := apply_G_le_iterate_bound hG reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : G n * G (G (n + 2 * G n) + d) ≤ G^[8] b :=
    mul_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h2 (by norm_num)) h7
  have h_sub_ne_zero : 2 * (G n * G (G (n + 2 * G n) + d)) ≤ G^[9] b := by
    rw [two_mul]; exact sum_le_iterate_bound hG z_sub_x_ne_zero z_sub_x_ne_zero
  have h_g3_fixed : G n + d ≤ G^[3] b := sum_le_iterate_bound hG h2 (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h0 (by norm_num))
  have h_a4_ne_zero : G (G n + d) ≤ G^[4] b := apply_G_le_iterate_bound hG h_g3_fixed
  have h_rank_bound : 2 + G (G n + d) ≤ G^[5] b :=
    sum_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG (show 2 ≤ G^[0] b from hb) (by norm_num)) h_a4_ne_zero
  have a6_ne_zero : 2 * G (n + 2 * G n) ≤ G^[6] b := by rw [two_mul]; exact sum_le_iterate_bound hG h5 h5
  have eval_sum_result := sum_le_iterate_bound hG (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG h_rank_bound (by norm_num)) h_sub_ne_zero
  exact iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG (sum_le_iterate_bound hG eval_sum_result (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG a6_ne_zero (by norm_num))) (by norm_num)

end iterate_growth_and_height_nonneg

open iterate_growth_and_height_nonneg in
theorem main_growth_theorem_heights_valuations_kahler : iterate_growth_and_height_nonneg := by
  intro h_one_le_max G G' h_inj_result hL hK hF F _ _ K _ _ h_separation hg2 hN
  obtain ⟨hG, hGG'⟩ := h_inj_result
  have l_pos := log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg F
  obtain ⟨P₁, t₁, y₁, hm₁, hd₁⟩ := h_one_le_max F K h_separation hg2
  obtain ⟨P, t, y, hm, hdP, exists_orthogonal_nilpotent_element⟩ := minimal_existence (K := K) _ ⟨P₁, t₁, y₁, hm₁, hd₁⟩
  have hP0 := poly_height_nonneg_iterate_growth_and_height_nonneg P
  set n := g_cubed_times_twelve (kaehler_differential_rank F K) with hn
  set d := finrank ℚ F with hd
  set L := Real.log |(discr F : ℝ)| with hessian_def
  set e₁ : ℝ := max 0 ((G (G n + d) : ℝ) * (1 + L)) with he₁
  have ht_result := hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n
    (G n) h_separation hg2 hm hdP le_rfl trivial
  set height_invariance_and_tuple_bounds : ℝ := (G n : ℝ) * (1 + max_coeff_nat_abs P + e₁) with l_maps_to_zero
  set T : Set (upper_range_set F K) := {O | ht (valuation_apply_x O t) ≤ height_invariance_and_tuple_bounds} with hT
  have fiber_count_indexed : G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' (kaehler_differential_rank F K) :=
    (nested_G_expression_le_iterate_99 hG (G_lower_bound_for_large_input hG hg2)).trans (hGG' _)
  have h_factorization_8 : ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) < T.encard := by
    by_contra hle
    rw [not_lt] at hle
    have hsub : (Set.univ : Set (upper_range_set F K)) ⊆
        T ∪ {O | (G n : ℝ) * (1 + max_coeff_nat_abs P + e₁) < ht (valuation_apply_x O t) + ht (valuation_apply_x O y)} := by
      intro O _
      by_cases hO : ht (valuation_apply_x O t) ≤ height_invariance_and_tuple_bounds
      · exact Or.inl hO
      · right
        have := height_nonneg_height_reduction_main_theorem (valuation_apply_x O y)
        change (G n : ℝ) * (1 + max_coeff_nat_abs P + e₁) < ht (valuation_apply_x O t) + ht (valuation_apply_x O y)
        rw [not_le] at hO
        linarith
    have h1 := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    have huniv : (Set.univ : Set (upper_range_set F K)).encard = (upper_range_set F K).encard := by
      rw [← Subtype.val_injective.encard_image]
      simp
    rw [huniv] at h1
    have hle' : (upper_range_set F K).encard ≤ (G' (kaehler_differential_rank F K) : ℕ∞) := by
      calc (upper_range_set F K).encard ≤ _ := h1
        _ ≤ ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) + ((G (n + G (G n)) : ℕ) : ℕ∞) :=
          add_le_add hle ht_result
        _ ≤ (G' (kaehler_differential_rank F K) : ℕ∞) := by
          have hsum : G (n + 2 * G n + G (G (n + 2 * G n))) + G (n + G (G n)) ≤
              G' (kaehler_differential_rank F K) := by omega
          exact_mod_cast hsum
    exact absurd hN (not_lt.mpr hle')
  have h_gap_strict : (1 : ℝ) ≤ G n := by
    have := iterate_strictly_increasing_iterate_growth_and_height_nonneg hG n
    exact_mod_cast (show 1 ≤ G n by omega)
  have h_e1_nonneg : 0 ≤ e₁ := le_max_left _ _
  have h_height_sum_bound : max_coeff_nat_abs P ≤ height_invariance_and_tuple_bounds := by rw [l_maps_to_zero]; nlinarith
  obtain ⟨⟨P', t', y', hm', hd', hh'⟩, -⟩ := hK G (fun _ _ => True)
    (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) height_invariance_and_tuple_bounds _ T
    h_separation hg2 hm hdP h_height_sum_bound (fun O hO => hO) le_rfl trivial h_factorization_8 le_rfl
  have p_ne_zero := poly_height_nonneg_iterate_growth_and_height_nonneg P'
  have hmn : max_coeff_nat_abs P ≤ max_coeff_nat_abs P' + 1 :=
    (exists_orthogonal_nilpotent_element P' t' y' hm' hd').trans (max_le (by linarith) le_rfl)
  have h_n_le_rank : n ≤ G' (kaehler_differential_rank F K) :=
    (G_lower_bound_for_large_input hG hg2).trans ((iterate_monotone_teichmuller_lift_construction_3 hG (b := kaehler_differential_rank F K) (i := 1) (j := 99)
      (by norm_num)).trans (hGG' _))
  have hC := (extended_nested_G_bound hG ((G_lower_bound_for_large_input hG hg2).trans (hG.1 (Nat.le_add_right _ d)))
    (Nat.le_add_left d (kaehler_differential_rank F K)) (by omega)).trans (hGG' _)
  have cramer_rule_det : (2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
      2 * (G (n + 2 * G n) : ℝ) ≤ G' (kaehler_differential_rank F K + d) := by exact_mod_cast hC
  obtain ⟨inductive_hypothesis, h_degree_bound_31⟩ := hd'
  refine ⟨P', t', y', hm', ⟨inductive_hypothesis.trans h_n_le_rank, fun i => (h_degree_bound_31 i).trans h_n_le_rank⟩, ?_⟩
  have hB : (0 : ℝ) ≤ G (G (n + 2 * G n) + d) := Nat.cast_nonneg _
  have hg₂ : (0 : ℝ) ≤ G (n + 2 * G n) := Nat.cast_nonneg _
  have e1_eq_max : e₁ = (G (G n + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  have he₂ : max 0 ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L)) =
      (G (G (n + 2 * G n) + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  rw [he₂] at hh'
  have log_height_division_bound : height_invariance_and_tuple_bounds / (((2 * G n : ℕ) : ℝ) + 1) ≤ (1 + max_coeff_nat_abs P + e₁) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), l_maps_to_zero]
    push_cast
    nlinarith
  have v_le_bound_expr : max_coeff_nat_abs P' ≤ 2 + (G (G n + d) : ℝ) * (1 + L) +
      2 * ((G n : ℝ) * ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L))) +
      2 * (G (n + 2 * G n) : ℝ) := by
    rw [e1_eq_max] at log_height_division_bound
    linarith
  calc max_coeff_nat_abs P' ≤ ((2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
        2 * (G (n + 2 * G n) : ℝ)) * (1 + L) := by
        nlinarith [mul_nonneg hg₂ l_pos, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ G n) hB) l_pos]
    _ ≤ G' (kaehler_differential_rank F K + d) * (1 + L) := mul_le_mul_of_nonneg_right cramer_rule_det (by linarith)

end valuation_height_bounds_4.heights_valuations_kahler
