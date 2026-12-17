import Proofs.height_bound_statements

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open NumberField Height MvPolynomial Module bounded_height_framework.V
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds Lift main_estimates_and_descent has_small_degree_annihilator height_bound_from_witness unique_witness_height_bound cauchy_determinant)
open Fintype (card)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : main_estimates_and_descent e H) :
    main_estimates_and_descent e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem growing_function_lower_bound_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem iterate_monotone_in_exponent_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (growing_function_lower_bound_height_bounds_transfer hG) hij b

private theorem k_log_bound_by_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (g + 1) ^ g * G (G g) * G g ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_ga_le_as : G g ≤ A := growing_function_lower_bound_height_bounds_transfer hG _
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ g + 2) (by omega : 2 ≤ g + 2)
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans h_ga_le_as
  have H_product_rule : 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := by
    calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := H_product_rule
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) g
    _ ≤ G' g := hG' g

theorem size_growth_condition_holds_parametrized_height_bounds_3 : size_growth_condition := by
  intro hT hle G G' hL hq helper_prop_in_P norm_sq_le_bound g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := (iterate_monotone_in_exponent_height_bounds_transfer hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  obtain ⟨-, hmono, homogeneous_component_id, -, hmul⟩ := hT F
  set d := finrank ℚ F with hd
  have moller_character_formula : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set T : ℝ := height_error_bound (G g) F with ht_def
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G g := by
    have : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hL.1.2 g)
    exact_mod_cast this
  have analytic_approx : 1 ≤ T := wronskian_valuation_bounds_2.trans (homogeneous_component_id (G g))
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) moller_character_formula.le
  have sum_abs_nonneg : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  have h_t_pos_2 : (0 : ℝ) ≤ d * height_error_bound (G' g) F :=
    mul_nonneg moller_character_formula.le ((Nat.cast_nonneg _).trans (homogeneous_component_id (G' g)))
  by_cases boolean_component_weight : algebraic_independence_bounding.height_bound_condition_height_bound_generator_system g x v
  · by_cases h_det_norm_lower_bound : T ≤ S
    · exact .inl (eval_vanishes_monotone hGG' (norm_sq_le_bound g σ ν ρ hcard hρ F x v htan boolean_component_weight h_det_norm_lower_bound))
    · right
      intro a b _ _
      push Not at h_det_norm_lower_bound
      have hquot := (helper_prop_in_P g σ ν F ρ x v hcard hρ htan).2.2
      have left_kernel_of_one_minus_eps : ∀ I : σ → σ ⊕ ν, logHeight₁ (cauchy_determinant x v I) ≤ d * (G (G g) * (1 + S)) := by
        intro I
        have h := hq (G g) F (σ ⊕ ν) x (cauchy_determinant x v I) (hquot I)
        have : logHeight₁ (cauchy_determinant x v I) = d * ht (cauchy_determinant x v I) := by
          simp only [ht, ← hd]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h moller_character_formula.le
      have bilinear_form_sub_left := hle F (σ → σ ⊕ ν) σ (cauchy_determinant x v) (fun I s => x (I s)) a b
      have card_lt_bound : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
        rw [Fintype.card_fun]
        have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
        have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
        exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
      have hc : ((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T ≤ height_error_bound (G' g) F :=
        (hmul (G g) (2 * (g + 1) ^ g * G (G g))).trans (hmono _ _ (k_log_bound_by_lift hL g))
      have iterate_nonneg : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
      calc height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (cauchy_determinant x v I) := bilinear_form_sub_left
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => left_kernel_of_one_minus_eps I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (2 * T))) := by
          gcongr
          linarith
        _ = d * (((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T) := by push_cast; ring
        _ ≤ d * height_error_bound (G' g) F := mul_le_mul_of_nonneg_left hc moller_character_formula.le
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + d * height_error_bound (G' g) F := by linarith
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b) := fun h => boolean_component_weight ⟨a, b, ha, hb, h⟩
    push Not at hnot
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
