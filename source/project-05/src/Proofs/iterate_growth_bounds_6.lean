module
public import Proofs.teichmuller_lift_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant NumberField Module diophantine_approximation_height_bounds Height bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (generating_tuple_data)

variable {G : ℕ → ℕ}

private theorem monotone_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => monotone_growth_bound hG b) hij b).trans (hG.1.iterate j hb)

private theorem iterate_upper_bound_transitivity_teichmuller_lift_construction (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij hb)

private theorem iterate_square_bound (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem iterate_growth_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j) le_rfl
  have hy' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j) le_rfl
  have := iterate_square_bound hG (max i j) b
  nlinarith

private theorem iterate_grow_fun_product_bound (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j) le_rfl
  have hy' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j) le_rfl
  have := iterate_square_bound hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem iterate_apply_monotone (hG : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem iterate_two_lower_bound_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (monotone_growth_bound hG _))

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_structure a P) : bounded_height_number_field_structure b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem poly_of_mv_poly_degree_monotone_field_extension_transfer {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : poly_of_mv_poly_bounded_bounded_model_framework a q) : poly_of_mv_poly_bounded_bounded_model_framework b q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

private theorem matrix_degree_monotone {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : generating_tuple_data γ s Φ B} (hM : model_bounded_at_level a 𝓜) : model_bounded_at_level b 𝓜 :=
  ⟨hM.1.trans h, poly_degree_monotone_algebraic_independence_bounding h hM.2.1, poly_of_mv_poly_degree_monotone_field_extension_transfer h hM.2.2.1,
    fun f => poly_of_mv_poly_degree_monotone_field_extension_transfer h (hM.2.2.2.1 f), fun β => poly_degree_monotone_algebraic_independence_bounding h (hM.2.2.2.2 β)⟩

private theorem bounded_by_witness_teichmuller_lift_construction {Φ B : Type} {s l c W A b : ℕ} {κ : combinatorial_data_structure Φ B s}
    (hκ : κ.pos_def_separated_adjoint_bounded l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : bounded_coefficient_property_teichmuller_lift_construction b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem conditional_lift_preserves_property_d_teichmuller_lift_construction_3 : conditional_lift_preserves_property_d_teichmuller_lift_construction_2 := by
  intro term_ndbwmt G G' hGG' h_intro_4 h_gamma_3 γ Φ B _ _ _ s 𝓜 I g δ C hs h_c_param h_param_18 h_size_bound_7 h_g_delta_bound strong_kernel_prop
  have hG := hGG'.1
  obtain ⟨D, c₀, hdc_2, obtain_last⟩ := h_intro_4 γ Φ B s 𝓜 g hs h_size_bound_7
  obtain ⟨l, h_l_eq⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, h_iterate_bound_30, hn, h_witness_8⟩ := obtain_last l
  obtain ⟨g₁, g1_eq⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have h_system_size : model_bounded_at_level g₁ 𝓜 := matrix_degree_monotone (by omega) h_size_bound_7
  have h_c_le_g1 : C ≤ g₁ := strong_kernel_prop.trans (by rw [g1_eq]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, h_rho_map⟩ := h_gamma_3 γ Φ B s 𝓜 I n k g₁ C h_c_param h_param_18 h_system_size hn (by omega) h_c_le_g1
  have hsg : s ≤ G^[0] g := by have := h_size_bound_7.1; simp only [Function.iterate_zero_apply]; omega
  have h_term_neg_result : Fintype.card Φ ≤ G^[0] g := by
    have := h_size_bound_7.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have h_valuation_bound_3 : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := h_l_eq ▸ iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_grow_fun_product_bound hG hgg (iterate_growth_bound_growing_function_iteration_bounds hG
    (iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG
      (iterate_growth_bound_growing_function_iteration_bounds hG h_valuation_bound_3 hcg) hsg) (iterate_two_lower_bound_teichmuller_lift_construction_3 hG g)) h_term_neg_result) hgg)
    ((by omega : 2 ≤ 3).trans (iterate_two_lower_bound_teichmuller_lift_construction_3 hG g)))) (by norm_num) le_rfl
  have has_deriv_g : G (g + l) ≤ G^[10] g :=
    iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_apply_monotone hG (iterate_growth_bound_growing_function_iteration_bounds hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    g1_eq ▸ iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_growth_bound_growing_function_iteration_bounds hG hgg has_deriv_g) (by norm_num) le_rfl
  refine ⟨e, he.trans ((iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_apply_monotone hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have h_c_bound_4 : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have g_le_iter_zero : g' ≤ G^[0] g' := le_rfl
  have gcd_ne_zero : g ≤ G^[0] g' := hgg'
  have h3 := iterate_two_lower_bound_teichmuller_lift_construction_3 hG g'
  have hW' : W ≤ G^[10] g' :=
    iterate_upper_bound_transitivity_teichmuller_lift_construction hG (((by omega : W ≤ n + W + k).trans h_iterate_bound_30).trans has_deriv_g) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    iterate_upper_bound_transitivity_teichmuller_lift_construction hG (((by omega : k ≤ n + W + k).trans h_iterate_bound_30).trans has_deriv_g) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_growth_bound_growing_function_iteration_bounds hG
    (iterate_grow_fun_product_bound hG hW' h_c_bound_4) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_growth_bound_growing_function_iteration_bounds hG
    (iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG ((by omega : 2 ≤ 3).trans h3) gcd_ne_zero)
      h_c_bound_4) gcd_ne_zero) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, g2_def_eq⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := g2_def_eq ▸ iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG
    (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG
      (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hg₁ le_rfl hgg') (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hl le_rfl hgg'))
      (iterate_upper_bound_transitivity_teichmuller_lift_construction hG h_valuation_bound_3 le_rfl hgg')) (iterate_growth_bound_growing_function_iteration_bounds hG hk' hA')) h_c_bound_4)
      (iterate_growth_bound_growing_function_iteration_bounds hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') g_le_iter_zero) (by norm_num) le_rfl
  have h_mono_bound_3 : G g₂ ≤ G' g' :=
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (iterate_apply_monotone hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have g_norm_bound : W * d + 1 ≤ G' g' :=
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have weight_bound_2 : max C 0 ≤ g := max_le strong_kernel_prop (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast h_size_bound_7.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left weight_bound_2 (by positivity)
    have h_delta_eq_4 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_l_eq]; push_cast; ring
    rw [h_delta_eq_4]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) h_g_delta_bound)
  have c0_j_bound : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ weight_bound_2 (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', h_one_le_rho, h_rho_valid⟩ := h_rho_map {κ | κ.pos_def_separated_adjoint_bounded l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (c0_j_bound.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => bounded_by_witness_teichmuller_lift_construction hκ (by omega) (by omega)) (h_witness_8 (W * d + 1) I h_c_param)
  have h_num_ne_zero : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have h_pow_nonneg : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ h_pow_nonneg]
    refine le_min ?_ ?_
    · exact h_one_le_rho.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_mono_bound_3) h_rho_prime_pos.le)
    · rw [mul_one_div, le_div_iff₀ h_num_ne_zero, one_mul]
      exact_mod_cast g_norm_bound
  intro F _ _ hd J c t ϑ v h_extra_63 h_hypothesis_5 hc h_threshold_pos boolean_component_weight h_analytic_5 hW h_applied a b h_intro_9
  have gaussian_theta_chain : IsUnit (ring_hom_from_pq c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_analytic_5
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_c_param F c t ϑ v h_hypothesis_5 gaussian_theta_chain hW h_applied).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', witness_exists_3⟩ :=
    term_ndbwmt γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at witness_exists_3
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_rho_prime_pos (by positivity)
  have monomial_in_a : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_num_ne_zero]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have cardinality_bound_2 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have left_kernel_of_one_minus_eps : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have one_le_h : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := boolean_component_weight f
    simp only [diophantine_approximation_height_bounds.ht, hd] at h
    have moller_character_formula : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ moller_character_formula] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) moller_character_formula.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => one_le_h f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have zero_character_bounded_denominator : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have integral_valued_implies_bounded_denominator : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_num_ne_zero]; push_cast; linarith
  have analytic_approx : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) zero_character_bounded_denominator
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) integral_valued_implies_bounded_denominator
  have iterated_tower_bounds_2 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have zero_le_w_mul_d : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_extra_63 zero_le_w_mul_d
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right monomial_in_a (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 zero_le_w_mul_d
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) integral_valued_implies_bounded_denominator
    linarith
  have nonneg_product_2 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_intro_9 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' nonneg_product_2
  have det_diophantine := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_rho_valid F hd J c t ϑ v u a' b' (h_extra_63.trans ?_) h_hypothesis_5 (fun g => (hc g).trans ?_) h_threshold_pos boolean_component_weight ?_
    h_analytic_5 hW h_applied (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at witness_exists_3
    have j_le_dj : J ≤ d * J := le_mul_of_one_le_left (by linarith) moller_column_decomposition
    linarith

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
