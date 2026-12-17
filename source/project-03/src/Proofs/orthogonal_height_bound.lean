module
public import Proofs.siegel_lemma_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem height_bound_property_from_integer_orthogonal_function {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : integer_orthogonal_constant_function A) (hF : siegel_lemma_statement_height_and_lattice_definitions)
    (mid_bound : norm_bound_exp) (h_one_le_pow_8 : diophantine_approximation_bound_height_and_lattice_definitions) (hR : orthogonality_log_bound) (hB : height_basic_inequalities) : height_bound_property_height_and_lattice_definitions_2 (complexity_bound_formula_height_and_lattice_definitions A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, log_height_bound⟩ := hB.1 F n α
  have norm_le_one_2 : 1 ≤ height_bound_alpha α := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have pos_power_term : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have dist_nonneg_2 : ∀ i, 0 ≤ distance_to_round ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have h_c_times_e_ne_zero : 0 ≤ ∏ i, distance_to_round ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => dist_nonneg_2 i
  have pow_le_base : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow integral_valued_implies_bounded_denominator (by positivity)
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (complexity_bound_formula_height_and_lattice_definitions A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [complexity_bound_formula_height_and_lattice_definitions]; push_cast; ring
  rw [hcast]
  set filtered_monomial_sum : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with h_one_le_gr
  set centralizer_extension : ℝ := ((n : ℝ) + 1) + filtered_monomial_sum + d * (n + 2 + filtered_monomial_sum) with hBc
  have h_weight_nonneg : 0 ≤ centralizer_extension := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + centralizer_extension) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * height_bound_alpha α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distance_to_round ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * height_bound_alpha α := by positivity
    linarith
  push_neg at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * height_bound_alpha α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * height_bound_alpha α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨h_linear_map_3, h_product_rule, H_product_rule⟩ := hF F n α σ q
  have height_product_bound_height_invariance_and_dependence := mid_bound F n α σ q hq
  rw [hd] at height_product_bound_height_invariance_and_dependence
  set x := round_scaled_embeddings σ α q with h_x_def
  have hx0 : x 0 = q := by simp [h_x_def, round_scaled_embeddings]
  have coord_ne_zero : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have h_one_le_norm : 1 ≤ sup_norm_integer_vector x := hB.2 _ x coord_ne_zero
  have q_pair : |(q : ℝ)| ≤ sup_norm_integer_vector x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [sup_norm_integer_vector, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * height_with_unity_prepended α) with hE
  have fourier_parity : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * height_with_unity_prepended α) := Real.one_le_exp (by positivity)
    linarith
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have log_e_eq_bx : Real.log E ≤ (1 + d) * height_bound_alpha α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * height_with_unity_prepended α ≤ d * height_bound_alpha α := mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
    linarith
  have log_e_nonneg : 0 ≤ Real.log E := Real.log_nonneg fourier_parity
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with e2_intertwining
  have valuation_witness : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [e2_intertwining]; push_cast; field_simp; ring
  have h_e2_nonneg : 0 ≤ e2 := by positivity
  have h_one_le_prod : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distance_to_round ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [valuation_witness]; linarith
      exact mul_le_of_le_one_right log_e_nonneg this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have h_poly_nonzero_2 : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (lift_vector α (id i) j) *
      (x j : ℂ)‖ ≤ sup_norm_integer_vector x ^ (-e2) := by
    rw [H_product_rule]
    have hsplit : |(q : ℝ)| * ∏ i, distance_to_round ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distance_to_round ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add pos_power_term]; simp
    rw [hsplit]
    have h_m_le_n : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distance_to_round ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ h_one_le_prod (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le integral_valued_implies_bounded_denominator (by rw [valuation_witness]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [h_m_le_n]; ring
      _ ≤ sup_norm_integer_vector x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) height_product_bound_height_invariance_and_dependence (by linarith)
  have h_log_inverse_eq : Real.log |(q : ℝ)| ≤ centralizer_extension * height_bound_alpha α := by
    have h_log_q_bound : Real.log |(q : ℝ)| ≤ Real.log (sup_norm_integer_vector x) := Real.log_le_log pos_power_term q_pair
    have log_height_bound_3 : filtered_monomial_sum * simplified_place_product_bound (lift_vector α) ≤ filtered_monomial_sum * height_bound_alpha α := mul_le_mul_of_nonneg_left h_product_rule h_log_height_nonneg_2
    by_cases h_det_norm_lower_bound : filtered_monomial_sum * simplified_place_product_bound (lift_vector α) < Real.log (sup_norm_integer_vector x)
    · obtain ⟨y, hy0, hyx, h_remaining_22⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (lift_vector α) id
          h_linear_map_3 x coord_ne_zero h_poly_nonzero_2 h_det_norm_lower_bound
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ sup_norm_integer_vector y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have log_mul_split : Real.log (((n : ℝ) + 1) * sup_norm_integer_vector y) = Real.log ((n : ℝ) + 1) + Real.log (sup_norm_integer_vector y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [log_mul_split] at hrel
      have h_n_plus_one : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * height_bound_alpha α := le_mul_of_one_le_right (by positivity) norm_le_one_2
      have hyh : Real.log (sup_norm_integer_vector y) ≤ filtered_monomial_sum * height_bound_alpha α := h_remaining_22.trans log_height_bound_3
      have hinner : height_with_unity_prepended α + (Real.log ((n : ℝ) + 1) + Real.log (sup_norm_integer_vector y)) ≤
          (n + 2 + filtered_monomial_sum) * height_bound_alpha α := by linarith
      have := mul_le_mul_of_nonneg_left hinner moller_character_formula
      rw [hBc]; linarith
    · push_neg at h_det_norm_lower_bound
      have h_q_in_omega_set : 0 ≤ (d : ℝ) * (n + 2 + filtered_monomial_sum) := by positivity
      have q_diagonal_mul_b : filtered_monomial_sum ≤ centralizer_extension := by rw [hBc]; linarith
      have : filtered_monomial_sum * height_bound_alpha α ≤ centralizer_extension * height_bound_alpha α := mul_le_mul_of_nonneg_right q_diagonal_mul_b (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * height_bound_alpha α)) ≤ distance_to_round ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := h_one_le_pow_8 F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have h_d2_x_zero : Real.log (2 * sup_norm_integer_vector x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have opaque_X_property_from_group_data : height_with_unity_prepended α + Real.log (2 * sup_norm_integer_vector x) ≤ (3 + d + centralizer_extension) * height_bound_alpha α := by linarith
    have := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data moller_character_formula
    rw [hc]; linarith
  have h_upper_tail : Real.exp (-((n : ℝ) * c * height_bound_alpha α)) ≤ ∏ i, distance_to_round ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * height_bound_alpha α)) = ∏ _i : Fin n, Real.exp (-(c * height_bound_alpha α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, distance_to_round ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have h_aux_6 : Real.exp (-(((1 + (d : ℝ)) + n * c) * height_bound_alpha α)) ≤ Real.exp (-((n : ℝ) * c * height_bound_alpha α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * height_bound_alpha α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + centralizer_extension)) * height_bound_alpha α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * height_bound_alpha α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, distance_to_round ((q : ℝ) * σ (α i)) := h_aux_6.trans h_upper_tail
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distance_to_round ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left h_c_times_e_ne_zero pow_le_base

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
