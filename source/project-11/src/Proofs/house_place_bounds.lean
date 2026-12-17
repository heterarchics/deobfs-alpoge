import Proofs.number_field_approximation_2
import Proofs.minkowski_bound_number_field
import Proofs.integral_element_approx
import Proofs.place_sup_norm_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework

namespace place_value_bounds

variable {F : Type} [Field F] [NumberField F]

theorem house_le_sup_of_infinite_places (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem infinite_place_le_house_place_value_bounds (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem infinite_place_bound_by_exp (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (height_bound_monomial_system.log_house x) := by
  unfold height_bound_monomial_system.log_house
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (infinite_place_le_house_place_value_bounds w _).trans (le_max_right _ _)

theorem val_le_log_bound (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : height_bound_monomial_system.log_house x ≤ A := by
  unfold height_bound_monomial_system.log_house
  have hh := house_le_sup_of_infinite_places (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem log_house_nonneg (x : 𝓞 F) : 0 ≤ height_bound_monomial_system.log_house x :=
  Real.log_nonneg (le_max_left _ _)

theorem infinite_place_add_le (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem infinite_place_sub_le (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
theorem infinite_place_nat_eq_place_value_bounds (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
theorem real_place_embedding_imag_zero_place_value_bounds {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem no_two_small_valuations_infinite_place_bounds (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have modular_difference_expression_derivative : (0 : ℝ) < 2 * d + 2 := by positivity
  have integrality_iff_real_cast : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have zero_character_bounded_denominator : 0 < q := div_pos hm modular_difference_expression_derivative
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, infinite_place_nat_eq_place_value_bounds]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := infinite_place_sub_le w _ _
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have minimal_monomial : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have distance_triangle_ineq : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := infinite_place_sub_le w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, infinite_place_nat_eq_place_value_bounds]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem unit_existence_for_update (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ pair_element : ℕ, pair_element ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + pair_element * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (no_two_small_valuations_infinite_place_bounds w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (no_two_small_valuations_infinite_place_bounds w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have h_card_roots_eq_deg : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨pair_element, iterated_ratio_eq_g, term_gbsvxn⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨pair_element, by simpa [Nat.lt_succ_iff] using iterated_ratio_eq_g, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact term_gbsvxn (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨iterated_ratio_eq_g, hlt⟩⟩)

theorem place_value_lower_bound (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (log_height_bound_3 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) moller_character_formula) (sub_nonneg.2 log_height_bound_3)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
theorem two_element_sup_norm_equals_max_theorem (w : InfinitePlace F) (x : Fin 2 → F) : infinite_place_sup_norm_height_and_lattice_definitions w x = max (w (x 0)) (w (x 1)) := by
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem number_field_element_norm_bound (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ degree_weight_finsupp (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (degree_weight_finsupp (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F
            : ℝ)|))) ∧
      (d : ℝ) * degree_weight_finsupp (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with h_ratio_quantity_eq
  have gen_eq_x : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => gen_eq_x (by simpa [h_ratio_quantity_eq] using congrFun h 0)
  obtain ⟨μ, hμ, hint, bound_monotone_exponent, hfin⟩ := integral_scaling_property 2 d F hd X hX
  have hC : ((two_d_plus_two d : ℕ) : ℝ) = 2 * d + 2 := by simp [two_d_plus_two]
  rw [hC] at bound_monotone_exponent hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have h_basic_bounds : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have log_height_nonneg_2 : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ gen_eq_x h1
  have H_product_rule := NumberField.absNorm_mul_finprod_finitePlace_eq_one log_height_nonneg_2
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with card_def_2
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finite_place_sup_norm v (μ • X) with h_p_def
  have h_poly_decomp : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [h_p_def]
    congr 1
    funext v
    unfold finite_place_sup_norm
    rw [← hY]
  rw [h_poly_decomp] at H_product_rule
  have hP0 : 0 ≤ P := finprod_nonneg fun v => minkowski_bound.finite_place_max_nonneg_minkowski_bound_3 v _
  have valuation_bound_submodule_2 : N ≠ 0 := by
    intro h
    rw [h] at H_product_rule
    simp at H_product_rule
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 valuation_bound_submodule_2
  have h_one_le_n : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have prod_le_exp_sum : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← H_product_rule]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have log_bound_2 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) prod_le_exp_sum
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_one_le_n hP0]
  have hq_inv : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at H_product_rule; simp at H_product_rule)
  have hrel := (main_result_height_axioms_conjunction.2.2.1 F 2 (μ • X) h_basic_bounds).1
  have height_bound_with_discriminant_height_and_lattice_definitions := (main_result_height_axioms_conjunction.2.2.1 F 2 X hX).2
  have h_g_exists := main_result_height_axioms_conjunction.1 F 2 X μ hμ
  have finrank_pos_2 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h_log_height_eq : Real.log (height_product_height_and_lattice_definitions (μ • X)) = d * degree_weight_finsupp X := by
    rw [← h_g_exists]
    unfold degree_weight_finsupp
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [two_element_sup_norm_equals_max_theorem]
    rfl
  have floor_log_pos : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact minkowski_bound.infinite_place_max_positive w _ h_basic_bounds
  have h_height_prod : height_product_height_and_lattice_definitions (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^
      w.mult) * P := by
    unfold height_product_height_and_lattice_definitions
    rw [h_p_def]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, log_bound_2, height_bound_with_discriminant_height_and_lattice_definitions, fun w => by
      rw [← hm]; exact bound_monotone_exponent w, ?_⟩
  have h_prod_pos : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (floor_log_pos w) _
  have hsplit : Real.log (height_product_height_and_lattice_definitions (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' :
          F)))) + Real.log P := by
    rw [h_height_prod, Real.log_mul h_prod_pos.ne' hq_inv.ne',
      Real.log_prod (fun w _ => (pow_pos (floor_log_pos w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have log_witness_bound : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end place_value_bounds

set_option maxHeartbeats 1000000 in
open place_value_bounds in
theorem main_result_instance_polynomial_system_degree_bounds_3 : two_element_gcd_decomposition := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, log_bound_2, height_bound_with_discriminant_height_and_lattice_definitions, bound_monotone_exponent, hsum⟩ :=
    number_field_element_norm_bound d hd ξ₁ ξ₂ hξ
  set h := degree_weight_finsupp (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with h_sum_eq_5
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have quad_eq_three_q : 1 ≤ s0 := by
    have := Real.log_nonneg (minkowski_bound.discriminant_abs_ge_one (K := F))
    linarith
  have moller_column_decomposition : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : exponential_error_bound_height_and_lattice_definitions F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [exponential_error_bound_height_and_lattice_definitions, error_bound_coefficient]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with h_c_def_3
  have c_pos : 0 < C := by positivity
  have h_one_le_n : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have prod_le_exp_sum : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 log_bound_2
  have gen_eq_x : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have h_a_ne_zero : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ gen_eq_x
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with matrix_def_proof
  have m_pos_x : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 h_a_ne_zero) (le_max_left _ _)
  have analytic_at_m : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have h_a_le_m : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have m_upper_bound : ∀ w, M w ≤ Real.exp (h + C * s0) := bound_monotone_exponent
  have ideal_restriction_norm_bound : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := place_value_lower_bound d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (m_pos_x w) (m_upper_bound w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have h_bound_90sb : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (m_pos_x w)]
    exact Real.exp_le_exp.2 (ideal_restriction_norm_bound w)
  obtain ⟨pair_element, j_eq_j_prime, cone_satisfaction⟩ := unit_existence_for_update d hd (a : F) (a' : F) m_pos_x
  set cc : 𝓞 F := a' + (pair_element : 𝓞 F) * a with h_cc_def
  have h_cc_eq : (cc : F) = a' + (pair_element : F) * a := by rw [h_cc_def]; push_cast; ring
  have place_bound : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [h_cc_eq]; exact cone_satisfaction w
  have h_cc_positive : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (m_pos_x
      w) c_pos) (place_bound w)
  have h_cc_ne_zero : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (h_cc_positive w)
  have h_const_rank : cc ≠ 0 := fun h => h_cc_ne_zero (by rw [h]; simp)
  have h_pair_le_d : (pair_element : ℝ) ≤ d := by exact_mod_cast j_eq_j_prime
  have place_bound_2 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [h_cc_eq]
    calc w ((a' : F) + pair_element * a) ≤ w (a' : F) + w ((pair_element : F) * a) := infinite_place_add_le w _ _
      _ = w (a' : F) + pair_element * w (a : F) := by rw [map_mul, infinite_place_nat_eq_place_value_bounds]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), analytic_at_m w, h_a_le_m w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * pair_element, c₁, by rw [← hc, h_cc_def]; ring⟩
  have h_linear_combination : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, theta_matrix_eq, hβ⟩ := integral_element_approximation_2 d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => real_place_embedding_imag_zero_place_value_bounds hw _)
  have hK : ((two_d_times_d_plus_one d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [two_d_times_d_plus_one]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with h_k_def
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, theta_matrix_eq⟩, rfl⟩
  have h_main_bound_2 : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, squared_polynomial_bound⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * pair_element) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * pair_element) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [squared_polynomial_bound]
    rw [h_cc_eq, ha, ha'] at h_linear_combination
    linear_combination h_linear_combination
  have s_ne_zero : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ h_cc_ne_zero]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination h_linear_combination
  have h_t_eq : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have h_exp_lower_bound : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have h_exponential_error_bound : C * s0 ≤ exponential_error_bound_height_and_lattice_definitions F d := by rw [hS, h_c_def_3]; nlinarith
  have error_bound_height : C * s0 + d ≤ exponential_error_bound_height_and_lattice_definitions F d := by rw [hS, h_c_def_3]; nlinarith
  have h_linear_bound : K * s0 + d + C * s0 ≤ exponential_error_bound_height_and_lattice_definitions F d := by rw [hS, h_c_def_3, h_k_def]; nlinarith
  have h_error_bound : (K + C) * s0 + (2 * d + 2) ≤ exponential_error_bound_height_and_lattice_definitions F d := by rw [hS, h_c_def_3, h_k_def]; nlinarith
  have h_error_bound_3 : (d : ℝ) * (C * s0) ≤ exponential_error_bound_height_and_lattice_definitions F d := by rw [hS, h_c_def_3]; nlinarith
  have hS0 : 0 ≤ exponential_error_bound_height_and_lattice_definitions F d := le_trans (by positivity) h_exponential_error_bound
  have hA : 0 ≤ h + exponential_error_bound_height_and_lattice_definitions F d := by linarith
  have h_place_bound_6 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := place_bound_2 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul h_exp_lower_bound (m_upper_bound w) (m_pos_x w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have h_det_norm_lower_bound : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], height_bound_monomial_system.log_house x ≤ h + exponential_error_bound_height_and_lattice_definitions F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine val_le_log_bound _ hA fun w => ?_
      exact (analytic_at_m w).trans ((m_upper_bound w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine val_le_log_bound _ hA fun w => ?_
      exact (h_place_bound_6 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine val_le_log_bound _ hA fun w => ?_
      rw [s_ne_zero, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (h_main_bound_2 w) (h_place_bound_6 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + exponential_error_bound_height_and_lattice_definitions F d) := Real.exp_le_exp.2 (by linarith)
    · refine val_le_log_bound _ hA fun w => ?_
      rw [h_t_eq]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have iterated_tower_bounds_2 : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (h_main_bound_2 w) ((analytic_at_m w).trans (m_upper_bound w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have analytic_approx : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, infinite_place_nat_eq_place_value_bounds, div_le_iff₀ (h_cc_positive w)]
        have spectrum_map_comp : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [h_c_def_3]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul spectrum_map_comp prod_le_exp_sum (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [h_k_def, h_c_def_3]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := place_bound w
          rw [div_le_iff₀ c_pos] at this
          linarith [h_bound_90sb w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 c_pos
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) *
             a) :=
            infinite_place_sub_le w _ _
        _ ≤ E + E := add_le_add analytic_approx iterated_tower_bounds_2
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + exponential_error_bound_height_and_lattice_definitions F d) := Real.exp_le_exp.2 (by linarith)
  have h_valuation_bound : height_bound_monomial_system.log_house g ≤ max (height_bound_monomial_system.log_house ξ₁) (height_bound_monomial_system.log_house ξ₂) + exponential_error_bound_height_and_lattice_definitions F d := by
    set L := max (height_bound_monomial_system.log_house ξ₁) (height_bound_monomial_system.log_house ξ₂) with hL
    have l_pos : 0 ≤ L := le_trans (log_house_nonneg ξ₁) (le_max_left _ _)
    refine val_le_log_bound _ (by linarith) fun w => ?_
    have h_weight_lt : 0 < w μ := w.pos_iff.2 hμ
    have h_apply_3 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((infinite_place_bound_by_exp w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((infinite_place_bound_by_exp w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have h_sup_w_pos : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [matrix_def_proof, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ h_weight_lt.le).symm
    have h_approx_bound_5 : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [h_sup_w_pos, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, infinite_place_nat_eq_place_value_bounds]
      rw [e]
      exact mul_le_mul prod_le_exp_sum h_apply_3 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have rho_edge_bound : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (h_bound_90sb w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(m_pos_x w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) h_approx_bound_5 (Real.exp_pos _) rho_edge_bound
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + exponential_error_bound_height_and_lattice_definitions F d) := Real.exp_le_exp.2 (by linarith)
  have log_norm_bound : (d : ℝ) * h - exponential_error_bound_height_and_lattice_definitions F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have prod_place_norm : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← prod_place_norm, Real.log_prod (fun w _ => (pow_pos (h_cc_positive w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (m_pos_x w).ne' c_pos.ne']
      exact Real.log_le_log (div_pos (m_pos_x w) c_pos) (place_bound w)
    have local_smoothness : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, local_smoothness]
    have h_log_bound_21 : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos c_pos
      rw [h_c_def_3] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ exponential_error_bound_height_and_lattice_definitions F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left h_log_bound_21 (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), pair_element, j_eq_j_prime, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, h_const_rank, h_det_norm_lower_bound, h_valuation_bound, log_norm_bound⟩
  · unfold bounded_height_framework.negation_vector
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right h_one_le_n]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + pair_element * ξ₁) = (g : F) * cc := by
      rw [h_cc_eq, ha, ha']
      linear_combination (-((ξ₂ : F) + pair_element * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
