module
public import Proofs.growth_function_iterates
public import Proofs.transcendence_degree_height_2
public import Proofs.valuation_subring_closure

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_valuation_framework bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace main_lift_implication

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem grows_at_least_b_plus_two (hG : admissible_growth a G) (i b : ℕ) : a + G^[i] b + 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.c_plus_8_le_C _

theorem bound_from_polynomial_evaluation (hG : admissible_growth a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {b : ℕ}
    (hb : 2 ≤ b) {c : MvPolynomial (Fin n) ℤ} (hc : bounded_height_number_field_structure b c) : bounded_dependence_with_constant (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Fin n) b b 0 0
  have h1 : bounded_height_number_field_structure b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  refine (hG.field K n z hz hn).quot b (Fin n) z (aeval z c) ?_
    (fun l => evaluation_divisibility_monotone hb (height_bound_valuation_framework.main_lift_implication.base_case_size_bound z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩
  rw [Fintype.card_fin]
  exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))

theorem height_composition_bound (hG : admissible_growth a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {B : ℕ}
    (hB : 2 ≤ B) {y x : K} (hy : bounded_dependence_with_constant B z y) (hx : bounded_rational_expression B (fun o : Option (Fin n) => o.elim y z) x) :
    bounded_dependence_with_constant (G B) z x := by
  refine (hG.field K n z hz hn).quot B (Option (Fin n)) _ x ?_ (fun l => ?_) hx
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right hn 1).trans ((by omega : a + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _))
  · cases l with
    | none => exact hy
    | some j => exact evaluation_divisibility_monotone hB (height_bound_valuation_framework.main_lift_implication.base_case_size_bound z j)

theorem bound_division_by_tuple_element (hG : admissible_growth a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : bounded_dependence_with_constant b z x) : bounded_dependence_with_constant (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, unique_derivation_implies_homogeneous_irreducibility, -⟩ := hG.height_closed_under_ring_ops (height_bound_valuation_framework.main_lift_implication.cone_mk z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hG.height_closed_under_ring_ops (height_bound_valuation_framework.main_lift_implication.cone_mk z hz) (G b) (z i) (z i) (unique_derivation_implies_homogeneous_irreducibility i) (unique_derivation_implies_homogeneous_irreducibility i)
  have hb : b ≤ G (G b) := hG.le_iterate_self 2 b
  obtain ⟨-, hmul, -⟩ := hG.height_closed_under_ring_ops (height_bound_valuation_framework.main_lift_implication.cone_mk z hz) (G (G b)) x (z i)⁻¹
    (evaluation_divisibility_monotone hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem iterate_three_divides_ratio (hG : admissible_growth a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : bounded_dependence_with_constant b z x) : bounded_dependence_with_constant (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, unique_derivation_implies_homogeneous_irreducibility, -⟩ := hG.height_closed_under_ring_ops (height_bound_valuation_framework.main_lift_implication.cone_mk z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hG.height_closed_under_ring_ops (height_bound_valuation_framework.main_lift_implication.cone_mk z hz) (G b) (z i) x⁻¹ (unique_derivation_implies_homogeneous_irreducibility i) hinv
  rw [div_eq_mul_inv]
  exact evaluation_divisibility_monotone (hG.mono (hG.le_iterate_self 1 (G b))) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem division_by_tuple_element_in_subring (hG : admissible_growth a G) (hz : AlgebraicIndependent ℚ z) (hD : dual_derivations_lift_preservation_main_theorems D z) {b : ℕ}
    (h_nonzero_points_sum : ∀ x ∈ O, bounded_dependence_with_constant (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : bounded_dependence_with_constant b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have h_x_ne_zero : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _
      (height_bound_valuation_framework.main_lift_implication.valuation_mul_lt_one_mv_poly_coefficient_bounds hxv (h_nonzero_points_sum _ hu (iterate_three_divides_ratio hG hz i hx) i))
      (height_bound_valuation_framework.main_lift_implication.valuation_mul_lt_one_mv_poly_coefficient_bounds hu1 (h_nonzero_points_sum x h_x_ne_zero (evaluation_divisibility_monotone (hG.le_iterate_self 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem main_conclusion_at_iterate (hG : admissible_growth a G) (h_finite_dim_field : valuation_polynomial_factorization_lift_preservation_main_theorems) (hT : IsTranscendenceBasis ℚ z) (hn : n ≤ a)
    (hD : dual_derivations_lift_preservation_main_theorems D z) (hc : rationals_and_elements_in_valuation_subring O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_nonzero_points_sum : ∀ x ∈ O, bounded_dependence_with_constant (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : uniformly_small_element h O z i := by
  have hz : AlgebraicIndependent ℚ z := hT.1
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra kernel_nonzero
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (height_bound_valuation_framework.main_lift_implication.aeval_fin_bot_in_adjoin hc (modMonomial c (Finsupp.single i 1)))) kernel_nonzero
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_selector_def, hpd⟩ :=
      h_finite_dim_field K O n h z _ hc hr0 (height_bound_valuation_framework.main_lift_implication.modMonomial_preserves_degree_bound i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact height_bound_valuation_framework.main_lift_implication.modMonomial_removes_variable c j hj
    have hx : bounded_dependence_with_constant (G (h * h + h + 2)) z (aeval z p) :=
      bound_from_polynomial_evaluation hG hT hn (by omega) (poly_degree_monotone_algebraic_independence_bounding (by omega) hp)
    have hq := division_by_tuple_element_in_subring (i := i) hG hz hD h_nonzero_points_sum h_selector_def hx
    have hd := h_nonzero_points_sum _ hq (bound_division_by_tuple_element hG hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp [hz.ne_zero i]
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← height_bound_valuation_framework.main_lift_implication.derivation_option_polynomial_evaluation hD j p, heq] at hpd
    exact (height_bound_valuation_framework.main_lift_implication.valuation_mul_lt_one_mv_poly_coefficient_bounds hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by
    rw [hr1]; exact height_bound_valuation_framework.main_lift_implication.valuation_mul_lt_one_mv_poly_coefficient_bounds hi (height_bound_valuation_framework.main_lift_implication.aeval_fin_bot_in_adjoin hc _)), hr1]

end main_lift_implication

open bounded_height_framework.transcendence_degree_height_bounds.main_lift_implication in
theorem seven_hypotheses_prop_chain : main_lift_implication := by
  intro h_finite_dim_field h_extra_hypothesis_7 witness_exists_3 h_weight_le_submodule hAD intro_hypothesis_8 comp_matrix_eq a G G' matrix_reduction symplectic_faithful g K _ _ O n z D i h_deformation hD hc hi h_nonzero_points_sum
  have hG : admissible_growth a G := matrix_reduction.1
  have hT : IsTranscendenceBasis ℚ z := h_deformation.1
  have hn : n ≤ a := h_deformation.2.1
  have hz : AlgebraicIndependent ℚ z := hT.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have A_triple_iterated_Ackermann : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.iterate_monotone_teichmuller_lift_construction_3 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, bounded_dependence_with_constant (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_nonzero_points_sum x hx (evaluation_divisibility_monotone ((A_triple_iterated_Ackermann hm).trans (matrix_reduction.2 g)) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := symplectic_faithful g K n z h_deformation
  have h_main_4 := fun k => comp_matrix_eq K n (G g) k z D i y W hD hgen hW
  have term_rlfrrq : 2 ≤ G g := (hG.c_plus_8_le_C g).trans' (by omega)
  have hg1 : G g ≤ a + G^[1] g := Nat.le_add_left _ _
  have h4 : 4 * G g ≤ G^[2] g := by
    have h : 4 * (G g * 0 + G g + 0 + 1) ≤ G^[2] g := hG.iterate_bound_sum_product hg1 (Nat.zero_le _)
    omega
  have hN : G (4 * G g) ≤ G^[3] g := hG.iterate_bound_apply_g h4
  have hde : bounded_dependence_with_constant (G (4 * G g)) z (eval_poly_at_point_lift_preservation_main_theorems z y W.derivative) :=
    height_composition_bound hG hT hn (by omega) (evaluation_divisibility_monotone (by omega) hy) (h_main_4 0).2
  have homogeneous_poly_deriv_at_zero : ∀ k ≤ G (4 * G g) + 1, bounded_dependence_with_constant (G^[7] g) z ((D i)^[k] y) := by
    intro k hk
    have im_lower_bound_relaxation : a + G^[3] g + 2 ≤ G^[4] g := grows_at_least_b_plus_two hG 3 g
    have h_iterated_ackermann : G g ≤ G^[4] g := A_triple_iterated_Ackermann (m := 1) (m' := 4) (by norm_num)
    have h_g4_le_a : G g ≤ a + G^[4] g := h_iterated_ackermann.trans (Nat.le_add_left _ _)
    have tk_plus_one_le : k + 1 ≤ a + G^[4] g := by omega
    have h5 : 4 * (G g * (k + 1) + G g + (k + 1) + 1) ≤ G^[5] g := hG.iterate_bound_sum_product h_g4_le_a tk_plus_one_le
    have reduction_coordinate_height_dichotomy : (2 * (G g + k + 1)) ^ 4 ≤ G^[6] g := hG.two_pow_q_le_C (by omega)
    have t_pow_bound : 30 * (G g + k + 1) ^ 3 ≤ (2 * (G g + k + 1)) ^ 4 := by
      have ht : 2 ≤ G g + k + 1 := by omega
      generalize G g + k + 1 = t at ht ⊢
      calc 30 * t ^ 3 ≤ 16 * t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * t) ^ 4 := by ring
    have h7 : G (30 * (G g + k + 1) ^ 3) ≤ G^[7] g := hG.iterate_bound_apply_g (t_pow_bound.trans reduction_coordinate_height_dichotomy)
    have hX : G g + k + 1 ≤ 30 * (G g + k + 1) ^ 3 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact evaluation_divisibility_monotone h7 (height_composition_bound hG hT hn (by omega) (evaluation_divisibility_monotone (by omega) hy) (h_main_4 k).1)
  have h_pos_zero_two : G^[3] (G (G^[7] g * G^[7] g + G^[7] g + 2)) ≤ G^[12] g := by
    have h1 : 4 * (G^[7] g * G^[7] g + G^[7] g + G^[7] g + 1) ≤ G^[8] g :=
      hG.iterate_bound_sum_product (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have h2 : G (G^[7] g * G^[7] g + G^[7] g + 2) ≤ G^[9] g := hG.iterate_bound_apply_g (by omega)
    have e : G^[3] (G^[9] g) = G^[12] g := (Function.iterate_add_apply G 3 9 g).symm
    exact (hG.mono.iterate 3 h2).trans e.le
  have h_uniformly_small : uniformly_small_element (G^[7] g) O z i :=
    main_conclusion_at_iterate hG h_finite_dim_field hT hn hD hc hi fun x hx hs => star 12 (by norm_num) x hx (evaluation_divisibility_monotone h_pos_zero_two hs)
  obtain ⟨O', term_qtpzne, hunit⟩ := h_weight_le_submodule K O n z i hz hc hi
  have hc' : rationals_and_elements_in_valuation_subring O' z := (term_qtpzne 0).1
  have step : ∀ a ∈ O, bounded_dependence_with_constant (G^[7] g) z a → a ∈ O' := fun a ha hs =>
    height_bound_valuation_framework.main_lift_implication.valuation_subring_comparison h_extra_hypothesis_7 hz h_uniformly_small hc' hunit ha hs
  have h_key_input : y ∈ O := height_bound_valuation_framework.main_lift_implication.monic_poly_small_valuation_implies_T_in_W (aeval z).toRingHom
    (fun r => height_bound_valuation_framework.main_lift_implication.aeval_fin_bot_in_adjoin hc r) hgen.1 (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have iterate_mem_o : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_key_input
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 7 (by norm_num) _ (ih (by omega)) (homogeneous_poly_deriv_at_zero k (by omega)) i
  have g_iterated_bound : G g ≤ G^[7] g := A_triple_iterated_Ackermann (m := 1) (by norm_num)
  have h_y_in : y ∈ O' := step y h_key_input (evaluation_divisibility_monotone g_iterated_bound hy)
  have h_deriv_eval_mem : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    height_bound_valuation_framework.main_lift_implication.eval₂_mem (aeval z).toRingHom
      (fun r => height_bound_valuation_framework.main_lift_implication.aeval_fin_bot_in_adjoin hc' r) W.derivative h_y_in
  have hquot := (witness_exists_3 K O' n (G (4 * G g)) z i _ hz (term_qtpzne _) hde hgen.2.2.1).1 h_deriv_eval_mem
  refine ⟨O', hAD K O' n z i hzi term_qtpzne,
    intro_hypothesis_8 K O' n (G (4 * G g)) z D i y W hT hD term_qtpzne hgen hquot (fun k hk => step _ (iterate_mem_o k hk) (homogeneous_poly_deriv_at_zero k hk)),
    fun x hx => ⟨fun h_x_ne_zero => step x h_x_ne_zero (evaluation_divisibility_monotone (hG.le_iterate_self 7 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := division_by_tuple_element_in_subring hG hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (evaluation_divisibility_monotone (A_triple_iterated_Ackermann (by norm_num)) (bound_division_by_tuple_element hG hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact height_bound_valuation_framework.main_lift_implication.valuation_mul_lt_one_mv_poly_coefficient_bounds (term_qtpzne 0).2.1 hq'

end bounded_height_framework.transcendence_degree_height_bounds
