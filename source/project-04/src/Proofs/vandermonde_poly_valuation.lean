import Proofs.valuation_pair_construction
import Proofs.transcendence_basis_eval
import Proofs.algebraic_independence_growth
import Proofs.degree_bound_growth_iterate
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open diophantine_approximation_height_bounds MvPolynomial NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates
open bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds (denominator_product_formula pair_size_bound)

variable {d : ℕ}

private def var_or_zero (a : Fin (d + 2)) : MvPolynomial (Fin (d + 1)) ℤ := Fin.cases 0 X a

variable (d) in
private def boundary_data : MvPolynomial (Fin (d + 1)) ℤ := ∏ p ∈ Finset.univ.offDiag, (var_or_zero p.1 - var_or_zero p.2)

private theorem vandermonde_is_homogeneous :
    (boundary_data d).IsHomogeneous (∑ _ ∈ (Finset.univ : Finset (Fin (d + 2))).offDiag, 1) :=
  have h : ∀ a : Fin (d + 2), (var_or_zero a).IsHomogeneous 1 :=
    Fin.cases (isHomogeneous_zero _ _ _) fun b => isHomogeneous_X _ b
  IsHomogeneous.prod _ _ _ fun p _ => (h p.1).sub (h p.2)

private theorem vandermonde_aeval_eval {F : Type} [CommRing F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) :
    aeval (y ∘ Fin.succ) (boundary_data d) = ∏ p ∈ Finset.univ.offDiag, (y p.1 - y p.2) := by
  have h : ∀ a, aeval (y ∘ Fin.succ) (var_or_zero a) = y a := Fin.cases (by simp [var_or_zero, h₀]) fun b => by simp [var_or_zero]
  simp [boundary_data, h]

private theorem vandermonde_satisfies_property : main_estimates_and_descent ((d + 2) * (d + 2) * 2) (boundary_data d) := by
  have h : ∀ a : Fin (d + 2), main_estimates_and_descent 1 (var_or_zero a) :=
    Fin.cases (bounded_poly_closure_properties_holds _ Unit 1 1 0 0).2.1 (bounded_poly_closure_properties_holds _ Unit 1 1 0 0).2.2.1
  refine poly_degree_monotone_algebraic_independence_bounding ?_ ((bounded_poly_closure_properties_holds _ _ 2 2 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun p _ => ?_).2
  · simp [Finset.offDiag_card]
  · rw [sub_eq_add_neg]
    exact (bounded_poly_closure_properties_holds _ Unit 1 1 _ _).2.2.2.2.2.1 (h _) ((bounded_poly_closure_properties_holds _ Unit 1 1 _ 0).2.2.2.2.1 (h _))

private theorem shifted_coordinate_polynomial_nonzero (X : transcendence_basis_structure d) : aeval (X.y ∘ Fin.succ) (boundary_data d) ≠ 0 := by
  rw [vandermonde_aeval_eval X.zero]
  exact Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (X.injective.ne (Finset.mem_offDiag.1 hp).2.2)

private theorem valuation_subring_poly_house_criterion (X : transcendence_basis_structure d) (O : ValuationSubring X.K) (hO : ∀ q : ℚ, (q : X.K) ∈ O) (c : X.K)
    (hx : ∀ i : Fin (d + 1), X.y i.succ / c ∈ O)
    (h : O.valuation (aeval (fun i : Fin (d + 1) => X.y i.succ / c) (boundary_data d)) = 1) : X.good_function_structure_probabilistic_independence_bounds O := by
  have mem : ∀ a, X.y a / c ∈ O := Fin.cases (by simp [X.zero]) hx
  rw [show (fun i : Fin (d + 1) => X.y i.succ / c) = (fun a => X.y a / c) ∘ Fin.succ from rfl,
    vandermonde_aeval_eval (by simp [X.zero]), map_prod, Finset.prod_eq_one_iff_of_le_one' fun p _ =>
      (O.valuation_le_one_iff _).2 (O.toSubring.sub_mem (mem _) (mem _))] at h
  have hc : O.valuation c = 1 := by simpa [X.zero, X.one] using h (1, 0) (by simp)
  refine ⟨⟨hO, fun a => ?_⟩, fun a b hab => ?_⟩
  · have := (O.valuation_le_one_iff _).2 (mem a)
    rwa [map_div₀, hc, div_one, O.valuation_le_one_iff] at this
  · simpa [← sub_div, hc] using h (a, b) (by simpa using hab)

private theorem finite_place_membership_via_valuation_inequality {F : Type} [Field F] [NumberField F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) (h₁ : y 1 = 1)
    (w : FinitePlace F) (b : Fin (d + 1)) (e : ℕ) (h : w (aeval (y ∘ Fin.succ) (boundary_data d)) < w (y b.succ) ^ e) :
    w ∈ minimal_difference_places y := by
  by_contra hw
  simp only [minimal_difference_places, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hw
  have one : ∀ i j, i ≠ j → w (y i - y j) = 1 := fun i j hij => le_antisymm
    (by simpa [h₀, h₁] using hw 1 0 i j one_ne_zero) (by simpa [h₀, h₁] using hw i j 1 0 hij)
  have hb : w (y b.succ) = 1 := by simpa [h₀] using one b.succ 0 (Fin.succ_ne_zero b)
  rw [vandermonde_aeval_eval h₀, map_prod, Finset.prod_eq_one fun p hp => one _ _ (Finset.mem_offDiag.1 hp).2.2, hb] at h
  simp at h

private theorem combined_construction (count : height_bound_specialization.bad_place_height_formula) (fiber_sum_bound_chart_section_projection : adelic_structure.conductor_properties_conjecture) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (f_is_additive : size_bound_class.entropy_admissibility G) (small : degree_balance_existence G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (dominance_via_pointwise_bounds : height_bound_valuation_framework.approximation_teichmuller e err)
    {g : ℕ} (X : transcendence_basis_structure d) (hy : X.good_tuple_structure_truncated_gauge_approximation g X.y) : ∃ m : ℕ, 0 < m ∧ ∀ (F : Type) [Field F] [NumberField F]
      (y : Fin (d + 2) → F), Function.Injective y → val_in_adjoin X.y y →
      bounded_algebraic_dependence (e (G^[5] g) (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        sum_log_abs_norm_places (minimal_difference_places y) / finrank ℚ F + err (G^[5] g) m (finrank ℚ F) (Real.log |(discr F : ℝ)|) / m := by
  classical
  obtain ⟨m, j, f, hm, h_m_le_j, hgm, hf, hsize, group_convolution_form⟩ := small g d X hy
  refine ⟨m, hm, fun F _ _ y hinj hspec => ?_⟩
  set P := X.to_pair vandermonde_is_homogeneous (shifted_coordinate_polynomial_nonzero X) with h_p_def_3
  have hd : d + 2 ≤ G^[0] g := hy.1
  have hP : ∀ i, 2 ≤ i → pair_good_condition (G^[i] g) P X.index := fun i hi => X.for_pair_pair_valuation_construction_2 _ _
    ⟨hG.up hd (Nat.zero_le i), fun a => evaluation_divisibility_monotone (hG.le_iterate_self i g) (hy.2 a)⟩ (poly_degree_monotone_algebraic_independence_bounding
      (hG.up (hG.entropy_subadditive (hG.entropy_subadditive hd hd) (hG.up (le_trans (by omega) hd) (Nat.zero_le 1))) hi) vandermonde_satisfies_property)
  have hm₁ : m + j ≤ G^[1] g := h_m_le_j
  have X_is_unit := fun {σ : Type} (i : σ) => (bounded_poly_closure_properties_holds σ Unit 1 1 0 0).2.2.1 i
  have height_pow_approximation_height_integral := fun {σ : Type} {s : ℕ} {p : MvPolynomial σ ℤ} => (bounded_poly_closure_properties_holds σ Unit s s p 0).2.2.2.2.2.2.2.1
  have height_mul_approximation_height_integral := fun {σ : Type} {s t : ℕ} {p q : MvPolynomial σ ℤ} => (bounded_poly_closure_properties_holds σ Unit s t p q).2.2.2.2.2.2.1
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.n, P.x ∘ X.index, (hP 2 le_rfl).2.1⟩
  have hquot : ∀ i, bounded_rational_expression (G^[5] g) P.x (P.x i ^ j * f / P.determinant_ratio (P.x ∘ X.index) ^ m) := fun i => by
    have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp
    have h₄ : bounded_dependence_with_constant (G (G^[3] g)) E.y (P.x i ^ j * f / P.determinant_ratio (P.x ∘ X.index) ^ m) := by
      refine (f_is_additive.2.1 E _ (Option (Fin (d + 1)))).1 (fun o => o.elim f P.x) _ ?_
        ⟨MvPolynomial.X (some i) ^ j * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.index c))) ^ m, 1,
          ?_, ?_, by simp, ?_⟩
      · rintro (_ | b)
        · change bounded_dependence_with_constant _ ((X.y ∘ Fin.succ) ∘ X.index) f
          rw [X.index_compose_succ_eq_T]
          exact evaluation_divisibility_monotone (hG.up (i := 1) le_rfl (by norm_num)) hsize
        · exact (hP 3 (by norm_num)).2.2.1 b
      · refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_mul_approximation_height_integral (height_mul_approximation_height_integral (height_pow_approximation_height_integral (X_is_unit _) j) (X_is_unit _)) (height_pow_approximation_height_integral
          ((bounded_poly_closure_properties_holds _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => X_is_unit _).2 m))
        refine hG.c_plus_8_le_C (hG.up (le_trans (by omega) hm₁) (by norm_num)) (hG.entropy_subadditive (le_trans (by omega) hm₁) ?_)
        simpa using hG.up (hn.trans hd) (Nat.zero_le 1)
      · exact poly_degree_monotone_algebraic_independence_bounding (Nat.zero_le _) (by simpa using height_pow_approximation_height_integral (X_is_unit none) 0)
      · simp [denominator_product_formula (X.for_pair_pair_valuation_construction_3 _ (shifted_coordinate_polynomial_nonzero X)), P]
    rw [Function.iterate_succ_apply' G 4]
    rw [← Function.iterate_succ_apply' G 3] at h₄
    exact f_is_additive.2.2.2.2.1 E _ _ P.x _ ⟨by simpa [E] using (pair_size_bound (hP 4 (by norm_num))).1,
      by simpa using (pair_size_bound (hP 4 (by norm_num))).2, (hP 4 (by norm_num)).2.2.1⟩ h₄ (P.adjoin_eq_top_3.ge trivial)
  have log_height_division_bound : ∀ i, height_bound_valuation_framework.valuation_ring_condition_height_bound_valuation_framework P m 0 (P.x i ^ j * f) := fun i O b hO hx => by
    obtain ⟨u, hu, hle⟩ := group_convolution_form i.succ O hO
    have kernel_nonzero : multiplicity_limsup X.D u ≠ 0 := fun h => by
      simp [transcendence_basis_structure.Le, h, hm.ne', hf, X.y_succ_nonzero] at hle
    refine ⟨u, by rwa [X.eq_D], ?_, fun ⟨_, h⟩ => hu (valuation_subring_poly_house_criterion X O hO.1 _ hx h)⟩
    rw [X.eq_D, pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  have h₀ : y 0 = 0 := by simpa using hspec (MvPolynomial.X 0) (by simp [X.zero])
  have h₁ : y 1 = 1 := by
    have h := hspec (MvPolynomial.X 1 - 1) (by simp [X.one])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  refine (dominance_via_pointwise_bounds (G^[5] g) P X.index m 0 (d + 1) _ (fun i => MvPolynomial.X i ^ j) f⁻¹
    ⟨hP 5 (by norm_num), hG.up (hG.c_plus_8_le_C (i := 1) (by omega) (hG.up (le_trans (by omega) hd) (by norm_num)))
      (by norm_num), hquot⟩ log_height_division_bound
    (fun i => poly_degree_monotone_algebraic_independence_bounding (hG.up (le_trans (by omega) hm₁) (by norm_num)) (height_pow_approximation_height_integral (X_is_unit i) j))
    (fun i => by simp [mul_comm, hf]) F (y ∘ Fin.succ)
    (fun p hp => by simpa [aeval_rename] using hspec (rename Fin.succ p) (by rwa [aeval_rename]))).imp
    (by rw [X.index_compose_succ_eq_T]; exact id) fun h => ?_
  have htail : logHeight (y ∘ Fin.succ) = logHeight y := by
    rw [← logHeight_cons_zero]
    congr 1
    exact funext (Fin.cases h₀.symm fun _ => rfl)
  have house_pow_le_pow_house : logHeight (fun i => aeval (y ∘ Fin.succ) (MvPolynomial.X i ^ j : MvPolynomial (Fin (d + 1)) ℤ)) =
      j * logHeight y := by
    rw [← htail, ← logHeight_pow]
    congr 1
    ext i
    simp
  have hr : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_factorization_11 : P.defect_sum (y ∘ Fin.succ) ≤ sum_log_abs_norm_places (minimal_difference_places y) / finrank ℚ F := by
    rw [(count P F _).1]
    refine div_le_div_of_nonneg_right ((fiber_sum_bound_chart_section_projection.1 F {w | height_bound_specialization.bad_finite_place_condition P (y ∘ Fin.succ) w} _).2
      (fiber_sum_bound_chart_section_projection.2.1 F _ y hinj) fun w hw => ?_) hr.le
    obtain ⟨b, hb⟩ := hw 0
    exact finite_place_membership_via_valuation_inequality h₀ h₁ w b _ hb
  rw [house_pow_le_pow_house, htail, mul_div_assoc] at h
  have ht : 0 ≤ logHeight y / finrank ℚ F := div_nonneg (logHeight_nonneg y) hr.le
  generalize logHeight y / finrank ℚ F = t at h ht
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hj : m * (1 - 1 / (g + 1) : ℝ) ≤ j := by
    have : (g : ℝ) * m ≤ (g + 1) * j := by exact_mod_cast hgm
    rw [one_sub_div hg.ne', ← mul_div_assoc, div_le_iff₀ hg]
    linarith
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ m * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le hg (by exact_mod_cast Nat.succ_le_succ (hG.le_iterate_self 5 g))).trans
      (le_mul_of_one_le_left (by positivity) hm')
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), show (2 / (g + 1) : ℝ) = 2 * (1 / (g + 1)) by ring]
  have a₁ := mul_le_mul_of_nonneg_right hj ht
  have a₂ := mul_le_mul_of_nonneg_right hε ht
  have a₃ := mul_le_mul_of_nonneg_left h_factorization_11 (zero_le_one.trans hm')
  push_cast at h
  nlinarith

theorem lift_preserves_good_growth_bound : lift_preserves_good_growth_with_bound := by
  intro count fiber_sum_bound_chart_section_projection G₀ G G' le hL f_is_additive small
  have hG := hL.1
  refine ⟨fun v g d X hy F _ _ y hinj hspec => ?_, fun v g d X hy F _ _ y hinj hspec => ?_⟩ <;>
    obtain ⟨m, hm, h⟩ := combined_construction count fiber_sum_bound_chart_section_projection hG f_is_additive small v X hy <;>
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  · have hb : G₀ (G^[5] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := (le _).trans (hL.le (hG.iterate_bound_apply_g (hG.c_plus_8_le_C
      (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_self 5 _)))) (by norm_num))
    refine (h F y hinj hspec).imp (eval_vanishes_monotone hb) fun h => h.trans (add_le_add le_rfl ?_)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    exact add_le_add le_rfl ((div_le_self (by positivity) hm').trans (Nat.cast_le.2 hb))
  · have hb : G₀ (G^[5] g) ≤ G' g := (le _).trans (hL.le (hG.iterate_bound_apply_g le_rfl) (by norm_num))
    refine (h F y hinj hspec).imp (eval_vanishes_monotone hb) fun h => h.trans (add_le_add le_rfl ?_)
    have l_nonneg := nonneg_log_discriminant F
    have hr : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    refine (div_le_self (by positivity) hm').trans ?_
    exact mul_le_mul (Nat.cast_le.2 hb) (add_le_add le_rfl (pow_le_pow_right₀ hr hb)) (by positivity) (by positivity)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
