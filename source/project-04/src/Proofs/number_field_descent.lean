import Proofs.projected_gl2_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem main_iteration_to (m0 : galois_analytic_division_framework) (implication_chain : limit_height_properties) (galois_division_valuation : valuation_integral_closure_convergence) (stabilizer_axioms : base_change_height_measure_relations) (pair_descent : pair_descent_existence) (f1 : weighted_summable_submodule) {de : ℕ} (hde : 2 ≤ de)
    {K : Type} [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) {σ σ' : K →+* algebraic_closure_Q_ideal_saturation_main_theorems} (hσ : σ ≠ σ') {a b c e : algebraic_closure_Q_ideal_saturation_main_theorems}
    (kernel_nonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) {X' : Finset K}
    (rel : ∀ x ∈ X', a * σ x * σ' x + b * σ x + c * σ' x + e = 0) {T₀ : Finset (Option K)} (hc : 2 * de < T₀.card)
    (h₀ : ∀ x ∈ T₀, x ∈ X'.image some ∧ mapped_sub f x ∈ X'.image some) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : coprime_homogeneous_pair K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T'.card = T₀.card ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T₀, dynamical_height f x ≤ η * size f) → ∀ x ∈ T', dynamical_height f' x ≤ η * size f' := by
  obtain ⟨C₃, -, implication_chain⟩ := implication_chain de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have ne : ∀ (g : coprime_homogeneous_pair K de) v, v ≠ 0 → g.base_tag_true v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := f1 K algebraic_closure_Q_ideal_saturation_main_theorems σ σ' a b c e X' (by
    have := (card_le_card fun x (hx : x ∈ T₀) => (h₀ x hx).1).trans card_image_le
    omega) kernel_nonzero rel
  obtain ⟨g, -, g₂, g₃⟩ := galois_division_valuation de hde K f u
  let K' := σ.eqLocusField σ'
  have lift : ∀ y ∈ X'.image some, ∃ y' : Option K', y'.map K'.subtype = valuation_ring_structure.to_mv_poly_unit u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    cases h : valuation_ring_structure.to_mv_poly_unit u (some x) with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t, hu x hx t h⟩, rfl⟩
  choose! l hl using lift
  have h_card_image : (T₀.image l).card = T₀.card := card_image_of_injOn fun x hx y hy h =>
    valuation_ring_structure.projected_action_injective u (by rw [← hl x (h₀ x hx).1, ← hl y (h₀ y hy).1, h])
  have comm : ∀ x, mapped_sub g (valuation_ring_structure.to_mv_poly_unit u x) = valuation_ring_structure.to_mv_poly_unit u (mapped_sub f x) := fun x => by
    obtain ⟨c, hc, h⟩ := valuation_ring_structure.kernel_eq_image_pi_smul (valuation_ring_structure.invertible_matrix_mulvec_component_nonzero u (valuation_ring_structure.vector_x_one_ne_zero x))
    rw [mapped_sub, mapped_sub, valuation_ring_structure.projected_action_commutes u (ne f _ (valuation_ring_structure.vector_x_one_ne_zero x)), valuation_ring_structure.to_mv_poly_unit, h, (m0 K de g).2.2.2.2.2.2.2.2,
      valuation_ring_structure.option_to_value_scalar_invariant (pow_ne_zero _ hc), (g₃ _).1]
  obtain ⟨f', hf'⟩ := pair_descent K' K K'.subtype de g (T₀.image l) (by omega) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    exact ⟨l (mapped_sub f x), by rw [hl x (h₀ x hx).1, hl _ (h₀ x hx).2, comm]⟩
  obtain ⟨-, k₂, k₃⟩ := stabilizer_axioms de hde K' K K'.subtype f' g hf'
  refine ⟨K', inferInstance, inferInstance, f', T₀.image l, ?_, h_card_image, fun η hη h x' hx' => ?_⟩
  · have a₁ := finrank_mul_finrank ℚ K' K
    have a₂ : finrank K' K ≠ 1 := fun h => hσ (RingHom.ext fun x => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h x
      have : x = c := by rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact c.2)
    have a₃ : finrank K' K ≠ 0 := fun h => by rw [h] at a₁; omega
    rw [← a₁, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    have a₁ := (k₃ _ (valuation_ring_structure.vector_x_one_ne_zero (l x))).1
    have a₂ : (fun j => K'.subtype (option_to_vector (l x) j)) = option_to_vector ((l x).map K'.subtype) := by
      cases l x <;> funext j <;> fin_cases j <;> simp [option_to_vector]
    rw [a₂, hl x (h₀ x hx).1, valuation_ring_structure.to_mv_poly_unit, (implication_chain K g _ (valuation_ring_structure.invertible_matrix_mulvec_component_nonzero u (valuation_ring_structure.vector_x_one_ne_zero x))).2.2.2.2.2,
      (g₃ _).2 (valuation_ring_structure.vector_x_one_ne_zero x)] at a₁
    have a₃ : fatou_component f (option_to_vector x) ≤ η * size f := h x hx
    rw [g₂] at k₂
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < finrank ℚ K)
    rw [map_eval_eq_eval_map, ← a₁]
    nlinarith [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (finrank ℚ K') : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left k₂ hη]

private theorem parametric_inequality_bound_diophantine_height_inequalities {w s h C : ℝ} (period_matrix_col0 : 1 ≤ w) (hs : 0 ≤ s) (hC : 1 ≤ C) (a : h ≤ w * (s / w ^ 1000)) :
    w ^ 413 * w ^ 9 * h ≤ 2 * C * s := by
  have kronecker_delta_index : 0 < w := by linarith
  have a' : s / w ^ 1000 ≤ s / w ^ 423 := div_le_div_of_nonneg_left hs (pow_pos kronecker_delta_index _) (pow_le_pow_right₀ period_matrix_col0 (by norm_num))
  have a'' := (le_div_iff₀' (pow_pos kronecker_delta_index _)).1 a'
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_left a (pow_pos kronecker_delta_index _).le).trans ?_
  rw [← mul_assoc, ← pow_succ]
  exact a''.trans (le_mul_of_one_le_left hs (by linarith))

private theorem tower_bound_ordering {W : ℕ} (h : 1024 ≤ W) : W ^ 413 ≤ W ^ 670 ∧ 1 ≤ W ^ 670 ∧ W ^ 670 * W * 6 ≤ W ^ 672 ∧
    W ≤ W ^ 672 ∧ W ^ 672 * 3 ≤ W ^ 673 :=
  ⟨Nat.pow_le_pow_right (by omega) (by norm_num), Nat.one_le_pow _ _ (by omega),
    by rw [pow_succ W 671, pow_succ W 670]; exact Nat.mul_le_mul_left _ (by omega), Nat.le_self_pow (by norm_num) _,
    by rw [pow_succ W 672]; exact Nat.mul_le_mul_left _ (by omega)⟩

private theorem fiber_card (analytic_range_cont : fiber_cardinality_bound_main_implication_chains) {de E A W B : ℕ} {K : Type} [Field K] (f : coprime_homogeneous_pair K de) (capped_dyadic_ratio : coprime_homogeneous_pair K E)
    (hde : 1 ≤ de) (hE : 1 ≤ E) (simple_weierstrass_curve : de ≤ W) (E_le_A : E ≤ A) (AB : A * W * 6 ≤ B) (T : Finset (Option K)) {X' : Finset K}
    (hX' : X' ⊆ ((T ∪ T.image (mapped_sub f)).filter fun y => mapped_sub capped_dyadic_ratio y ≠ none).eraseNone)
    (variable_in_iterated_poly_has_degree_one : ((T ∪ T.image (mapped_sub f)).filter fun y => mapped_sub capped_dyadic_ratio y ≠ none).eraseNone.card ≤ X'.card + A) :
    T.card ≤ (T.filter fun x => x ∈ X'.image some ∧ mapped_sub f x ∈ X'.image some).card + B := by
  set T₁ := T ∪ T.image (mapped_sub f) with hT₁
  set bounded_by_m := T₁ \ X'.image some with h_l1_norm_height
  have tower_height_base : bounded_by_m.card ≤ 3 * A := by
    have a₁ : X'.image some ⊆ T₁ := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_eraseNone.1 (hX' hx))).1
    have a₂ := card_sdiff_add_card_eq_card a₁
    rw [card_image_of_injective _ (Option.some_injective K), ← h_l1_norm_height] at a₂
    have a₃ := card_filter_add_card_filter_not (s := T₁) fun y => mapped_sub capped_dyadic_ratio y ≠ none
    have a₄ := analytic_range_cont K _ capped_dyadic_ratio none (T₁.filter fun y => ¬ mapped_sub capped_dyadic_ratio y ≠ none) hE fun y hy => not_not.1 (mem_filter.1 hy).2
    have a₅ := pred_card_le_card_erase (s := T₁.filter fun y => mapped_sub capped_dyadic_ratio y ≠ none) (a := none)
    rw [← card_eraseNone_eq_card_erase] at a₅
    omega
  have a₁ : T ⊆ (T.filter fun x => x ∈ X'.image some ∧ mapped_sub f x ∈ X'.image some) ∪
      (bounded_by_m ∪ bounded_by_m.biUnion fun y => T.filter fun x => mapped_sub f x = y) := fun x hx => by
    by_cases h₁ : x ∈ X'.image some
    · by_cases h₂ : mapped_sub f x ∈ X'.image some
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2
          ⟨mem_union_right _ (mem_image_of_mem _ hx), h₂⟩, mem_filter.2 ⟨hx, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ hx, h₁⟩))
  refine (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  have a₂ := (card_biUnion_le_card_mul bounded_by_m _ W fun y _ => (analytic_range_cont K de f y (T.filter fun x => mapped_sub f x = y) hde
    fun x hx => (mem_filter.1 hx).2).trans simple_weierstrass_curve).trans (Nat.mul_le_mul_right _ tower_height_base)
  have a₃ : A ≤ A * W := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at a₂
  omega

private theorem last_active_index {t t₀ de W B B' : ℕ} (h₁ : t ≤ t₀ + B) (h₂ : t₀ ≤ 2 * de) (h₃ : de ≤ W) (h₄ : W ≤ B)
    (h₅ : B * 3 ≤ B') : t ≤ B' := by omega

theorem main_descent_theorem_main_implication_chains : monomial_key → galois_analytic_division_framework → limit_height_properties → valuation_integral_closure_convergence → transfer_structure_and_integral_closure → base_change_height_measure_relations → pair_descent_existence → fiber_cardinality_bound_main_implication_chains → weighted_summable_submodule → zmod_two → size_preserving_reduction → cardinality_bound_or_descent := by
  intro key m0 implication_chain galois_division_valuation transfer_integral_closure stabilizer_axioms pair_descent analytic_range_cont f1 f2 injective_derivative_and_divisibility_imply_size_preserving_reduction de C hde hC sup K _ _ f T i W σ σ' hW h₀ log_height_upper_bound_height_bounds_and_monotonicity
  have desc := @main_iteration_to m0 implication_chain galois_division_valuation stabilizer_axioms pair_descent f1 de hde K _ _ f σ σ'
  obtain ⟨C₃, -, implication_chain⟩ := implication_chain de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K f ∅).1
  have i0 : i ≠ 0 := fun h => by rw [h, pow_zero] at hW; omega
  have simple_weierstrass_curve : de ≤ W := by rw [hW]; exact Nat.le_self_pow i0 de
  have tree_eval_degree_bound : 1024 ≤ W := by omega
  have matrix_determinant_diophantine_approximation : finrank ℚ K ≤ W := by omega
  have de_ge_one : 1 ≤ de := by omega
  have period_matrix_col0 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have s0 : 0 ≤ size f := by linarith
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith)
  have nat_equiv_unit_finsupp : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have s2 : C * S_bound f ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := by
    rw [nat_equiv_unit_finsupp]; exact (mul_le_mul_of_nonneg_left log_height_upper_bound_height_bounds_and_monotonicity (by linarith)).trans (le_of_eq (by ring))
  have independent_set_extension_defect_element : 1 ≤ 2 * C * size f / finrank ℚ K := by rw [le_div_iff₀ (by linarith)]; linarith
  have ne : ∀ (g : coprime_homogeneous_pair K de) v, v ≠ 0 → g.base_tag_true v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  have power_2 : ∀ n, ∃ j, de ^ j = W ^ n := fun n => ⟨i * n, by rw [pow_mul, ← hW]⟩
  intro joint_filter hσ sc_nnreal
  obtain ⟨i₀, p₀⟩ := power_2 9
  obtain ⟨i₁, p₁⟩ := power_2 247
  obtain ⟨J, h_j_is_prime⟩ := power_2 413
  obtain ⟨P, scaled_product_param, ring_of_integers_equiv_primitive_recursive_computability, e₀, e₁, exponential_bound_k_bounded_field_degree_framework, poly_range_in_domain, denominator_bound_bound_expression_positivity⟩ := f2 W tree_eval_degree_bound
  obtain ⟨n₁, -, n₃, n₄, h_iterate_g⟩ := tower_bound_ordering tree_eval_degree_bound
  obtain ⟨capped_dyadic_ratio, left_kernel_of_one_minus_eps⟩ := transfer_integral_closure K de J f
  have small : ∀ y ∈ T ∪ T.image (mapped_sub f), dynamical_height f y ≤ W * (size f / W ^ 1000) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (joint_filter y hy).trans (le_mul_of_one_le_left (div_nonneg s0 (pow_nonneg (Nat.cast_nonneg _) _)) period_matrix_col0)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [map_eval_eq_eval_map, mapped_sub, (implication_chain K f _ (ne f _ (valuation_ring_structure.vector_x_one_ne_zero x))).2.2.2.2.2, (implication_chain K f _ (valuation_ring_structure.vector_x_one_ne_zero x)).2.2.2.1]
      exact mul_le_mul (Nat.cast_le.2 simple_weierstrass_curve) (joint_filter x hx) (implication_chain K f _ (valuation_ring_structure.vector_x_one_ne_zero x)).2.1 (Nat.cast_nonneg _)
  have implies_sieve_eventually : ∀ x ∈ ((T ∪ T.image (mapped_sub f)).filter fun y => mapped_sub capped_dyadic_ratio y ≠ none).eraseNone, f.base_tag_true^[J] ![x, 1] 1 ≠ 0 ∧
      P.E * P.s₀ * fatou_component f ![x, 1] ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 (mem_eraseNone.1 hx)
    refine ⟨fun h => h₂ (by rw [mapped_sub, left_kernel_of_one_minus_eps, option_to_vector, slope_from_pair, if_pos h]), ?_⟩
    rw [nat_equiv_unit_finsupp, exponential_bound_k_bounded_field_degree_framework, e₀, Nat.cast_pow, Nat.cast_pow]
    have a := small (some x) h₁
    rw [map_eval_eq_eval_map, option_to_vector] at a
    exact parametric_inequality_bound_diophantine_height_inequalities period_matrix_col0 s0 hC a
  obtain ⟨a, b, c, e, kernel_nonzero, X', hX', variable_in_iterated_poly_has_degree_one, rel⟩ := key K σ σ' P _ _ _ (scaled_product_param.symm ▸ Nat.pow_le_pow_left matrix_determinant_diophantine_approximation 2) independent_set_extension_defect_element
    (by rw [poly_range_in_domain, ring_of_integers_equiv_primitive_recursive_computability, Nat.cast_pow]; exact sc_nnreal)
    ((sup K f _ s2).2 P i₀ i₁ J _ (e₀.trans p₀.symm) (e₁.trans p₁.symm) (exponential_bound_k_bounded_field_degree_framework.trans h_j_is_prime.symm) implies_sieve_eventually)
  have c_k_in_T := fiber_card analytic_range_cont f capped_dyadic_ratio de_ge_one (Nat.one_le_pow _ _ de_ge_one) simple_weierstrass_curve (h_j_is_prime.le.trans n₁) n₃ T hX'
    (variable_in_iterated_poly_has_degree_one.trans (Nat.add_le_add_left denominator_bound_bound_expression_positivity _))
  by_cases hc : (T.filter fun x => x ∈ X'.image some ∧ mapped_sub f x ∈ X'.image some).card ≤ 2 * de
  · exact .inl (last_active_index c_k_in_T hc simple_weierstrass_curve n₄ h_iterate_g)
  obtain ⟨K', _, _, f', T', k₁, k₂, k₃⟩ := desc hσ kernel_nonzero rel (not_le.1 hc) fun x hx => (mem_filter.1 hx).2
  exact .inr ⟨K', inferInstance, inferInstance, f', T', k₁, by rw [k₂]; exact c_k_in_T,
    fun η hη h => k₃ η hη fun x hx => h x (mem_filter.1 hx).1⟩

end height_comparison_framework.compatible_valuation_family_structure
