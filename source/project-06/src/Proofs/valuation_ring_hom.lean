module
public import Proofs.growth_function_iterates
import Proofs.wronskian_degree_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework Real

section Value
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

private theorem valuation_zero_is_zero_height_bound_algebraic_independence : z.val 0 = 0 := by
  rw [error_bound_with_log_factor.field_val_agrees_with_phi z z.A.zero_mem]
  exact map_zero z.φ

private theorem valuation_one_is_one_height_bound_algebraic_independence : z.val 1 = 1 := by
  rw [error_bound_with_log_factor.field_val_agrees_with_phi z z.A.one_mem]
  exact map_one z.φ

private theorem add_preserves_val {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [error_bound_with_log_factor.field_val_agrees_with_phi z ha, error_bound_with_log_factor.field_val_agrees_with_phi z hc, error_bound_with_log_factor.field_val_agrees_with_phi z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_neg_on_sub {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [error_bound_with_log_factor.field_val_agrees_with_phi z ha, error_bound_with_log_factor.field_val_agrees_with_phi z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem val_preserves_finite_product {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, error_bound_with_log_factor.field_val_agrees_with_phi z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (error_bound_with_log_factor.field_val_agrees_with_phi z (hf i)).symm

private theorem val_mul_inv_eq_one {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← error_bound_with_log_factor.valuation_val_mul z ha hai, mul_inv_cancel₀ h0, valuation_one_is_one_height_bound_algebraic_independence]

end Value

private theorem finite_place_one_plus_small_is_unit {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F} (hy : v y < 1) :
    v (1 + y) = 1 := by
  refine le_antisymm ((FinitePlace.add_le v 1 y).trans (by rw [map_one]; exact max_le le_rfl hy.le)) ?_
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

private theorem log_le_log_plus {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem sum_bounded_below_and_above {F ι : Type} [Field F] [NumberField F] (hL : product_formula_axiom) (w : theory_with_continuous_lub F) (u : ι → F) :
    0 ≤ archimedean_correction_term w u ∧ archimedean_correction_term w u ≤ w.local_height_weight := by
  have h0 : 0 ≤ w.local_height_weight := ((hL F).2.1 w 1 1).2.2.1
  unfold archimedean_correction_term
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def triple_vector {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private theorem iterate_growth_relations_for_pair {a : ℕ} {G : ℕ → ℕ} (hT : admissible_growth a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : pair_transcendence_condition a P T) (hP : pair_good_condition g P T) (l : Fin P.n) (c : Fin 3) :
    bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) c) ∧
      bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) c)⁻¹ := by
  let E : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hF.1.1⟩
  have hτ : bounded_dependence_with_constant g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hT.height_closed_under_ring_ops E g _ _ hτ hτ
  have hinv : bounded_dependence_with_constant (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : bounded_dependence_with_constant (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_g_dominates : g ≤ G g := hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g
  have hu : bounded_dependence_with_constant (G^[2] g) E.y (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) c) := by
    have ha := (hT.height_closed_under_ring_ops E (G g) _ _ h1 (error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h_g_dominates hτ)).1
    have hb := (hT.height_closed_under_ring_ops E (G g) _ _ h1 hinv).1
    have hc := error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g) hτ
    change bounded_dependence_with_constant (G (G g)) E.y _
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  change bounded_dependence_with_constant (G (G (G g))) E.y _
  exact (hT.height_closed_under_ring_ops E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem finite_place_unit_factorization {K F : Type} [Field K] [Field F] [NumberField F] (z : pointed_stalk_hom K F)
    (v : FinitePlace F) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, v (z.val (degree_bound_rational_evaluation.triple_from_element x c)) = 1 ∧ triple_vector x c ∈ z.A ∧
      0 < v (z.val (triple_vector x c)) ∧ -log (v (z.val (triple_vector x c))) ≤ 2 * log⁺ (v (z.val x)) := by
  have house_one_le_one_house_function_and_theta_polynomials : v (z.val 1) = 1 := by rw [valuation_one_is_one_height_bound_algebraic_independence, map_one]
  have intertwining_structured_decomposition_partition_3 : 0 ≤ log⁺ (v (z.val x)) := posLog_nonneg
  have hn : v (z.val x) * v (z.val x⁻¹) = 1 := by
    rw [← map_mul, val_mul_inv_eq_one z hx hxi hx0, map_one]
  rcases lt_trichotomy (v (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show triple_vector x 1 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials]; norm_num, ?_⟩
    · change v (z.val (1 + x)) = 1
      rw [add_preserves_val z z.A.one_mem hx, valuation_one_is_one_height_bound_algebraic_independence]
      exact finite_place_one_plus_small_is_unit v h
    · rw [show triple_vector x 1 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show triple_vector x 0 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials]; norm_num, ?_⟩
    rw [show triple_vector x 0 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials, log_one]; linarith
  · have hpos : 0 < v (z.val x) := zero_lt_one.trans h
    have hi : v (z.val x⁻¹) = (v (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : v (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : triple_vector x 2 = -(x⁻¹ * x⁻¹) := by simp [triple_vector, sq]
    have bilinear_form_neg_left : v (z.val (triple_vector x 2)) = (v (z.val x))⁻¹ * (v (z.val x))⁻¹ := by
      rw [hf, val_neg_on_sub z (z.A.mul_mem hxi hxi), map_neg_eq_map, error_bound_with_log_factor.valuation_val_mul z hxi hxi, map_mul, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [bilinear_form_neg_left]; positivity, ?_⟩
    · change v (z.val (1 + x⁻¹)) = 1
      rw [add_preserves_val z z.A.one_mem hxi, valuation_one_is_one_height_bound_algebraic_independence]
      exact finite_place_one_plus_small_is_unit v zero_set_degree_bound_degree_bounds_and_linear_dependence
    · rw [bilinear_form_neg_left, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_log_plus (x := v (z.val x))
      linarith

private theorem product_inverse_identity_height_bound_valuation_framework {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : height_bound_implication_chain.pair_orthogonality_condition P T)
    (c : Fin P.n → Fin 3) : P.determinant_ratio (fun l => degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l)) =
      ∏ l, triple_vector (P.x (T l)) (c l) * (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.determinant_ratio, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [degree_bound_rational_evaluation.derivation_of_triple_entries, hD i j]
  split_ifs with h
  · subst h; simp [triple_vector, div_eq_mul_inv]
  · simp

private theorem iterate_valuation_bound_with_sum {a : ℕ} {G : ℕ → ℕ} (hT : admissible_growth a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : pair_transcendence_condition a P T) (hP : pair_good_condition g P T) (hD : height_bound_implication_chain.pair_orthogonality_condition P T)
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (hz : exponent_bound_membership (G^[3] g) (P.x ∘ T) z)
    (v : FinitePlace F) :
    ∃ u : Fin P.n → P.K, matrix_submodule_retraction (G^[2] g) P T u ∧ (∀ l, v (z.val (u l)) = 1) ∧
      0 < v (z.val (P.determinant_ratio u)) ∧
        -log (v (z.val (P.determinant_ratio u))) ≤ 2 * ∑ l, log⁺ (v (z.val (P.x (T l)))) := by
  have h_g_le_iter3 : g ≤ G^[3] g := hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 g
  have h_grow_le_iterate : G g ≤ G^[3] g := hT.iterate_monotone_field_jacobian_criterion_main (i := 1) (by norm_num) le_rfl
  have h_iterate_grow : G^[2] g ≤ G^[3] g := hT.iterate_monotone_field_jacobian_criterion_main (by norm_num) le_rfl
  have h_result_5 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h_g_le_iter3 (hP.2.2.1 (T l)))
  have inv_x_in_z : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h_grow_le_iterate (iterate_growth_relations_for_pair hT hF hP l 0).1)
  choose c hc using fun l => finite_place_unit_factorization z v (h_result_5 l) (inv_x_in_z l) (P.x_ne (T l))
  have log_height_upper_bound_height_bounds_and_monotonicity := fun l => iterate_growth_relations_for_pair hT hF hP l (c l)
  have h_u_leq_abs_a : ∀ l, degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h_iterate_grow (log_height_upper_bound_height_bounds_and_monotonicity l).2.1)
  have inv_in_za : ∀ l, (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (log_height_upper_bound_height_bounds_and_monotonicity l).2.2
  have hu0 : ∀ l, degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, valuation_zero_is_zero_height_bound_algebraic_independence, map_zero] at h
    exact zero_ne_one h
  have hfA : ∀ l, triple_vector (P.x (T l)) (c l) * (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (inv_in_za l)
  have hnorm : v (z.val (P.determinant_ratio fun l => degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))) =
      ∏ l, v (z.val (triple_vector (P.x (T l)) (c l))) := by
    rw [product_inverse_identity_height_bound_valuation_framework hD c, val_preserves_finite_product z _ hfA, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [error_bound_with_log_factor.valuation_val_mul z (hc l).2.1 (inv_in_za l), map_mul]
    have hinv : v (z.val (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))) *
        v (z.val (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← map_mul, val_mul_inv_eq_one z (h_u_leq_abs_a l) (inv_in_za l) (hu0 l), map_one]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < v (z.val (P.determinant_ratio fun l => degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l), ⟨fun l => (log_height_upper_bound_height_bounds_and_monotonicity l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, valuation_zero_is_zero_height_bound_algebraic_independence, map_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem log_beta_upper_bound_transcendence_degree_height_bounds {β j B c Q : ℝ} (e : ℕ) (hB : 0 < B) (h : 1 ≤ B * (β * j ^ e))
    (hc : e * c ≤ e * log B + Q) : -log β ≤ e * (log j - c) + (e + 1) * log B + Q := by
  have hpos : 0 < B * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  linarith

private theorem log_beta_bound_zero_c {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  have h1 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  linarith

private theorem log_beta_bound_with_exponential_hypothesis {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (sieve_bound : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_det_norm_lower_bound : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) sieve_bound) h
  rw [log_mul (exp_pos _).ne' sieve_bound.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_log_plus
  have h4 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  rw [sub_zero]
  nlinarith

theorem lift_preserves_trivial_unit_group_main : implication_from_and := by
  intro hL a G G' hG hLog hR g j s N E P T e r t b hF hreg hs' F _ _ z w hz ht
  obtain ⟨hP, hD, hr, he, htS, h_lin_indep_4, corollary_Q, log_height_division_bound⟩ := hreg
  have hT := hG.1
  have h_pos_zero_two : G^[j + 3] g ≤ s := (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := j + 3) (L := j + 1) (by omega) g).trans hs'
  have h_iterate_bound_5 : G^[j + 1] (G^[2] g) ≤ s := by rw [← Function.iterate_add_apply]; exact h_pos_zero_two
  have h3 : G^[3] g ≤ s := (hT.iterate_monotone_field_jacobian_criterion_main (by omega) le_rfl).trans h_pos_zero_two
  have h1 : G g ≤ s := (hT.iterate_monotone_field_jacobian_criterion_main (i := 1) (j := j + 3) (by omega) le_rfl).trans h_pos_zero_two
  have hB1 : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1
  have h_b_nonneg : 0 ≤ log (w.bound N) := log_nonneg hB1
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hj0 : (0 : ℝ) < j + 1 := by positivity
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) hj0.le
  obtain ⟨pi_pow_mem_A, i₀, h_analytic_3, -, -, hA⟩ := hLog g s N E P T e r 1 t (fun _ => b) hF
    ⟨hP, hD, he, htS, fun _ => h_lin_indep_4, ⟨0, corollary_Q⟩, fun O hO hc => by
      obtain ⟨u, -, hu⟩ := log_height_division_bound O hO hc
      exact ⟨u, 0, hu⟩⟩ h1 F z w hz ht
  have hfin : (e : ℝ) * archimedean_correction_term w (z.val ∘ pi_pow_mem_A) ≤ e * log (w.bound N) +
      (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) →
      ∃ u, matrix_submodule_retraction s P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u)) + (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    fun hc => ⟨pi_pow_mem_A, h_analytic_3, log_beta_upper_bound_transcendence_degree_height_bounds e (zero_lt_one.trans_le hB1) hA hc⟩
  have hΛ := sum_bounded_below_and_above hL w (z.val ∘ pi_pow_mem_A)
  cases w with
  | inl v =>
    apply hfin
    have h0 : archimedean_correction_term (Sum.inl v : theory_with_continuous_lub F) (z.val ∘ pi_pow_mem_A) = 0 := by simp [archimedean_correction_term, theory_with_continuous_lub.local_height_weight]
    rw [h0, mul_zero]
    exact add_nonneg (mul_nonneg he0 h_b_nonneg) hQ
  | inr v =>
    by_cases hN : theory_with_continuous_lub.bound (.inr v) N = 1
    ·
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_log_inequality_4⟩ := iterate_valuation_bound_with_sum hT hF hP hD z
        (fun f hf => hz.lifted_polynomial f (error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h3 hf)) v
      have hg₁ : g ≤ G^[2] g := hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g
      have h_weakly_regular_cons : good_configuration_height_bound_valuation_framework (G^[2] g) P T e t b := ⟨error_bound_with_log_factor.pair_bound_monotone hg₁ hP, hD, hr.trans hg₁,
        he.trans hg₁, fun i => error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 hg₁ (htS i), error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 hg₁ h_lin_indep_4, corollary_Q, log_height_division_bound⟩
      obtain ⟨u', hF', hU', neg_low_s⟩ := hR (G^[2] g) (j + 1) s N E P T e r t b u₀ hF h_weakly_regular_cons hF₀ h_iterate_bound_5 F z v hz hN
        (fun i => ht i) hU₀
      have hc' : archimedean_correction_term (Sum.inr v : theory_with_continuous_lub F) (z.val ∘ u') = 0 := by
        unfold archimedean_correction_term
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      rcases neg_low_s with h1 | h1
      · exact ⟨u', hF', by rw [hc']; exact log_beta_bound_zero_c e h_b_nonneg hQ h1⟩
      · by_cases h_det_norm_lower_bound : log⁺ (theory_with_continuous_lub.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (theory_with_continuous_lub.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((j + 1 : ℕ) : ℝ) * theory_with_continuous_lub.local_height_weight (.inr v)
        · exact ⟨u', hF', by rw [hc']; exact log_beta_bound_with_exponential_hypothesis e (j + 1) h_b_nonneg hQ hJ₀ h_log_inequality_4 h1 h_det_norm_lower_bound⟩
        ·
          apply hfin
          have slope_eq_lambda : (e : ℝ) * theory_with_continuous_lub.local_height_weight (.inr v) ≤
              (log⁺ (theory_with_continuous_lub.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (theory_with_continuous_lub.norm (.inr v) (z.val (P.x (T l))))) / (j + 1) := by
            rw [le_div_iff₀ hj0]
            push_cast at h_det_norm_lower_bound
            nlinarith
          have valued_unique_under_divisibility := mul_le_mul_of_nonneg_left hΛ.2 he0
          rw [hN, log_one, mul_zero]
          linarith
    ·
      apply hfin
      have nonvanishing_log_representation := ((hL F).2.1 (.inr v) N 1).2.2.2 hN
      have valued_unique_under_divisibility := mul_le_mul_of_nonneg_left (hΛ.2.trans nonvanishing_log_representation) he0
      linarith

end bounded_height_framework.transcendence_degree_height_bounds
