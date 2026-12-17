module
public import Proofs.valuation_height_framework
import Proofs.fast_growing_iterate_bounds
import Proofs.degree_bound_growth_iterate
import Proofs.wronskian_degree_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift Real

section Value
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

private theorem valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]
  exact map_zero z.φ

private theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]
  exact map_one z.φ

private theorem val_add_height_bound_valuation_framework {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z ha, error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z hc, error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_neg_height_bound_valuation_framework {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z ha, error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem val_preserves_finite_product {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z (hf i)).symm

private theorem val_mul_inv_eq_one {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← error_bound_with_log_factor.valuation_val_mul z ha hai, mul_inv_cancel₀ h0, ring_hom_preserves_one_discriminant_height_main]

end Value

section Norms
variable (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F)
include hL

private theorem weight_norm_one : w.norm 1 = 1 := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h := ((hL F).1 w 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem val_norm_mul (x y : F) : w.norm (x * y) = w.norm x * w.norm y := ((hL F).1 w x y).1

private theorem norm_neg_eq_norm_height_bound_valuation_framework (x : F) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← val_norm_mul hL, neg_mul_neg, one_mul, weight_norm_one hL]
  have h0 : 0 ≤ w.norm (-1) := ((hL F).1 w (-1) 0).2.2.1
  have hm : w.norm (-1) = 1 := by nlinarith
  rw [neg_eq_neg_one_mul, val_norm_mul hL, hm, one_mul]

private theorem norm_prod_bound_function_properties {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  let φ : F →* ℝ := { toFun := w.norm, map_one' := weight_norm_one hL w, map_mul' := val_norm_mul hL w }
  exact map_prod φ f Finset.univ

private theorem bound_monotone_in_divisibility_height_bound_valuation_framework {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

private theorem bound_pow_mul (N : ℕ+) (k : ℕ) : w.bound (N ^ k) = w.bound N ^ k := by
  induction k with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    have h1 : 1 ≤ w.bound 1 := ((hL F).2.1 w 1 1).1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, ((hL F).2.1 w _ N).2.1, ih, pow_succ]

private theorem norm_one_plus_small_eq_one (h2 : w.bound 2 = 1) {y : F} (hy : w.norm y < 1) : w.norm (1 + y) = 1 := by
  have hu : ∀ a c : F, w.norm (a + c) ≤ max (w.norm a) (w.norm c) := fun a c => by
    have h := ((hL F).1 w a c).2.2.2.2
    rwa [h2, one_mul] at h
  refine le_antisymm ((hu 1 y).trans (by rw [weight_norm_one hL]; exact max_le le_rfl hy.le)) ?_
  have h := hu (1 + y) (-y)
  rw [add_neg_cancel_right, weight_norm_one hL, norm_neg_eq_norm_height_bound_valuation_framework hL] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

end Norms

private theorem factorial_power_dvd_factorial (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem log_le_log_plus {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem sum_bounded_below_and_above {F ι : Type} [Field F] [NumberField F] (hL : main_hypotheses_bundle_main_approximation_theorem) (w : valuation_subring_data_reduced_basis_valuation F) (u : ι → F) :
    0 ≤ cone_relative_height w u ∧ cone_relative_height w u ≤ w.cone_height := by
  have h0 : 0 ≤ w.cone_height := ((hL F).2.1 w 1 1).2.2.1
  unfold cone_relative_height
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def triple_vector {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private def mk_algebraic_indep_data (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    alg_indep_data_algebraic_independence_bounding where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem iterated_growth_conditions {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : has_nat_size.entropy_admissibility G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (l : Fin P.n) (c : Fin 3) :
    bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) c) ∧
      bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) c)⁻¹ := by
  let E := mk_algebraic_indep_data P T hP.2.1
  have hτ : bounded_dependence_with_constant g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hS.1 E g _ _ hτ hτ
  have hinv : bounded_dependence_with_constant (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : bounded_dependence_with_constant (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have h_g_dominates : g ≤ G g := (hG.lower_tail_sup g).le
  have term_rlfrrq : G^[2] g = G (G g) := rfl
  have field_descent_to_valuation : G^[3] g = G (G (G g)) := rfl
  have hu : bounded_dependence_with_constant (G^[2] g) E.y (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) c) := by
    rw [term_rlfrrq]
    have ha := (hS.1 E (G g) _ _ h1 (error_bound_with_log_factor.evaluation_divisibility_monotone h_g_dominates hτ)).1
    have hb := (hS.1 E (G g) _ _ h1 hinv).1
    have hc := error_bound_with_log_factor.evaluation_divisibility_monotone (h_g_dominates.trans (hG.lower_tail_sup (G g)).le) hτ
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  rw [field_descent_to_valuation]
  exact (hS.1 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem exists_good_triple_element (hL : main_hypotheses_bundle_main_approximation_theorem) {K F : Type} [Field K] [Field F] [NumberField F]
    (z : pointed_stalk_hom K F) (w : valuation_subring_data_reduced_basis_valuation F) (h2 : w.bound 2 = 1) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, w.norm (z.val (degree_bound_rational_evaluation.triple_from_element x c)) = 1 ∧ triple_vector x c ∈ z.A ∧
      0 < w.norm (z.val (triple_vector x c)) ∧ -log (w.norm (z.val (triple_vector x c))) ≤ 2 * log⁺ (w.norm (z.val x)) := by
  have house_one_le_one_house_function_and_theta_polynomials : w.norm (z.val 1) = 1 := by rw [ring_hom_preserves_one_discriminant_height_main, weight_norm_one hL]
  have intertwining_structured_decomposition_partition_3 : 0 ≤ log⁺ (w.norm (z.val x)) := posLog_nonneg
  have hn : w.norm (z.val x) * w.norm (z.val x⁻¹) = 1 := by
    rw [← val_norm_mul hL, val_mul_inv_eq_one z hx hxi hx0, weight_norm_one hL]
  rcases lt_trichotomy (w.norm (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show triple_vector x 1 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials]; norm_num, ?_⟩
    · change w.norm (z.val (1 + x)) = 1
      rw [val_add_height_bound_valuation_framework z z.A.one_mem hx, ring_hom_preserves_one_discriminant_height_main]
      exact norm_one_plus_small_eq_one hL w h2 h
    · rw [show triple_vector x 1 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show triple_vector x 0 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials]; norm_num, ?_⟩
    rw [show triple_vector x 0 = 1 from rfl, house_one_le_one_house_function_and_theta_polynomials, log_one]; linarith
  · have hpos : 0 < w.norm (z.val x) := zero_lt_one.trans h
    have hi : w.norm (z.val x⁻¹) = (w.norm (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : w.norm (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : triple_vector x 2 = -(x⁻¹ * x⁻¹) := by simp [triple_vector, sq]
    have bilinear_form_neg_left : w.norm (z.val (triple_vector x 2)) = (w.norm (z.val x))⁻¹ * (w.norm (z.val x))⁻¹ := by
      rw [hf, val_neg_height_bound_valuation_framework z (z.A.mul_mem hxi hxi), norm_neg_eq_norm_height_bound_valuation_framework hL, error_bound_with_log_factor.valuation_val_mul z hxi hxi, val_norm_mul hL, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [bilinear_form_neg_left]; positivity, ?_⟩
    · change w.norm (z.val (1 + x⁻¹)) = 1
      rw [val_add_height_bound_valuation_framework z z.A.one_mem hxi, ring_hom_preserves_one_discriminant_height_main]
      exact norm_one_plus_small_eq_one hL w h2 zero_set_degree_bound_degree_bounds_and_linear_dependence
    · rw [bilinear_form_neg_left, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_log_plus (x := w.norm (z.val x))
      linarith

private theorem product_inverse_identity_height_bound_valuation_framework {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : constructible_set_conclusion_bundle.pair_orthogonality_condition P T)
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

private theorem norm_bound_log_inequality (hL : main_hypotheses_bundle_main_approximation_theorem) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : has_nat_size.entropy_admissibility G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (hD : constructible_set_conclusion_bundle.pair_orthogonality_condition P T) {F : Type} [Field F]
    [NumberField F] (z : pointed_stalk_hom P.K F) (hz : exponent_bound_membership (G^[3] g) (P.x ∘ T) z) (w : valuation_subring_data_reduced_basis_valuation F) (h2 : w.bound 2 = 1) :
    ∃ u : Fin P.n → P.K, base_change_fiber_data (G^[2] g) P T u ∧ (∀ l, w.norm (z.val (u l)) = 1) ∧
      0 < w.norm (z.val (P.determinant_ratio u)) ∧
        -log (w.norm (z.val (P.determinant_ratio u))) ≤ 2 * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := by
  have h_g_le_iter3 : g ≤ G^[3] g := hG.le_iterate_self 3 g
  have h_grow_le_iterate : G g ≤ G^[3] g := hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  have h_iterate_grow_2 : G^[2] g ≤ G^[3] g := hG.lift_iterate_monotone (by norm_num) le_rfl
  have h_result_8 : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (error_bound_with_log_factor.evaluation_divisibility_monotone h_g_le_iter3 (hP.2.2.1 (T l)))
  have inv_x_in_z : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (error_bound_with_log_factor.evaluation_divisibility_monotone h_grow_le_iterate (iterated_growth_conditions hG hS hP l 0).1)
  choose c hc using fun l => exists_good_triple_element hL z w h2 (h_result_8 l) (inv_x_in_z l) (P.x_ne (T l))
  have log_height_upper_bound_height_bounds_and_monotonicity := fun l => iterated_growth_conditions hG hS hP l (c l)
  have h_u_leq_abs_a : ∀ l, degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (error_bound_with_log_factor.evaluation_divisibility_monotone h_iterate_grow_2 (log_height_upper_bound_height_bounds_and_monotonicity l).2.1)
  have inv_in_za : ∀ l, (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (log_height_upper_bound_height_bounds_and_monotonicity l).2.2
  have norm_zero_2 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
  have hu0 : ∀ l, degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation, norm_zero_2] at h
    exact zero_ne_one h
  have hfA : ∀ l, triple_vector (P.x (T l)) (c l) * (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (inv_in_za l)
  have hnorm : w.norm (z.val (P.determinant_ratio fun l => degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))) =
      ∏ l, w.norm (z.val (triple_vector (P.x (T l)) (c l))) := by
    rw [product_inverse_identity_height_bound_valuation_framework hD c, val_preserves_finite_product z _ hfA, norm_prod_bound_function_properties hL]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [error_bound_with_log_factor.valuation_val_mul z (hc l).2.1 (inv_in_za l), val_norm_mul hL]
    have hinv : w.norm (z.val (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))) *
        w.norm (z.val (degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← val_norm_mul hL, val_mul_inv_eq_one z (h_u_leq_abs_a l) (inv_in_za l) (hu0 l), weight_norm_one hL]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < w.norm (z.val (P.determinant_ratio fun l => degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => degree_bound_rational_evaluation.triple_from_element (P.x (T l)) (c l), ⟨fun l => (log_height_upper_bound_height_bounds_and_monotonicity l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation, norm_zero_2] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem log_beta_upper_bound_height_bound_valuation_framework {β j B₀ B c Q : ℝ} (e : ℕ) (hB₀ : 0 < B₀) (h : 1 ≤ B₀ * (β * j ^ e))
    (hc : e * c + log B₀ ≤ log B + Q) : -log β ≤ e * (log j - c) + log B + Q := by
  have hpos : 0 < B₀ * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB₀.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [mul_sub]
  linarith

private theorem log_beta_bound_zero_c {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [sub_zero]
  linarith

private theorem log_beta_bound_with_exponential {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (sieve_bound : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (h_det_norm_lower_bound : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) sieve_bound) h
  rw [log_mul (exp_pos _).ne' sieve_bound.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_log_plus
  rw [sub_zero]
  nlinarith

theorem lift_preserves_trivial_unit_group_main : implication_from_and := by
  intro hL G G' hG hS shift_span_pair_third hR g P T e s t b hreg F _ _ z w hz ht
  obtain ⟨hP, hD, hs, he, htS, h_lin_indep_9, corollary_Q, gauss_valuation_on_polynomials⟩ := hreg
  have cone_satisfaction := hG.1
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have h_g_leq : g ≤ G^[2] g := cone_satisfaction.le_iterate_self 2 g
  have iterate_grow_bound_3 : g + 1 ≤ G^[2] g := by have := cone_satisfaction.iterate_growth_bound_growing_function_iteration_bounds 2 g; omega
  have h_iterate_le_7 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hGG' : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
  have h3 : G^[3] g ≤ G' g := hG.le le_rfl (by norm_num)
  have hmul : (e + 1) * G (G^[2] g) ≤ G' g := by
    have h1 : e + 1 ≤ G^[3] g := by have := cone_satisfaction.iterate_growth_bound_growing_function_iteration_bounds 3 g; omega
    exact hG.le (cone_satisfaction.entropy_subadditive h1 h_iterate_le_7.le) (by norm_num)
  have hB1 : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have log_b_nonneg : ∀ {N N' : ℕ+}, (N : ℕ) ∣ N' → log (w.bound N) ≤ log (w.bound N') := fun h =>
    log_le_log (zero_lt_one.trans_le (hB1 _)) (bound_monotone_in_divisibility_height_bound_valuation_framework hL w h)
  have h_log_bound_le : log (w.bound (nat_factorial (G g))) ≤ log (w.bound (nat_factorial (G' g))) :=
    log_b_nonneg (Nat.factorial_dvd_factorial hGG')
  have log_bound_mono : log (w.bound (nat_factorial (G g))) ≤ log (w.bound (nat_factorial (G (G^[2] g)))) :=
    log_b_nonneg (Nat.factorial_dvd_factorial (cone_satisfaction.1 h_g_leq))
  have hNB : (e + 1) * log (w.bound (nat_factorial (G (G^[2] g)))) ≤ log (w.bound (nat_factorial (G' g))) := by
    have h := log_b_nonneg (N := nat_factorial (G (G^[2] g)) ^ (e + 1)) (N' := nat_factorial (G' g))
      (by rw [PNat.pow_coe]
          exact (factorial_power_dvd_factorial (G (G^[2] g)) (e + 1)).trans (Nat.factorial_dvd_factorial hmul))
    rw [bound_pow_mul hL, log_pow] at h
    push_cast at h
    exact h
  have h_b_nonneg : 0 ≤ log (w.bound (nat_factorial (G' g))) := log_nonneg (hB1 _)
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) (by positivity)
  obtain ⟨pi_pow_mem_A, i₀, hsA, comap_eq_p, hA⟩ := shift_span_pair_third g P T s 1 e t (fun _ => b) hP hD hs hg he htS (fun _ => h_lin_indep_9) ⟨0, corollary_Q⟩
    (fun O hO hc => by obtain ⟨u, -, hu⟩ := gauss_valuation_on_polynomials O hO hc; exact ⟨u, 0, hu⟩) F z w
    (fun f hf => hz f (error_bound_with_log_factor.evaluation_divisibility_monotone hGG' hf)) (fun j => (ht j).trans (hB1 _))
  have hfin : (e : ℝ) * cone_relative_height w (z.val ∘ pi_pow_mem_A) + log (w.bound (nat_factorial (G g))) ≤
      log (w.bound (nat_factorial (G' g))) +
        (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) →
      ∃ u, base_change_fiber_data (G' g) P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.determinant_ratio u))) - cone_relative_height w (z.val ∘ u)) + log (w.bound (nat_factorial (G' g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    fun hc => ⟨pi_pow_mem_A, ⟨fun l => error_bound_with_log_factor.evaluation_divisibility_monotone hGG' (hsA l), comap_eq_p⟩,
      log_beta_upper_bound_height_bound_valuation_framework e (zero_lt_one.trans_le (hB1 _)) hA hc⟩
  have hΛ := sum_bounded_below_and_above hL w (z.val ∘ pi_pow_mem_A)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  cases w with
  | inl v =>
    apply hfin
    have h0 : cone_relative_height (Sum.inl v : valuation_subring_data_reduced_basis_valuation F) (z.val ∘ pi_pow_mem_A) = 0 := by simp [cone_relative_height, valuation_subring_data_reduced_basis_valuation.cone_height]
    rw [h0]
    linarith
  | inr v =>
    by_cases hN : valuation_subring_data_reduced_basis_valuation.bound (.inr v) (nat_factorial (G (G^[2] g))) = 1
    ·
      have h2 : valuation_subring_data_reduced_basis_valuation.bound (.inr v) 2 = 1 := by
        refine le_antisymm ((bound_monotone_in_divisibility_height_bound_valuation_framework hL _ ?_).trans hN.le) (hB1 2)
        show 2 ∣ (G (G^[2] g)).factorial
        exact Nat.dvd_factorial two_pos (by have := cone_satisfaction.lower_tail_sup (G^[2] g); omega)
      obtain ⟨u₀, hF₀, hU₀, hJ₀, h_log_inequality_2⟩ := norm_bound_log_inequality hL cone_satisfaction hS hP hD z
        (fun f hf => hz f (error_bound_with_log_factor.evaluation_divisibility_monotone h3 hf)) (.inr v) h2
      have h_weakly_regular_cons : good_configuration_height_bound_valuation_framework (G^[2] g) P T e t b := ⟨error_bound_with_log_factor.pair_bound_monotone h_g_leq hP, hD, hs.trans h_g_leq,
        he.trans h_g_leq, fun j => error_bound_with_log_factor.evaluation_divisibility_monotone h_g_leq (htS j), error_bound_with_log_factor.evaluation_divisibility_monotone h_g_leq h_lin_indep_9, corollary_Q, gauss_valuation_on_polynomials⟩
      obtain ⟨u', hF', hU', neg_low_s⟩ := hR (G^[2] g) (g + 1) P T e s t b u₀ trivial iterate_grow_bound_3 h_weakly_regular_cons hF₀ F z v
        (fun f hf => hz f (error_bound_with_log_factor.evaluation_divisibility_monotone (h_iterate_le_7.le.trans h3) hf)) hN (fun j => ht j) hU₀
      have hc' : cone_relative_height (Sum.inr v : valuation_subring_data_reduced_basis_valuation F) (z.val ∘ u') = 0 := by
        unfold cone_relative_height
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      have h_weakly_constructible : base_change_fiber_data (G' g) P T u' :=
        ⟨fun l => error_bound_with_log_factor.evaluation_divisibility_monotone (h_iterate_le_7.le.trans h3) (hF'.1 l), hF'.2⟩
      rcases neg_low_s with h1 | h1
      · exact ⟨u', h_weakly_constructible, by rw [hc']; exact log_beta_bound_zero_c e h_b_nonneg hQ h1⟩
      · by_cases h_det_norm_lower_bound : log⁺ (valuation_subring_data_reduced_basis_valuation.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (valuation_subring_data_reduced_basis_valuation.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((g + 1 : ℕ) : ℝ) * valuation_subring_data_reduced_basis_valuation.cone_height (.inr v)
        · exact ⟨u', h_weakly_constructible, by rw [hc']; exact log_beta_bound_with_exponential e (g + 1) h_b_nonneg hQ hJ₀ h_log_inequality_2 h1 h_det_norm_lower_bound⟩
        ·
          apply hfin
          have hg0 : (0 : ℝ) < g + 1 := by positivity
          have slope_eq_lambda : (e : ℝ) * valuation_subring_data_reduced_basis_valuation.cone_height (.inr v) ≤
              (log⁺ (valuation_subring_data_reduced_basis_valuation.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (valuation_subring_data_reduced_basis_valuation.norm (.inr v) (z.val (P.x (T l))))) / (g + 1) := by
            rw [le_div_iff₀ hg0]
            push_cast at h_det_norm_lower_bound
            nlinarith
          have valued_unique_under_divisibility := mul_le_mul_of_nonneg_left hΛ.2 he0
          linarith
    ·
      apply hfin
      have nonvanishing_log_representation := ((hL F).2.1 (.inr v) (nat_factorial (G (G^[2] g))) 1).2.2.2 hN
      have valued_unique_under_divisibility := mul_le_mul_of_nonneg_left (hΛ.2.trans nonvanishing_log_representation) he0
      push_cast at hNB
      nlinarith

end bounded_height_framework.height_bound_valuation_framework
