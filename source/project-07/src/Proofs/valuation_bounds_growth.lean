module
public import Proofs.diophantine_height_bounds
public import Proofs.composition_property
public import Proofs.height_valuation_decomp
public import Proofs.finite_place_valuation_2
public import Proofs.valuation_inverse_negation
public import Proofs.height_one_spectrum_finiteness

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open NumberField Height Real Module Polynomial IsDedekindDomain bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_conjectures bounded_height_framework.height_valuation_decomposition
  valuation_height_bounds_4.heights_valuations_kahler

namespace valuation_bounds_and_growth

section section_ctx_3
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuation_eq_one_implies_unit_norm {c : F} (h : valuation_log_at v c = 0) : v.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [valuation_log_at] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem zero_implies_valuation_one {c : F} (hc : c ≠ 0) (h : valuation_log_at v c = 0) : v.valuation F c = 1 := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [valuation_log_at] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem valuation_one_implies_zero_reduction {c : F} (h : v.valuation F c = 1) : valuation_log_at v c = 0 := by
  simp [valuation_log_at, h]

theorem valuation_lt_one_implies_nonzero_reduction {c : F} (hc : c ≠ 0) (h : v.valuation F c < 1) : 0 < valuation_log_at v c := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  simp only [valuation_log_at]; omega

theorem integer_valuation_bound_valuation_bounds_and_growth (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (m : 𝓞 F)

theorem eval_preserves_valuation_bound_valuation_bounds_and_growth {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s : F}
    (hs : v.valuation F s ≤ 1) : v.valuation F (q.eval s) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hq i) (pow_le_one' hs i)

theorem eval_difference_valuation_bound_valuation_bounds_and_growth {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a : F}
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (q.eval s - q.eval a) ≤ v.valuation F (s - a) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : v.valuation F (∑ j ∈ Finset.range i, s ^ j * a ^ (i - 1 - j)) ≤ 1 :=
    Valuation.map_sum_le _ fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hs j) (pow_le_one' ha _)
  simpa using mul_le_mul' (hq i) (mul_le_mul' hg (le_refl (v.valuation F (s - a))))

theorem valuation_j_minus_1728 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a w : F} (m : ℤ)
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) (hw : v.valuation F w ≤ 1)
    (hqa : v.valuation F (q.eval a) = 1) (heq : m * (s - a) * w = q.eval s) :
    v.valuation F (s - a) = 1 := by
  have hsa : v.valuation F (s - a) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs ha)
  refine le_antisymm hsa (not_lt.1 fun hlt => ?_)
  have h1 : v.valuation F (q.eval s - q.eval a) < 1 := (eval_difference_valuation_bound_valuation_bounds_and_growth v hq hs ha).trans_lt hlt
  have h2 : v.valuation F (q.eval s) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v.valuation F) (x := q.eval a) (y := q.eval s - q.eval a)
      (by rw [hqa]; exact h1)
    rwa [add_sub_cancel, hqa] at this
  have h3 : v.valuation F (m * (s - a) * w) < 1 := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * v.valuation F (s - a) * 1 :=
          mul_le_mul' (mul_le_mul' (integer_valuation_bound_valuation_bounds_and_growth v m) le_rfl) hw
      _ < 1 := by simpa using hlt
  rw [heq, h2] at h3
  exact lt_irrefl _ h3

theorem valuation_ratio_positive {p r : F[X]} {α β s : F} (m : ℤ)
    (hp : ∀ i, v.valuation F (p.coeff i) ≤ 1) (hr : ∀ i, v.valuation F (r.coeff i) ≤ 1)
    (hα : v.valuation F α ≤ 1) (hβ : v.valuation F β ≤ 1) (hαβ : v.valuation F (α - β) = 1)
    (hpα : v.valuation F (p.eval α) = 1) (prime_dvd_pow : v.valuation F (p.eval β) = 1)
    (hsα : s ≠ α) (support_subset_s : s ≠ β) (heq : m * (s - α) * (s - β) * r.eval s = p.eval s)
    (third_component_3 : valuation_log_at v ((s - α) / (s - β)) ≠ 0 ∨ valuation_log_at v ((s - α) / (s - β) - 1) ≠ 0) :
    0 < valuation_log_at v (((s - α) / (s - β) - 1) / ((s - α) / (s - β))) := by
  have hsa : s - α ≠ 0 := sub_ne_zero.2 hsα
  have quadratic_form_bound_by_rank : s - β ≠ 0 := sub_ne_zero.2 support_subset_s
  have e1 : (s - α) / (s - β) - 1 = (β - α) / (s - β) := by field_simp; ring
  have e2 : ((s - α) / (s - β) - 1) / ((s - α) / (s - β)) = (β - α) / (s - α) := by
    rw [e1]; field_simp
  have hba : v.valuation F (β - α) = 1 := by rw [← neg_sub, Valuation.map_neg, hαβ]
  have h_ne_zero_8 : β - α ≠ 0 := fun h => by rw [h, map_zero] at hba; exact zero_ne_one hba
  rcases le_or_gt (v.valuation F s) 1 with hs | hs
  · have hrs := eval_preserves_valuation_bound_valuation_bounds_and_growth v hr hs
    have h_valuation_third : v.valuation F (s - β) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hβ)
    have h_iterate_bound_15 : v.valuation F (s - α) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hα)
    have imaginary_part_inequality := valuation_j_minus_1728 v hp (w := (s - β) * r.eval s) m hs hα
      (by rw [map_mul]; exact mul_le_one' h_valuation_third hrs) hpα (by rw [← heq]; ring)
    have hb1 := valuation_j_minus_1728 v hp (w := (s - α) * r.eval s) m hs hβ
      (by rw [map_mul]; exact mul_le_one' h_iterate_bound_15 hrs) prime_dvd_pow (by rw [← heq]; ring)
    exfalso
    rcases third_component_3 with h | h
    · exact h (valuation_one_implies_zero_reduction v (by rw [map_div₀, imaginary_part_inequality, hb1, div_one]))
    · exact h (valuation_one_implies_zero_reduction v (by rw [e1, map_div₀, hba, hb1, div_one]))
  · rw [e2]
    refine valuation_lt_one_implies_nonzero_reduction v (div_ne_zero h_ne_zero_8 hsa) ?_
    have : v.valuation F (s - α) = v.valuation F s := Valuation.map_sub_eq_of_lt_left _ (hα.trans_lt hs)
    rw [map_div₀, hba, this, one_div]
    exact inv_lt_one_of_one_lt₀ hs

end section_ctx_3

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

theorem logHeight_bound_by_abs {m : ℤ} {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hm : |(m : ℝ)| ≤ exp J) :
    logHeight₁ (m : F) ≤ finrank ℚ F * J := by
  have h1 : logHeight₁ (m : F) ≤ finrank ℚ F * log m.natAbs := by
    have h := logHeight₁_sum_le (K := F) (Finset.range m.natAbs) (fun _ => (1 : F))
    rcases Int.natAbs_eq m with h' | h' <;> rw [h'] <;> simpa [totalWeight_eq_finrank] using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact left_kernel_of_one_minus_eps
  · calc log m.natAbs ≤ log (exp J) :=
          log_le_log (by exact_mod_cast h0) (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hm)
      _ = J := log_exp J

theorem logHeight_eval_bound {q : F[X]} {n : ℕ} (hq : q.natDegree ≤ n) {a b : ℝ}
    (hc : ∀ i, logHeight₁ (q.coeff i) ≤ a) {x : F} (hx : logHeight₁ x ≤ b) :
    logHeight₁ (q.eval x) ≤ finrank ℚ F * log (n + 1) + (n + 1) * (a + n * b) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ i ∈ Finset.range (n + 1), logHeight₁ (q.coeff i * x ^ i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (a + n * b) := Finset.sum_le_sum fun i hi => by
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h0 := zero_le_logHeight₁ x
        have hb : 0 ≤ b := h0.trans hx
        nlinarith [hc i]
    _ = (n + 1) * (a + n * b) := by simp; ring

theorem u_bound_polynomial_in_N {N J d Q a u : ℝ} (hN : 0 ≤ N) (left_kernel_of_one_minus_eps : 1 ≤ J) (hl : d * log (N + 1) ≤ N * N)
    (linear_le_tower : d * log 2 ≤ N) (hQ : Q ≤ d * log (N + 1) + (N + 1) * (J + N * (N * J)))
    (hA : a ≤ d * log (N + 1) + (N + 1) * (Q + N * (N * J))) (hu : u ≤ 2 * (d * log 2 + (a + Q) + J)) :
    u ≤ 32 * (N + 1) ^ 4 * J := by
  set M := N + 1 with matrix_def_proof
  have hM : 1 ≤ M := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have m1 : M ≤ M ^ 2 := by nlinarith
  have double_poly_map : M ^ 2 ≤ M ^ 3 := by nlinarith
  have implication_chain_3 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have aeval_ring_hom_transcendence_composite_result : M * J ≤ M ^ 2 * J := mul_le_mul_of_nonneg_right m1 j_squared_eq_neg_one
  have j_cusp_form_discriminant_decay : M ^ 2 * J ≤ M ^ 3 * J := mul_le_mul_of_nonneg_right double_poly_map j_squared_eq_neg_one
  have h_main_implication : M ^ 3 * J ≤ M ^ 4 * J := mul_le_mul_of_nonneg_right implication_chain_3 j_squared_eq_neg_one
  have ring_int_embedding : J ≤ M * J := by nlinarith
  have n1 : N ≤ M * J := by nlinarith
  have shift_two : N * N ≤ M ^ 2 * J := by nlinarith
  have degree_triple : N * (N * J) ≤ M ^ 2 * J := by nlinarith
  have q_bracket_bound : Q ≤ 3 * (M ^ 3 * J) := by
    have : M * (J + N * (N * J)) ≤ M * (M * J + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have a1 : a ≤ 5 * (M ^ 4 * J) := by
    have : M * (Q + N * (N * J)) ≤ M * (3 * (M ^ 3 * J) + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem logHeight_ratio_bound_valuation_bounds_and_growth {n d : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (hF : finrank ℚ F ≤ n) (hdn : d ≤ n)
    {A : F[X][X]} {B : F[X]} (hAB : bounded_degree_poly_pair (fun c => logHeight₁ c ≤ J) d n A B) {α β x y : F}
    (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ ((A.evalEval x y / B.eval x - α) / (A.evalEval x y / B.eval x - β)) ≤
      32 * (n + 1) ^ 4 * J := by
  obtain ⟨normalized_cross_term, h_chart_def, -, h_l1_norm_height, hS, hSB⟩ := hAB
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have nonvanishing_log_representation : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have h_log_nonneg_8 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd nonvanishing_log_representation h_log_nonneg_8 hN
  have linear_le_tower : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  set Q := (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (J + n * (n * J)) with hQ
  have hc : ∀ i, logHeight₁ ((A.coeff i).eval x) ≤ Q := fun i => logHeight_eval_bound (h_chart_def i) (hS i) hx
  have hB : logHeight₁ (B.eval x) ≤ Q := logHeight_eval_bound h_l1_norm_height hSB hx
  have hA : logHeight₁ (A.evalEval x y) ≤ (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (Q + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    refine logHeight_eval_bound (natDegree_map_le.trans (by omega)) (fun i => ?_) hy
    rw [coeff_map, coe_evalRingHom]
    exact hc i
  set s := A.evalEval x y / B.eval x
  have hs : logHeight₁ s ≤ logHeight₁ (A.evalEval x y) + Q := by
    have h := logHeight₁_mul_le (A.evalEval x y) (B.eval x)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith
  have hsub : ∀ c : F, logHeight₁ c ≤ J →
      logHeight₁ (s - c) ≤ finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J := fun c hc' => by
    have := logHeight₁_sub_le s c
    rw [totalWeight_eq_finrank] at this
    linarith
  have hu : logHeight₁ ((s - α) / (s - β)) ≤
      2 * (finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J) := by
    have h := logHeight₁_mul_le (s - α) (s - β)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith [hsub α hα, hsub β hβ]
  exact u_bound_polynomial_in_N hN left_kernel_of_one_minus_eps hl linear_le_tower le_rfl hA hu
end measure_minkowski_constructions

section Line
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem cons_zero_extend_base_case_at_zero : bounded_height_framework.height_bound_conjectures.cons_zero_extend (fun _ : Fin 1 => (1 : F)) 0 = 0 := rfl

omit [NumberField F] in
theorem cons_zero_extend_base_case_at_one : bounded_height_framework.height_bound_conjectures.cons_zero_extend (fun _ : Fin 1 => (1 : F)) 1 = 1 := rfl

theorem good_tuple_condition_base_case : good_tuple_condition_height_bound_conjectures_2 (fun _ : Fin 1 => (1 : F)) := by
  refine ⟨rfl, fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [bounded_height_framework.height_bound_conjectures.cons_zero_extend]

omit [NumberField F] in
theorem base_case_monomial_eval_equals_x_times_x_minus_one (x : F) : prod_x_minus_elements (fun _ : Fin 1 => (1 : F)) x = x * (x - 1) := by
  simp [prod_x_minus_elements, Fin.prod_univ_two, cons_zero_extend_base_case_at_zero, cons_zero_extend_base_case_at_one]

theorem base_case_nonvanishing_set_is_union_of_nonzero_conditions (x : F) :
    nonvanishing_set_of_rho (fun _ : Fin 1 => (1 : F)) x = {v | valuation_log_at v x ≠ 0 ∨ valuation_log_at v (x - 1) ≠ 0} := by
  ext v
  simp [nonvanishing_set_of_rho, Fin.exists_fin_two, cons_zero_extend_base_case_at_zero, cons_zero_extend_base_case_at_one]

theorem base_case_log_height_equals_log_of_ratio {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    log_height_of_inverses (fun _ : Fin 1 => (1 : F)) x = logHeight₁ ((x - 1) / x) := by
  rw [logHeight₁_div_eq_logHeight, log_height_of_inverses]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : ![x - 1, x] = (x * (x - 1)) • (fun a : Fin 2 => (x - bounded_height_framework.height_bound_conjectures.cons_zero_extend (fun _ : Fin 1 => (1 : F)) a)⁻¹) := by
    ext a
    fin_cases a <;> simp [cons_zero_extend_base_case_at_zero, cons_zero_extend_base_case_at_one] <;> field_simp
  rw [this, logHeight_smul_eq_logHeight _ (mul_ne_zero h0 hx1)]

theorem spectrum_sum_lower_bound {y : F} (hy : y ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, 0 < valuation_log_at v y) : sum_of_weights_over_set S ≤ logHeight₁ y := by
  have hfin : {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v y ≠ 0}.Finite := height_one_spectrum_main_finiteness F y hy
  have h_finite : S.Finite := hfin.subset fun v boolean_component_weight => (hS v boolean_component_weight).ne'
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ local_height_weight v := fun v => Real.log_natCast_nonneg _
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) => max 0 (valuation_log_at v y : ℝ) * local_height_weight v) ⊆
      hfin.toFinset := by
    intro v boolean_component_weight
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply boolean_component_weight
    simp [h]
  have morphism_evaluation_at_points := composition_property_holds (negative_part_log_height_bound_holds finite_place_log_formula_holds) valuation_of_inverse_is_negation F y
  rw [finsum_eq_sum_of_support_subset _ hsupp] at morphism_evaluation_at_points
  rw [sum_of_weights_over_set, finsum_mem_eq_finite_toFinset_sum _ h_finite]
  refine le_trans ?_ morphism_evaluation_at_points
  calc ∑ v ∈ h_finite.toFinset, local_height_weight v ≤ ∑ v ∈ h_finite.toFinset, max 0 (valuation_log_at v y : ℝ) * local_height_weight v :=
        Finset.sum_le_sum fun v boolean_component_weight => by
          have h1 : (1 : ℝ) ≤ valuation_log_at v y := by exact_mod_cast hS v (by simpa using boolean_component_weight)
          nlinarith [le_max_right (0 : ℝ) (valuation_log_at v y), hnn v]
    _ ≤ ∑ v ∈ hfin.toFinset, max 0 (valuation_log_at v y : ℝ) * local_height_weight v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v boolean_component_weight => by
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at boolean_component_weight ⊢
            exact (hS v boolean_component_weight).ne')
          (fun v _ _ => mul_nonneg (le_max_left _ _) (hnn v))

end Line

section Data
variable {F : Type} [Field F]

def collect_relevant_elements (p r : F[X]) (α β : F) (n : ℕ) : List F :=
  [α, β, α - β, p.eval α, p.eval β] ++ (List.range (n + 1)).map p.coeff ++ (List.range (n + 1)).map r.coeff

theorem collect_relevant_elements_length (p r : F[X]) (α β : F) (n : ℕ) : (collect_relevant_elements p r α β n).length = 2 * n + 7 := by
  simp [collect_relevant_elements]
  ring

def indexed_relevant_elements (p r : F[X]) (α β : F) (n m : ℕ) : Fin m → F := fun j => (collect_relevant_elements p r α β n).getD j 0

theorem surjectivity_onto_set {p r : F[X]} {α β c : F} {n m : ℕ} (hm : 2 * n + 7 ≤ m)
    (hc : c ∈ collect_relevant_elements p r α β n) : ∃ j, indexed_relevant_elements p r α β n m j = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < m := by rw [collect_relevant_elements_length] at hi; omega
  exact ⟨⟨i, hi'⟩, List.getD_eq_getElem _ _ hi⟩

theorem sequence_element_in_set_or_zero {p r : F[X]} {α β : F} {n m : ℕ} (j : Fin m) :
    indexed_relevant_elements p r α β n m j ∈ collect_relevant_elements p r α β n ∨ indexed_relevant_elements p r α β n m j = 0 := by
  simp only [indexed_relevant_elements]
  by_cases h : (j : ℕ) < (collect_relevant_elements p r α β n).length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

theorem coeff_p_in_set {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : p.coeff i ∈ collect_relevant_elements p r α β n := by
  simp only [collect_relevant_elements, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

theorem coeff_r_in_set {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : r.coeff i ∈ collect_relevant_elements p r α β n := by
  simp only [collect_relevant_elements, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨i, by omega, rfl⟩

theorem mobsius_injectivity {α β s t : F} (hαβ : α ≠ β) (hs : s ≠ β) (ht : t ≠ β)
    (h : (s - α) / (s - β) = (t - α) / (t - β)) : s = t := by
  rw [div_eq_div_iff (sub_ne_zero.2 hs) (sub_ne_zero.2 ht)] at h
  have h' : (α - β) * (s - t) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hαβ
  · exact sub_eq_zero.1 h1

end Data

theorem lift_function_inequalities {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    n * n + 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G' n := by
  have h := hG.1
  have a2 : n + 2 ≤ G^[2] n := h.sum_le_iterate_bound 2 n
  have degree_formula_local_embedding_approximation : 1000 ≤ G^[2] n := h.thousand_le_double_iterate n
  have two_pow_le_ack_three : (n + 1) ^ 4 ≤ G^[3] n := h.two_pow_q_le_C (by omega : n + 1 ≤ G^[2] n) (by omega : 4 ≤ G^[2] n)
  have galois_division_valuation : 32 * (n + 1) ^ 4 ≤ G^[4] n :=
    h.entropy_subadditive (h.up (by omega : 32 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) two_pow_le_ack_three
  have transfer_integral_closure : 32 * (n + 1) ^ 4 * (n + 1) ≤ G^[5] n :=
    h.entropy_subadditive galois_division_valuation (h.up (by omega : n + 1 ≤ G^[2] n) (by norm_num : 2 ≤ 4))
  have auxiliary_lie_divisor_coefficient_bound : G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[6] n := h.iterate_bound_apply_g transfer_integral_closure
  have matrix_divisibility_implies_subspace_preservation : n ^ 3 ≤ G^[3] n := h.two_pow_q_le_C (by omega : n ≤ G^[2] n) (by omega : 3 ≤ G^[2] n)
  have four_element_fin_vector : 16 * n ^ 3 ≤ G^[4] n := h.entropy_subadditive (h.up (by omega : 16 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) matrix_divisibility_implies_subspace_preservation
  have main_classification_result : 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[7] n :=
    h.entropy_subadditive (h.up four_element_fin_vector (by norm_num : 4 ≤ 6)) auxiliary_lie_divisor_coefficient_bound
  have main_theorem_chain_2_main_implication_chains : n * n ≤ G^[3] n := h.entropy_subadditive (by omega : n ≤ G^[2] n) (by omega : n ≤ G^[2] n)
  exact hG.le (h.c_plus_8_le_C (h.up main_theorem_chain_2_main_implication_chains (by norm_num : 3 ≤ 7)) main_classification_result) (by norm_num)

theorem log_height_bound_set_elements {F : Type} [Field F] [NumberField F] {n : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hF : finrank ℚ F ≤ n) {p r : F[X]} {α β : F} (hpd : p.natDegree ≤ n) (hp : ∀ i, logHeight₁ (p.coeff i) ≤ J)
    (hr : ∀ i, logHeight₁ (r.coeff i) ≤ J) (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) :
    ∀ c ∈ collect_relevant_elements p r α β n, logHeight₁ c ≤ 32 * (n + 1) ^ 4 * J := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have nonvanishing_log_representation : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have h_log_nonneg_8 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd nonvanishing_log_representation h_log_nonneg_8 hN
  have linear_le_tower : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  have hM2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ x : ℝ, x ≤ 3 * ((n : ℝ) + 1) ^ 2 * J → x ≤ 32 * (n + 1) ^ 4 * J := fun x hx => by
    nlinarith
  have hJ1 : J ≤ 3 * ((n : ℝ) + 1) ^ 2 * J := by nlinarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ a : F, logHeight₁ a ≤ J → logHeight₁ (p.eval a) ≤ 32 * (n + 1) ^ 4 * J := fun a ha => by
    refine key _ ((logHeight_eval_bound hpd hp ha).trans ?_)
    nlinarith
  intro c hc
  simp only [collect_relevant_elements, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with ((h | h | h | h | h | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact h ▸ key _ (hα.trans hJ1)
  · exact h ▸ key _ (hβ.trans hJ1)
  · rw [h]
    refine key _ ((logHeight₁_sub_le α β).trans ?_)
    rw [totalWeight_eq_finrank]
    nlinarith
  · exact h ▸ homogeneous_form_eval_diophantine_approximation_main_2 α hα
  · exact h ▸ homogeneous_form_eval_diophantine_approximation_main_2 β hβ
  · simp at h
  · exact key _ ((hp i).trans hJ1)
  · exact key _ ((hr i).trans hJ1)

theorem filter_card_bound_valuation_bounds_and_growth {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (E : Finset ℤ) (h_nat_degree_bound : P.Monic)
    (total_coeff_degree : bounded_bivariate_polynomial P n) (morphism_evaluation_at_points : bounded_height_rational_points P J T) (hE : E.card ≤ n) :
    (T.filter fun z => z 0 ∈ E).card ≤ n * n := by
  classical
  refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ?_)
  · set q := P.map (evalRingHom (e : ℚ)) with hq_def
    have hq : q.Monic := h_nat_degree_bound.map _
    have zero_character_bounded_denominator : q ≠ 0 := hq.ne_zero
    refine (Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (t := q.roots.toFinset) ?_ ?_).trans ?_
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots zero_character_bounded_denominator, IsRoot.def, hq_def, map_evalRingHom_eval, ← hz.2]
      exact (morphism_evaluation_at_points z hz.1.1).2
    · intro z hz z' hz' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz hz'
      funext i
      fin_cases i
      · show z 0 = z' 0
        rw [hz.2, hz'.2]
      · show z 1 = z' 1
        have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
        exact_mod_cast h'
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [hq_def, h_nat_degree_bound.natDegree_map]; exact total_coeff_degree.1))
  · refine (Finset.card_le_card fun e he => ?_).trans hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hz).2

end valuation_bounds_and_growth

open valuation_bounds_and_growth in
theorem main_conclusion_from_lift_diophantine_counting_height_bounds (common : common_zeros_bound) (G G' : ℕ → ℕ) (hG : bounded_height_framework.V.algebraic_independence_bounding.Lift G G')
    (line : line_counting_bound G) : height_and_cardinality_bounds G' quadratic_factorization_of_rational_function := by
  classical
  intro n J P T F _ _ left_kernel_of_one_minus_eps h_nat_degree_bound hirr total_coeff_degree morphism_evaluation_at_points hF hD
  obtain ⟨A, B, p, r, α, β, E, hAB, h_chart_def, hαβ, hpα, prime_dvd_pow, hpd, hrd, hSα, h_outside_eq_one, h_discriminant_3, hE, hT⟩ := hD
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  set n' := 32 * (n + 1) ^ 4 * (n + 1) with hn'
  set J' : ℝ := 32 * (n + 1) ^ 4 * J with hJ'
  have hK : (1 : ℝ) ≤ 32 * (n + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (n + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have j_plus_one_le : J ≤ J' := by nlinarith
  have size_bound : 2 * n + 7 ≤ n' := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hnn' : n ≤ n' := by omega
  set iterated_tower_bounds := T.filter fun z => z 0 ∉ E
  set s : (Fin 2 → ℤ) → F := fun z => valuation_apply_x A B z with hs
  set u : (Fin 2 → ℤ) → F := fun z => (s z - α) / (s z - β) with hu
  have w_matrix_bound : ∀ z ∈ iterated_tower_bounds, B.eval (z 0 : F) ≠ 0 ∧
      (z 0 : F) * (s z - α) * (s z - β) * r.eval (s z) = p.eval (s z) := fun z hz =>
    hT z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  have hsα : ∀ z ∈ iterated_tower_bounds, s z ≠ α := fun z hz h => hpα (by
    have := (w_matrix_bound z hz).2
    rw [h] at this
    simpa using this.symm)
  have support_subset_s : ∀ z ∈ iterated_tower_bounds, s z ≠ β := fun z hz h => prime_dvd_pow (by
    have := (w_matrix_bound z hz).2
    rw [h] at this
    simpa using this.symm)
  have last_component_2 : ∀ x ∈ iterated_tower_bounds.image u, (iterated_tower_bounds.filter fun z => u z = x).card ≤ 16 * n ^ 3 := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hx
    set c := s z₀
    set H : F[X][X] := A - C (C c * B)
    have h_alg_indep_apply : H ≠ 0 := sub_ne_zero.2 (h_chart_def c)
    have moller_character_formula : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hAB.1
    have h_diff_on_ball_2 : H.natDegree < P.natDegree :=
      (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; exact max_lt hAB.1 moller_character_formula)
    have h_continuous_on : ∀ i, (H.coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_sub, coeff_C]
      refine (natDegree_sub_le _ _).trans (max_le (hAB.2.1 i) ?_)
      split_ifs
      · exact (natDegree_C_mul_le _ _).trans hAB.2.2.2.1
      · simp
    have hc := common F n P H h_nat_degree_bound hirr total_coeff_degree h_alg_indep_apply h_diff_on_ball_2 h_continuous_on
    have hsub : (↑(iterated_tower_bounds.filter fun z => u z = u z₀) : Set (Fin 2 → ℤ)) ⊆
        {z | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      obtain ⟨hypothesis_z, hzu⟩ := hz
      refine ⟨(morphism_evaluation_at_points z (Finset.mem_filter.1 hypothesis_z).1).2, ?_⟩
      have log_height_upper_bound_height_bounds_and_monotonicity : s z = c := mobsius_injectivity hαβ (support_subset_s z hypothesis_z) (support_subset_s z₀ hz₀) hzu
      have hB0 := (w_matrix_bound z hypothesis_z).1
      have boolean_component_weight : valuation_apply_x A B z = c := log_height_upper_bound_height_bounds_and_monotonicity
      unfold valuation_apply_x at boolean_component_weight
      rw [div_eq_iff hB0] at boolean_component_weight
      rw [evalEval_sub, evalEval_C, eval_mul, eval_C, boolean_component_weight]
      ring
    have := (Set.encard_le_encard hsub).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

  set X := iterated_tower_bounds.image u
  set ρ : Fin 1 → F := fun _ => 1
  set w := indexed_relevant_elements p r α β n n'
  have h_log_height_5 := log_height_bound_set_elements left_kernel_of_one_minus_eps hF.1 hpd (fun i => (h_discriminant_3 i).1) (fun i => (h_discriminant_3 i).2) hSα h_outside_eq_one
  have hwH : ∀ j, logHeight₁ (w j) ≤ J' := fun j => by
    change logHeight₁ (indexed_relevant_elements p r α β n n' j) ≤ J'
    rcases sequence_element_in_set_or_zero (p := p) (r := r) (α := α) (β := β) (n := n) j with h | h
    · exact h_log_height_5 _ h
    · rw [h, logHeight₁_zero]; linarith
  have hX : ∀ x ∈ X, prod_x_minus_elements ρ x ≠ 0 ∧ logHeight₁ x ≤ J' ∧ ∀ x₀ ∈ X,
      sum_of_weights_over_set (nonvanishing_set_of_rho ρ x \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀ ∪ nonvanishing_spectrum_set w)) ≤ log_height_of_inverses ρ x + n' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hsa : s z - α ≠ 0 := sub_ne_zero.2 (hsα z hz)
    have quadratic_form_bound_by_rank : s z - β ≠ 0 := sub_ne_zero.2 (support_subset_s z hz)
    have hu0 : u z ≠ 0 := div_ne_zero hsa quadratic_form_bound_by_rank
    have hu1 : u z ≠ 1 := fun h => hαβ (by
      have := (div_eq_one_iff_eq quadratic_form_bound_by_rank).1 h
      linear_combination -this)
    refine ⟨by rw [base_case_monomial_eval_equals_x_times_x_minus_one]; exact mul_ne_zero hu0 (sub_ne_zero.2 hu1), ?_, fun x₀ _ => ?_⟩
    · have hzb := (morphism_evaluation_at_points z (Finset.mem_filter.1 hz).1).1
      have hd : (finrank ℚ F : ℝ) * J ≤ n * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hF.1) j_squared_eq_neg_one
      exact logHeight_ratio_bound_valuation_bounds_and_growth left_kernel_of_one_minus_eps hF.1 total_coeff_degree.1 hAB hSα h_outside_eq_one ((logHeight_bound_by_abs j_squared_eq_neg_one (hzb 0)).trans hd)
        ((logHeight_bound_by_abs j_squared_eq_neg_one (hzb 1)).trans hd)
    · rw [base_case_log_height_equals_log_of_ratio hu0 hu1]
      refine (spectrum_sum_lower_bound (div_ne_zero (sub_ne_zero.2 hu1) hu0) fun v boolean_component_weight => ?_).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      obtain ⟨hvm, v_none_eq_x⟩ := boolean_component_weight
      rw [base_case_nonvanishing_set_is_union_of_nonzero_conditions] at hvm
      have hvw : v ∉ nonvanishing_spectrum_set w := fun h => v_none_eq_x (Or.inr h)
      have add_order_eq_n : ∀ c ∈ collect_relevant_elements p r α β n, valuation_log_at v c = 0 := fun c hc => by
        obtain ⟨j, hj⟩ := surjectivity_onto_set size_bound hc
        by_contra h
        exact hvw ⟨j, by show valuation_log_at v (indexed_relevant_elements p r α β n n' j) ≠ 0; rw [hj]; exact h⟩
      have hp : ∀ i, v.valuation F (p.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuation_eq_one_implies_unit_norm v (add_order_eq_n _ (coeff_p_in_set hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hr : ∀ i, v.valuation F (r.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuation_eq_one_implies_unit_norm v (add_order_eq_n _ (coeff_r_in_set hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      exact valuation_ratio_positive v (z 0) hp hr (valuation_eq_one_implies_unit_norm v (add_order_eq_n α (by simp [collect_relevant_elements])))
        (valuation_eq_one_implies_unit_norm v (add_order_eq_n β (by simp [collect_relevant_elements])))
        (zero_implies_valuation_one v (sub_ne_zero.2 hαβ) (add_order_eq_n _ (by simp [collect_relevant_elements])))
        (zero_implies_valuation_one v hpα (add_order_eq_n _ (by simp [collect_relevant_elements])))
        (zero_implies_valuation_one v prime_dvd_pow (add_order_eq_n _ (by simp [collect_relevant_elements]))) (hsα z hz) (support_subset_s z hz) (w_matrix_bound z hz).2 hvm
  have has_deriv_at_smul_single := line 0 n' J' F ρ w X (Nat.zero_le _) ⟨hF.1.trans hnn', hF.2.trans j_plus_one_le⟩ (left_kernel_of_one_minus_eps.trans j_plus_one_le)
    good_tuple_condition_base_case (fun _ => by show logHeight₁ (1 : F) ≤ J'; rw [logHeight₁_one]; linarith) hwH hX
  have h1 := filter_card_bound_valuation_bounds_and_growth E h_nat_degree_bound total_coeff_degree morphism_evaluation_at_points hE
  have h2 : iterated_tower_bounds.card ≤ 16 * n ^ 3 * X.card := Finset.card_le_mul_card_image _ _ last_component_2
  have hsplit : (T.filter fun z => z 0 ∈ E).card + iterated_tower_bounds.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have exp_nilpotent_intertiner : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    refine exp_le_exp.2 ?_
    have n_prime_eq : ((n' : ℕ) : ℝ) = 32 * ((n : ℝ) + 1) ^ 4 * (n + 1) := by rw [hn']; push_cast; ring
    rw [n_prime_eq, hJ', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have fourier_parity : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have h_gap_strict := lift_function_inequalities hG n
  have hcast : (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * X.card := by
    have : T.card ≤ n * n + 16 * n ^ 3 * X.card := by omega
    exact_mod_cast this
  have h_poly_bound_2 : ((n * n + 16 * n ^ 3 * G n' : ℕ) : ℝ) ≤ G' n := by exact_mod_cast h_gap_strict
  push_cast at h_poly_bound_2
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  calc (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * (G n' * exp (J / (n + 1))) := by
        refine hcast.trans ?_
        gcongr
        exact has_deriv_at_smul_single.trans (mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (Nat.cast_nonneg _))
    _ ≤ (n * n + 16 * n ^ 3 * G n') * exp (J / (n + 1)) := by
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith
    _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right h_poly_bound_2 (exp_pos _).le

end valuation_height_bounds_4.diophantine_counting_height_bounds
