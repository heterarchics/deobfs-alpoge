module

public import Proofs.indexed_family_kernel_bounds
public import Proofs.bounded_vector_construction
public import Proofs.row_update_decay
import Proofs.independent_convergence_bounds
import Proofs.transport_measure_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update
open measure_minkowski_constructions measure_minkowski_constructions.ultrafilter_growth_data

section Frames
variable {n : ℕ}

theorem zero_eq_id (Z : seminorm_structure n → indexed_integer_family_abbrev) : apply_group_element_at_index (0 : triplet_structure integer_sequences) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [apply_group_element_at_index]

def partial_update_def_adjugate_partial_update (s : Finset (partition_block n)) (y : triplet_structure integer_sequences) (Z : seminorm_structure n → indexed_integer_family_abbrev) : seminorm_structure n → indexed_integer_family_abbrev
  | (β, false) => if β ∈ s then Z (β, false) + y β.b_matrix_equality_from_gamma • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partial_update_empty_eq_id (y : triplet_structure integer_sequences) (Z : seminorm_structure n → indexed_integer_family_abbrev) : partial_update_def_adjugate_partial_update ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partial_update_def_adjugate_partial_update]

theorem partial_update_univ_eq (y : triplet_structure integer_sequences) (Z : seminorm_structure n → indexed_integer_family_abbrev) : partial_update_def_adjugate_partial_update Finset.univ y Z = apply_group_element_at_index y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partial_update_def_adjugate_partial_update, apply_group_element_at_index]

theorem insert_step_decomposition {s : Finset (partition_block n)} {β : partition_block n} (hβ : β ∉ s) (y : triplet_structure integer_sequences) (Z : seminorm_structure n → indexed_integer_family_abbrev) :
    partial_update_def_adjugate_partial_update (insert β s) y Z = row_update_decay.apply_equiv_x (β, false) (β, true) (y β.b_matrix_equality_from_gamma) (partial_update_def_adjugate_partial_update s y Z) := by
  funext ⟨α, b⟩
  cases b
  · by_cases h : α = β
    · subst h
      simp [partial_update_def_adjugate_partial_update, row_update_decay.apply_equiv_x, hβ]
    · simp [partial_update_def_adjugate_partial_update, row_update_decay.apply_equiv_x, h]
  · simp [partial_update_def_adjugate_partial_update, row_update_decay.apply_equiv_x]

theorem induction_on_update {P : (seminorm_structure n → indexed_integer_family_abbrev) → Prop} {y : triplet_structure integer_sequences} {Z : seminorm_structure n → indexed_integer_family_abbrev} (base : P Z)
    (step : ∀ V β, P V → P (row_update_decay.apply_equiv_x (β, false) (β, true) (y β.b_matrix_equality_from_gamma) V)) : P (apply_group_element_at_index y Z) := by
  have key : ∀ s : Finset (partition_block n), P (partial_update_def_adjugate_partial_update s y Z) := by
    intro s
    refine Finset.induction_on s (by simpa [partial_update_empty_eq_id] using base) ?_
    intro β s hβ ih
    rw [insert_step_decomposition hβ]
    exact step _ _ ih
  simpa [partial_update_univ_eq] using key Finset.univ

def adjugate_matrix_additive_endomorphism {A : Type} [CommRing A] (y : triplet_structure A) : (seminorm_structure n → A) →+ (seminorm_structure n → A) where
  toFun := apply_group_element_at_index y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [apply_group_element_at_index]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [apply_group_element_at_index, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem is_surjective_x {A : Type} [CommRing A] (y : triplet_structure A) :
    Function.Surjective (adjugate_matrix_additive_endomorphism (n := n) y) := by
  intro v
  refine ⟨apply_group_element_at_index (-y) v, ?_⟩
  funext ⟨β, b⟩
  cases b
  · show apply_group_element_at_index y (apply_group_element_at_index (-y) v) (β, false) = v (β, false)
    simp only [apply_group_element_at_index, Pi.neg_apply, smul_eq_mul]
    ring
  · rfl

end Frames

section Weights
variable {n : ℕ}

theorem eq_six_iff_none {β : partition_block n} : β.b_matrix_equality_from_gamma = 6 ↔ β = none := by
  rcases β with _ | ⟨a, j⟩
  · simp [partition_block.b_matrix_equality_from_gamma]
  · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
    simp [partition_block.b_matrix_equality_from_gamma, this]

theorem indexed_element_degree_bounded_by_n (hn : 0 < n) (β : partition_block n) : β.snd_2 < n := by
  rcases β with _ | ⟨a, j⟩
  · simpa [partition_block.snd_2] using hn
  · simp [partition_block.snd_2]

def prime_exponent_existence (hn : 0 < n) (β : partition_block n) : Fin n := ⟨β.snd_2, indexed_element_degree_bounded_by_n hn β⟩

def one_point_case_split_teichmuller_lift_aggregation (s t : partition_block n → ℝ≥0) (α : seminorm_structure n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_equals_composition (hn : 0 < n) (s t : partition_block n → ℝ≥0) :
    wt s t = indicator_offset_lift (fun α => prime_exponent_existence hn α.1) (one_point_case_split_teichmuller_lift_aggregation s t) := by
  funext ⟨⟨β, b⟩, j⟩
  simp [wt, indicator_offset_lift, character_existence_on_fiber, prime_exponent_existence, one_point_case_split_teichmuller_lift_aggregation, Fin.ext_iff]

theorem wt_at_false_tag (hn : 0 < n) (s t : partition_block n → ℝ≥0) (β : partition_block n) (j : Fin n) :
    wt s t ((β, false), j) = character_existence_on_fiber (prime_exponent_existence hn β) (s β) j := by
  simp [wt, character_existence_on_fiber, prime_exponent_existence, Fin.ext_iff]

theorem wt_at_true_tag (hn : 0 < n) (s t : partition_block n → ℝ≥0) (β : partition_block n) (j : Fin n) :
    wt s t ((β, true), j) = character_existence_on_fiber (prime_exponent_existence hn β) (t β) j := by
  simp [wt, character_existence_on_fiber, prime_exponent_existence, Fin.ext_iff]

theorem weight_mult_additive (s s' t t' : partition_block n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul_transference_main (ξ : ℝ≥0) (s t : partition_block n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero_iff_transference_main (hn : 0 < n) {s t : partition_block n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨funext fun β => ?_, funext fun β => ?_⟩
    · simpa [wt_at_false_tag hn, character_existence_on_fiber] using congrFun h ((β, false), prime_exponent_existence hn β)
    · simpa [wt_at_true_tag hn, character_existence_on_fiber] using congrFun h ((β, true), prime_exponent_existence hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem wt_indicator_none_false (hn : 0 < n) {s : partition_block n → ℝ≥0} (hs : ∀ β, s β = if partition_block.b_matrix_equality_from_gamma β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then character_existence_on_fiber (prime_exponent_existence hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · rw [wt_at_false_tag hn, hs β]
    rcases β with _ | ⟨a, k⟩
    · simp [partition_block.b_matrix_equality_from_gamma]
    · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
      simp [partition_block.b_matrix_equality_from_gamma, this, character_existence_on_fiber]
  · simp [wt]

end Weights

theorem K_operator_vanishes {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev}
    (h : cone_framework.compatible_family_truncated_gauge_approximation R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.K_operator_as_linear_combination Z h.1 h.2
  have hs := c.comb_squared_distance_formula a 0
  rw [hc, e, ← hc, c.transform_zero_vanishes, dist_self, bilinear_form_expansion_measure_minkowski_constructions_3] at hs
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hs
  have nn : ∀ α (j j' : Fin R.n), 0 ≤ (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) :=
    fun _ _ _ => by have := W.kappa_pos_2; positivity
  have hS : ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) = 0 := by simpa using hs.symm
  funext ⟨α, j⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => nn α j j').1 hS α (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    nn α j j').1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nn α j j').1 h2 j (Finset.mem_univ _)
  have hp : (0 : ℝ) < (min (j : ℕ) j + 1) * W.κ := by have := W.kappa_pos_2; positivity
  have : (a (α, j) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hp.ne'
  simpa using this

variable {R : ultrafilter_growth_data}

theorem ratio_over_J_tendsto_zero_adjugate_partial_update_3 : Tendsto (fun i => R.log_J_squared i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R))
  refine h.congr fun i => ?_
  simp [Function.comp, ultrafilter_growth_data.log_J_squared]

theorem scaled_ratio_tendsto_t (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R)).eventually_gt_atTop 0] with i hi
  rw [mul_div_assoc, div_self hi.ne', mul_one]

theorem is_small_and_zero : R.sequence_growth_bounds R.log_J_squared ∧ R.weight_function_sieve_bilinear_intersection_axioms R.log_J_squared = 0 := by
  exact measure_minkowski_constructions.ultrafilter_growth_data.property_from_lower_bound_and_limit (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    ratio_over_J_tendsto_zero_adjugate_partial_update_3

theorem scaled_J_is_small_and_limit_t {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.sequence_growth_bounds (fun i => t * R.J i) ∧ R.weight_function_sieve_bilinear_intersection_axioms (fun i => t * R.J i) = t := by
  refine measure_minkowski_constructions.ultrafilter_growth_data.property_from_lower_bound_and_limit ?_ h2 (scaled_ratio_tendsto_t t)
  filter_upwards [(ratio_over_J_tendsto_zero_adjugate_partial_update_3 (R := R)).eventually (gt_mem_nhds h0),
    (measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R)).eventually_gt_atTop 0] with i h1 left_kernel_of_one_minus_eps
  rw [div_lt_iff₀ left_kernel_of_one_minus_eps] at h1
  exact h1.le

theorem log_abs_u_over_J_tendsto_limit_adjugate_partial_update_3 {u : integer_sequences} (h : R.subexponential_growth_ultrafilter_limit_independence u) :
    Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  obtain ⟨C, hC⟩ := h
  refine measure_minkowski_constructions.ultrafilter_growth_data.bounded_seq_converges_along_R_U (C := |C|) ?_
  filter_upwards [hC, (measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R)).eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  have h_last_bound_4 : 0 ≤ Real.log (max 1 |(u i : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 |(u i : ℝ)|) ≤ |C| * R.J i := by
    rcases le_total 1 |(u i : ℝ)| with h1 | h1
    · rw [max_eq_right h1]
      calc Real.log |(u i : ℝ)| ≤ C * R.J i := by
            rw [Real.log_le_iff_le_exp (by linarith)]; exact hi
        _ ≤ |C| * R.J i := mul_le_mul_of_nonneg_right (le_abs_self C) left_kernel_of_one_minus_eps.le
    · rw [max_eq_left h1, Real.log_one]; positivity
  rw [abs_div, abs_of_nonneg h_last_bound_4, abs_of_pos left_kernel_of_one_minus_eps, div_le_iff₀ left_kernel_of_one_minus_eps]
  exact hl

theorem log_const_over_J_tendsto_zero (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R))

theorem exp_bound_from_log_ratio {u : integer_sequences} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r))
    (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.log_J_squared i) ≤ Real.exp (t * R.J i) := by
  have hA := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R))
  have h2 : Tendsto (fun i => (Real.log (R.J i) + R.log_J_squared i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hA.add (ratio_over_J_tendsto_zero_adjugate_partial_update_3 (R := R))
    rw [add_zero] at this
    refine this.congr fun i => ?_
    simp [Function.comp, add_div]
  have h1 := h.eventually (gt_mem_nhds (show r < r + (t - r) / 2 by linarith))
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (t - r) / 2 by linarith))
  filter_upwards [h1, h3, (measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R)).eventually_gt_atTop 0] with i h1 h3 left_kernel_of_one_minus_eps
  rw [div_lt_iff₀ left_kernel_of_one_minus_eps] at h1 h3
  have hm : 0 < max 1 |(u i : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc R.J i * |(u i : ℝ)| * Real.exp (R.log_J_squared i)
      ≤ R.J i * max 1 |(u i : ℝ)| * Real.exp (R.log_J_squared i) := by gcongr; exact le_max_right _ _
    _ = Real.exp (Real.log (R.J i) + Real.log (max 1 |(u i : ℝ)|) + R.log_J_squared i) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log left_kernel_of_one_minus_eps, Real.exp_log hm]
    _ ≤ Real.exp (t * R.J i) := Real.exp_le_exp.2 (by linarith)

theorem scalar_mult_preserves_adjugate_partial_update {X : indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds X R.log_J_squared) (c : ℤ) : R.choice_admissibility ((c : integer_sequences) • X) := by
  intro ε hε
  refine row_update_decay.bounded_scalar_preserves_relation h.congr_ae_exp _ ?_
  filter_upwards [exp_bound_from_log_ratio (u := fun _ => c) (log_const_over_J_tendsto_zero c) hε,
    (measure_minkowski_constructions.ultrafilter_growth_data.tendsto_R_J_atTop (R := R)).eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  have e : |((c : integer_sequences) i : ℝ)| = |(c : ℝ)| := by simp
  rw [e]
  calc |(c : ℝ)| * Real.exp (R.log_J_squared i) ≤ R.J i * |(c : ℝ)| * Real.exp (R.log_J_squared i) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) left_kernel_of_one_minus_eps
    _ ≤ _ := hi

theorem independent_product_vanishing {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z)
    {α γ : σ} (kernel_nonzero : γ ≠ α)
    (u : integer_sequences) : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((e7_structure.map (Z α i)).prod (e7_structure.map ((u • Z γ) i))) := by
  classical
  obtain ⟨hl, -, hn⟩ := h
  refine (hn.small_scalar_mul 3).mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => ?_
  have hg : Measurable fun ω α => Z α i ω := measurable_indexed_local_process fun α => hl α i
  set P := e7_structure.map fun ω α => Z α i ω
  set Q := Measure.pi fun α => uniform_measure_on_symmetric_interval (z α i)
  let f : (σ → ℤ) → ℤ × ℤ := fun v => (v α, u i * v γ)
  let fa : (σ → ℤ) → ℤ := fun v => v α
  let A_factorial_bound : (σ → ℤ) → ℤ := fun v => u i * v γ
  have auxiliary_complex_matrix_G_result : Measurable f := Measurable.of_discrete
  have measurable_fa : Measurable fa := Measurable.of_discrete
  have h_measurable_6 : Measurable A_factorial_bound := Measurable.of_discrete
  have e1 : e7_structure.map (fun ω => (Z α i ω, (u • Z γ) i ω)) = P.map f := by
    rw [Measure.map_map auxiliary_complex_matrix_G_result hg]; rfl
  have e2 : e7_structure.map (Z α i) = P.map fa := by rw [Measure.map_map measurable_fa hg]; rfl
  have g_inverse_lipschitz : e7_structure.map ((u • Z γ) i) = P.map A_factorial_bound := by rw [Measure.map_map h_measurable_6 hg]; rfl
  have mm : Measurable fun x : ℤ => u i * x := Measurable.of_discrete
  have eventually_property_c_at_top : Q.map f = (Q.map fa).prod (Q.map A_factorial_bound) := by
    have hf : f = Prod.map id (fun x : ℤ => u i * x) ∘ fun v => (v α, v γ) := rfl
    have hc : A_factorial_bound = (fun x : ℤ => u i * x) ∘ Function.eval γ := rfl
    rw [hf, ← Measure.map_map (measurable_id.prodMap mm) Measurable.of_discrete,
      measure_minkowski_constructions.transport_measure_bounds.pi_measure_map_pair _ kernel_nonzero.symm, ← Measure.map_prod_map _ _ measurable_id mm, hc,
      ← Measure.map_map mm (measurable_pi_apply γ)]
    simp [Q, fa, Measure.pi_map_eval]
  rw [e1, e2, g_inverse_lipschitz]
  have t1 : trace_sequence (P.map f) (Q.map f) ≤ trace_sequence P Q := total_variation_map_leq P Q f
  have t2 : trace_sequence (Q.map fa) (P.map fa) ≤ trace_sequence Q P := total_variation_map_leq Q P fa
  have sum_bounded_by_next_growth : trace_sequence (Q.map A_factorial_bound) (P.map A_factorial_bound) ≤ trace_sequence Q P := total_variation_map_leq Q P A_factorial_bound
  have opaque_implication_3 := total_variation_prod_leq_sum (Q.map fa) (P.map fa) (Q.map A_factorial_bound) (P.map A_factorial_bound)
  have implies_four_properties := total_variation_triangle_inequality (P.map f) (Q.map f) ((P.map fa).prod (P.map A_factorial_bound))
  rw [eventually_property_c_at_top] at t1 implies_four_properties
  rw [divergence_symmetric Q P] at t2 sum_bounded_by_next_growth
  linarith

end entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update
