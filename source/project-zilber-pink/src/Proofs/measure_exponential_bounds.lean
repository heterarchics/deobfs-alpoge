import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (measure_m_equals_opaque_constant)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace doubling_property

private theorem exp_ratio_bound_measure_exponential_bounds {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem measure_large_integers_zero (z₁ : ℝ) :
    (uniform_measure_on_symmetric_interval z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [uniform_measure_on_symmetric_interval, uniform_on_finite_set_real_measure_measure_minkowski_constructions_3 (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem floor_div_bound_measure_exponential_bounds (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have height_zero_real := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have rho_preserves_integral_subring : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast height_zero_real
  have single_dot_prod : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg rho_preserves_integral_subring]; linarith

theorem convolved_measure_bound (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    trace_sequence (((uniform_measure_on_symmetric_interval z₁).prod (uniform_measure_on_symmetric_interval (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (uniform_measure_on_symmetric_interval z) ≤
      8 * Real.exp (-x) := by
  set p := uniform_measure_on_symmetric_interval (z - Real.log u)
  set q := uniform_measure_on_symmetric_interval z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_u_in_r : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := uniform_mod_is_probability (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_approx_cond_3
  set gamma_existence_2 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set tuple_x : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = tuple_x ∘ gamma_existence_2 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_approx_cond_3]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (gamma_existence_2 ∘ sh)).map tuple_x := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_u_in_r]
    exact Real.exp_le_exp.2 (by linarith)
  have fourier_parity : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_ratio_bound_measure_exponential_bounds h₂
  have implies_euclidean_plane : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_u_in_r]
    exact exp_ratio_bound_measure_exponential_bounds h₁
  have lie_adj_intertwining : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans fourier_parity
  have exp_nilpotent_intertiner : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_u_in_r]
  have hA : trace_sequence ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := prod_map_swap_bound p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v boolean_component_weight => ?_
    · rw [hq, measure_large_integers_zero, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at boolean_component_weight
      refine (transport_shift_bound_measure_minkowski_constructions _ _).trans ?_
      rw [exp_nilpotent_intertiner, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := floor_div_bound_measure_exponential_bounds v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_prod_map : (p.prod q).map gamma_existence_2 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      trace_sequence ((p.prod q).map (gamma_existence_2 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_prod_map]
    exact (total_variation_map_leq _ _ gamma_existence_2).trans hA
  have := quotient_mod_is_probability z hu1
  have hC : trace_sequence (p.prod (q.map fun y => y % (u : ℤ))) (product_measure_def z u) ≤ 2 * Real.exp (-x) := by
    refine (total_variation_prod_leq_sum _ _ _ _).trans ?_
    rw [divergence_self_zero, zero_add]
    refine (transport_mod_uniform_bound z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : trace_sequence ((product_measure_def z u).map tuple_x) (uniform_measure_on_symmetric_interval z) ≤ 2 * Real.exp (-x) := by
    refine (transport_mod_quotient_inverse_bound z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (total_variation_map_leq _ _ tuple_x).trans ((total_variation_triangle_inequality _ _ _).trans (add_le_add hB hC))
  have := total_variation_triangle_inequality (((p.prod q).map (gamma_existence_2 ∘ sh)).map tuple_x) ((product_measure_def z u).map tuple_x) (uniform_measure_on_symmetric_interval z)
  linarith

theorem pi_measure_map_product_decomposition {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => uniform_measure_on_symmetric_interval (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((uniform_measure_on_symmetric_interval (z₁ α)).prod (uniform_measure_on_symmetric_interval (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => uniform_measure_on_symmetric_interval (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => uniform_measure_on_symmetric_interval (z₁ α)).prod
        (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [pi_measure_box.pi_prod_sum_elim_eq_pi_sum_elim_pi_measure_box_3]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => uniform_measure_on_symmetric_interval (z₁ α))
    (fun α => uniform_measure_on_symmetric_interval (z α - Real.log u))).map_eq
  have g_inverse_lipschitz := Measure.pi_map_pi (μ := fun α => (uniform_measure_on_symmetric_interval (z₁ α)).prod (uniform_measure_on_symmetric_interval (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← g_inverse_lipschitz]
  rfl

end doubling_property

open doubling_property in
theorem prop_alias_f_holds : doubling_property_alias := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (measure_m_equals_opaque_constant Z) := by
    unfold measure_m_equals_opaque_constant
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).pair_height_add (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have analyticity_hyp_2 : measure_m_equals_opaque_constant (primrec_fst_of_tuple (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (measure_m_equals_opaque_constant Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold measure_m_equals_opaque_constant
    rw [Measure.map_map Measurable.of_discrete (measurable_indexed_local_process hc.1)]
    rfl
  have h0 := (total_variation_map_leq _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (total_variation_pi_leq_sum _ (fun α => uniform_measure_on_symmetric_interval (z α))).trans
    (Finset.sum_le_sum fun α _ => convolved_measure_bound (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← pi_measure_map_product_decomposition] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [analyticity_hyp_2]
  have h2 := total_variation_triangle_inequality ((measure_m_equals_opaque_constant Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => uniform_measure_on_symmetric_interval (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => uniform_measure_on_symmetric_interval (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
