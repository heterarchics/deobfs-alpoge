module

public import Proofs.transport_cost_bounds_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
open ultrafilter_growth_data entropy_asymptotic_bounds

variable {R : ultrafilter_growth_data} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem log_over_J_tends_to_zero : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ultrafilter_J_tendsto_atTop

theorem log_J_eventually_ge_one_transport_measure_bounds_2 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp ultrafilter_J_tendsto_atTop).eventually_ge_atTop 1

theorem J_bounded_by_exp {z : ℕ → ℝ} (hz : R.sequence_growth_bounds z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, log_J_eventually_ge_one_transport_measure_bounds_2, J_eventually_positive] with i h₁ h₂ left_kernel_of_one_minus_eps
  rw [← Real.log_le_iff_le_exp left_kernel_of_one_minus_eps]
  rw [log_J_squared] at h₁
  nlinarith

theorem ratio_expression_property {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.sequence_growth_bounds x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.negligible_vs_inverse_J fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine negligible_vs_inverse_J.add (negligible_vs_inverse_J.add ?_ (ratio_2u_over_exp_is_negligible (h.mono fun _ h => h.2.1))) (ratio_2u_over_exp_is_negligible ?_)
  · refine bigO_transitivity_via_nonneg (constant_over_J_is_negligible 4) (fun i => by positivity) ?_
    filter_upwards [h, J_bounded_by_exp hx, J_eventually_positive] with i h hx left_kernel_of_one_minus_eps
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) left_kernel_of_one_minus_eps]
    linarith
  · filter_upwards [h, J_bounded_by_exp hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem pi_measure_map_pair_independent (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (kernel_nonzero : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun kernel_nonzero
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem linear_combination_asymptotic {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} (h : R.indexed_family_independence Z z) {α γ : σ} (kernel_nonzero : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.sequence_growth_bounds fun i => z α i + Real.log (c i)) :
    R.distribution_approximation (const_nat_is_pred c • Z α + const_nat_is_pred a • Z γ) fun i => z α i + Real.log (c i) := by
  refine equal_in_distribution_implies (fun i => ((h.1 α i).computable_pair_computable_function_closure_5_2 (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.measurable_function_in_law fun i v => (c i : ℤ) * v α + a i * v γ).add (ratio_expression_property (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (total_variation_triangle _ _ _).trans (add_le_add le_rfl ?_)
  have := linear_map_transport_bound (z α i) (z γ i) hc.1 hac
  rwa [← pi_measure_map_pair_independent (fun α => eventually_height_and_prime_bounds_3 (z α i)) kernel_nonzero, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem modular_distribution_property {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.subexponential_growth_ultrafilter_limit_independence (const_nat_is_pred Q)) (hQ : Q = 1 ∨ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (Q i)) < t) :
    R.negligible_vs_inverse_J fun i => commute_with_ring_hom ((eventually_height_and_prime_bounds_3 (z i)).map fun x => x % (Q i : ℤ)) (uniform_on_integer_interval (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, mod_one_is_trivial, total_variation_self_zero]
    exact zero_ultrafilter_limit_independence
  refine (ratio_2u_over_exp_is_negligible ?_).mono (fun _ => total_variation_nonneg _ _) fun i => kl_remainder_projection_bound _ (h1 i)
  have h₁ := log_over_J_tends_to_zero.add hE.tendsto_log_approximation.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right left_kernel_of_one_minus_eps, ← Real.log_mul left_kernel_of_one_minus_eps.ne' h_log_height_nonneg_2.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos left_kernel_of_one_minus_eps h_log_height_nonneg_2)).1 hi).le

theorem sum_elim_asymptotic {X Y : κ → indexed_integer_family_abbrev} {W : τ → indexed_integer_family_abbrev} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.indexed_family_independence (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.good_data_structure_galois_lattice_torsion (Sum.elim (fun k => const_nat_is_pred u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.weight_function_sieve_bilinear_intersection_axioms (w β))) := by
  intro Q h1 hE hQ
  have h_coeff_eq_13 : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have h_lift_preserves_pair : ∀ k, R.negligible_vs_inverse_J fun i => commute_with_ring_hom (((eventually_height_and_prime_bounds_3 (x i)).prod (eventually_height_and_prime_bounds_3 (y i))).map (φ i k))
      ((uniform_on_integer_interval (Q (.inl k) i)).prod (uniform_on_integer_interval (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.sequence_growth_bounds x := h.2.1 (.inl k)
    refine ((ratio_expression_property (a := fun _ => 1) hx hu).add ((modular_distribution_property ht (h1 (.inl k)) (hE _) (hQ _)).add
      (modular_distribution_property ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => total_variation_nonneg _ _) ?_
    filter_upwards [hu] with i hu using joint_mod_linear_transport_bound _ _ hu.1 (h_coeff_eq_13 _ _) (h_coeff_eq_13 _ _)
  have hW : ∀ β, R.negligible_vs_inverse_J fun i => commute_with_ring_hom ((eventually_height_and_prime_bounds_3 (w β i)).map (ψ i β)) (uniform_on_integer_interval (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.sequence_growth_bounds (w β) := h.2.1 (.inr (.inr β))
    modular_distribution_property hw.density_is_limit (h1 _) (hE _) (hQ (.inr (.inr β)))
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := h.measurable_function_in_law fun i v =>
    lift_concat (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.add ((negligible_vs_inverse_J.G_sum h_lift_preserves_pair).add (negligible_vs_inverse_J.G_sum hW))).mono (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := fun s => uniform_on_integer_interval_is_probability (h_coeff_eq_13 s i)
  have h_triangle_ineq_2 := pi_transport_decompose (fun s => eventually_height_and_prime_bounds_3 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => uniform_on_integer_interval (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at h_triangle_ineq_2
  refine (total_variation_triangle _ _ _).trans (add_le_add (le_of_eq ?_) h_triangle_ineq_2)
  refine congrArg (fun F => commute_with_ring_hom (homogeneous_prime_annihilator.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
