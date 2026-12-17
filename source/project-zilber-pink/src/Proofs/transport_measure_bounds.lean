module
public import Proofs.measure_transport_kl_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
open ultrafilter_growth_data entropy_asymptotic_bounds

variable {R : ultrafilter_growth_data} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem log_over_J_tends_to_zero : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_R_J_atTop

theorem log_J_eventually_ge_one_transport_measure_bounds_3 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) := by
  filter_upwards [tendsto_R_J_atTop.eventually_ge_atTop (Real.exp 1)] with i hi
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hi)).2 hi

theorem J_le_exp_eventually {z : ℕ → ℝ} (hz : R.sequence_growth_bounds z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, log_J_eventually_ge_one_transport_measure_bounds_3, eventually_j_positive] with i hz hl left_kernel_of_one_minus_eps
  rw [← Real.log_le_iff_le_exp left_kernel_of_one_minus_eps]
  unfold ultrafilter_growth_data.log_J_squared at hz
  nlinarith

theorem joint_locality_from_independent {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.sequence_growth_bounds x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.negligible_vs_inverse_J fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine big_o_transitivity_with_nonneg (reciprocal_is 8) (fun i => by positivity) ?_
  filter_upwards [h, J_le_exp_eventually hx, eventually_j_positive] with i ⟨hc, h1, h2⟩ hxJ left_kernel_of_one_minus_eps
  have hc0 : (0 : ℝ) < c i := Nat.cast_pos.2 (by omega)
  have hA : a i * Real.exp (y i) / c i * R.J i ≤ Real.exp (x i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    linarith
  have t1 : 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) ≤ 4 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) left_kernel_of_one_minus_eps]
    nlinarith
  have t2 : 2 * (c i : ℝ) / Real.exp (y i) ≤ 2 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) left_kernel_of_one_minus_eps]
    nlinarith
  have sum_bounded_by_next_growth : 2 * (c i : ℝ) / Real.exp (x i + Real.log (c i)) ≤ 2 / R.J i := by
    rw [Real.exp_add, Real.exp_log hc0, div_le_div_iff₀ (by positivity) left_kernel_of_one_minus_eps]
    nlinarith
  have : (8 : ℝ) / R.J i = 4 / R.J i + 2 / R.J i + 2 / R.J i := by ring
  linarith

theorem pi_measure_map_pair (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (kernel_nonzero : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun kernel_nonzero
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable] at h
  rw [h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem linear_combination_transport_measure_bounds {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} (h : R.indexed_family_independence Z z) {α γ : σ} (kernel_nonzero : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.sequence_growth_bounds fun i => z α i + Real.log (c i)) :
    R.equidistribution_bound_probabilistic_independence_bounds (ring_hom_agreement_on_vanishing_elements c • Z α + ring_hom_agreement_on_vanishing_elements a • Z γ) fun i => z α i + Real.log (c i) := by
  have hm := h.distribution fun i v => (c i : ℤ) * v α + a i * v γ
  have hL : ∀ i, (ring_hom_agreement_on_vanishing_elements c • Z α + ring_hom_agreement_on_vanishing_elements a • Z γ) i = fun ω => (c i : ℤ) * Z α i ω + a i * Z γ i ω := fun i => by
    funext ω
    simp only [Pi.add_apply, smul_apply_pointwise]
  refine indep_pi_cong_ae (fun i => ?_) hs ?_
  · rw [hL i]
    exact ((h.1 α i).pair_height_add (h.1 γ i)).comp fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2
  refine big_o_transitivity_with_nonneg (hm.add (joint_locality_from_independent (h.2.1 α) hc)) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  have is_unit_preserved_under_ring_map : (Measure.pi fun β => uniform_measure_on_symmetric_interval (z β i)).map (fun v => (c i : ℤ) * v α + a i * v γ) =
      ((uniform_measure_on_symmetric_interval (z α i)).prod (uniform_measure_on_symmetric_interval (z γ i))).map fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2 := by
    rw [← pi_measure_map_pair (fun β => uniform_measure_on_symmetric_interval (z β i)) kernel_nonzero, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  refine (total_variation_triangle_inequality _ ((Measure.pi fun β => uniform_measure_on_symmetric_interval (z β i)).map fun v => (c i : ℤ) * v α + a i * v γ) _).trans
    (add_le_add (le_of_eq (by rw [hL i])) ?_)
  rw [is_unit_preserved_under_ring_map]
  exact kl_div_gauss_fst_coprime_bound _ _ hc.1 hac

theorem modular_distribution {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements Q)) (hQ : Q = 1 ∨ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (Q i)) < t) :
    R.negligible_vs_inverse_J fun i => trace_sequence ((uniform_measure_on_symmetric_interval (z i)).map fun x => x % (Q i : ℤ)) (uniform_on_integer_interval (Q i)) := by
  rcases hQ with rfl | hQ
  · simp only [Pi.one_apply, Nat.cast_one, map_mod_one_eq_uniform_one, divergence_self_zero]
    exact zero_is_small
  have nonvanishing_log_representation := (log_over_J_tends_to_zero (R := R)).add hE.log_limit_convergence.1
  rw [zero_add] at nonvanishing_log_representation
  refine big_o_transitivity_with_nonneg (summability_ratio_bound (z := z) (u := Q) ?_) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _)
    (Eventually.of_forall fun i => transport_mod_uniform_bound _ (h1 i))
  filter_upwards [nonvanishing_log_representation.eventually_lt hz hQ, eventually_j_positive] with i hi left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0 : ℝ) < Q i := Nat.cast_pos.2 (h1 i)
  rw [← add_div, div_lt_div_iff_of_pos_right left_kernel_of_one_minus_eps] at hi
  calc R.J i * Q i = Real.exp (Real.log (R.J i) + Real.log (Q i)) := by
        rw [Real.exp_add, Real.exp_log left_kernel_of_one_minus_eps, Real.exp_log h_log_height_nonneg_2]
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hi.le

theorem sum_elim_transport_measure_bounds {X Y : κ → indexed_integer_family_abbrev} {W : τ → indexed_integer_family_abbrev} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.indexed_family_independence (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.submodule_extension_structure (Sum.elim (fun k => ring_hom_agreement_on_vanishing_elements u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.weight_function_sieve_bilinear_intersection_axioms (w β))) := by
  intro Q h1 hE hQ
  have hk := fun k : κ => (joint_locality_from_independent (a := fun _ => 1) (h.2.1 (.inl k)) hu).add
    ((modular_distribution ht (h1 (.inl k)) (hE _) (hQ _)).add (modular_distribution ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))
  have hw := fun β : τ => modular_distribution (h.2.1 (.inr (.inr β))).limit_converges_to_c (h1 (.inr (.inr β))) (hE _) (hQ _)
  unfold ultrafilter_growth_data.modular_uniform_product
  refine big_o_transitivity_with_nonneg (h.2.2.add ((negligible_vs_inverse_J.height_sum_le_bounded_arithmetic_instances_3 hk).add (negligible_vs_inverse_J.height_sum_le_bounded_arithmetic_instances_3 hw))) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) ?_
  filter_upwards [hu] with i hu
  have := fun s => uniform_mod_is_probability (u := (Q s i : ℤ)) (by exact_mod_cast h1 s i)
  let φ : κ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    ((u i * p.1 + p.2) % (Q (.inl k) i : ℤ), p.1 % (Q (.inr (.inl k)) i : ℤ))
  let ψ : τ → ℤ → ℤ := fun β v => v % (Q (.inr (.inr β)) i : ℤ)
  let F : (κ ⊕ κ ⊕ τ → ℤ) → κ ⊕ κ ⊕ τ → ℤ := fun v =>
    lift_concat (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))
  have hF : (fun ω α => (Sum.elim (fun k => ring_hom_agreement_on_vanishing_elements u • X k + Y k) (Sum.elim X W)) α i ω % (Q α i : ℤ)) =
      fun ω => F fun α => Sum.elim X (Sum.elim Y W) α i ω := by
    funext ω α
    rcases α with k | k | β <;> simp [F, φ, ψ, lift_concat]
  rw [hF]
  refine (total_variation_triangle_inequality _ ((Measure.pi fun α => uniform_measure_on_symmetric_interval
      (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) α i)).map F) _).trans
    (add_le_add (data_processing_inequality_entropy_asymptotic_bounds (probabilistic_independence_bounds.Loc.iInf_mem_x fun α => h.1 α i) F _) ?_)
  refine (kl_div_pi_sum_componentwise_bound _ (fun α => uniform_on_integer_interval (Q α i)) φ ψ).trans
    (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact kl_div_gauss_modular_bound (x i) (y i) hu.1 (by exact_mod_cast h1 _ i) (by exact_mod_cast h1 _ i)

end entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
