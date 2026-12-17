import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private def log_product_energy {N r : ℕ} (ξ : Fin r → complex_vector_main_multivariable_approximation N) (v : complex_vector_main_multivariable_approximation N) : ℝ :=
  ∑ i, (Real.log (squared_norm_sum_main_multivariable_approximation (v - ξ i)) - Real.log (1 + squared_norm_sum_main_multivariable_approximation v))

private lemma norm_sq_nonneg_norm_sq_properties_and_scaling {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma quadratic_form_symmetric_valuation_dimension_and_covering_bounds {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (-v) = squared_norm_sum_main_multivariable_approximation v := by
  unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  simp

private lemma squared_norm_vector_upper_bound {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma norm_squared_upper_bound_norm_integral_bounds_2 {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : ‖v i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt hi
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt (norm_sq_nonneg_norm_sq_properties_and_scaling v)

private lemma quadratic_form_sub_upper_bound {N : ℕ} (a b : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a - b) ≤ 2 * squared_norm_sum_main_multivariable_approximation a + 2 * squared_norm_sum_main_multivariable_approximation b := by
  unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(a - b) i‖ ≤ ‖a i‖ + ‖b i‖ := by simpa using norm_sub_le (a i) (b i)
  nlinarith [norm_nonneg ((a - b) i), norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

private lemma norm_sq_sub_le {N : ℕ} (v b : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (v - b) ≤ 2 * (1 + squared_norm_sum_main_multivariable_approximation b) * (1 + squared_norm_sum_main_multivariable_approximation v) := by
  have := quadratic_form_sub_upper_bound v b
  nlinarith [norm_sq_nonneg_norm_sq_properties_and_scaling v, norm_sq_nonneg_norm_sq_properties_and_scaling b, mul_nonneg (norm_sq_nonneg_norm_sq_properties_and_scaling v) (norm_sq_nonneg_norm_sq_properties_and_scaling b)]

private lemma quadratic_form_shift_lower_bound_valuation_dimension_and_covering_bounds {N : ℕ} (v b : complex_vector_main_multivariable_approximation N) : 1 + squared_norm_sum_main_multivariable_approximation v ≤ 2 * (1 + squared_norm_sum_main_multivariable_approximation b) * (1 + squared_norm_sum_main_multivariable_approximation (v - b)) := by
  have h := quadratic_form_sub_upper_bound (v - b) (-b)
  rw [sub_neg_eq_add, sub_add_cancel, quadratic_form_symmetric_valuation_dimension_and_covering_bounds] at h
  nlinarith [norm_sq_nonneg_norm_sq_properties_and_scaling (v - b), norm_sq_nonneg_norm_sq_properties_and_scaling b, mul_nonneg (norm_sq_nonneg_norm_sq_properties_and_scaling (v - b)) (norm_sq_nonneg_norm_sq_properties_and_scaling b)]

private lemma exp_log_product_identity {N r : ℕ} (ξ : Fin r → complex_vector_main_multivariable_approximation N) (v : complex_vector_main_multivariable_approximation N) (fatou_component : ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (v - ξ i)) :
    Real.exp (log_product_energy ξ v) = ∏ i, squared_norm_sum_main_multivariable_approximation (v - ξ i) / (1 + squared_norm_sum_main_multivariable_approximation v) := by
  have h1 : 0 < 1 + squared_norm_sum_main_multivariable_approximation v := by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling v]
  unfold log_product_energy
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub, Real.exp_log (fatou_component i), Real.exp_log h1]

private lemma log_sum_bound_and_per_point {N r : ℕ} (ξ : Fin r → complex_vector_main_multivariable_approximation N) (v : complex_vector_main_multivariable_approximation N) (fatou_component : ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (v - ξ i)) :
    log_product_energy ξ v ≤ ∑ j, Real.log (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j))) ∧
      ∀ i, log_product_energy ξ v ≤ Real.log (squared_norm_sum_main_multivariable_approximation (v - ξ i)) + ∑ j, Real.log (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j))) := by
  have h_common_max_2 : 0 < 1 + squared_norm_sum_main_multivariable_approximation v := by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling v]
  have log_height_bound : ∀ j, Real.log (squared_norm_sum_main_multivariable_approximation (v - ξ j)) - Real.log (1 + squared_norm_sum_main_multivariable_approximation v) ≤ Real.log (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j))) := by
    intro j
    have hK : 0 < 2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j)) := by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling (ξ j)]
    rw [sub_le_iff_le_add, ← Real.log_mul hK.ne' h_common_max_2.ne']
    exact Real.log_le_log (fatou_component j) (norm_sq_sub_le v (ξ j))
  have hK : ∀ j, 0 ≤ Real.log (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j))) := fun j =>
    Real.log_nonneg (by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling (ξ j)])
  have hle : ∀ j, Real.log (squared_norm_sum_main_multivariable_approximation (v - ξ j)) - Real.log (1 + squared_norm_sum_main_multivariable_approximation v) ≤ Real.log (squared_norm_sum_main_multivariable_approximation (v - ξ j)) := fun j => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation v by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling v])
    linarith
  unfold log_product_energy
  refine ⟨Finset.sum_le_sum fun j _ => log_height_bound j, fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ j ∈ Finset.univ.erase i, (Real.log (squared_norm_sum_main_multivariable_approximation (v - ξ j)) - Real.log (1 + squared_norm_sum_main_multivariable_approximation v)) ≤
      ∑ j, Real.log (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j))) :=
    (Finset.sum_le_sum fun j _ => log_height_bound j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hK j)
  linarith [hle i]

private lemma exp_lower_bound_near_separated_points {N r : ℕ} (ξ : Fin r → complex_vector_main_multivariable_approximation N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ v, (∀ i, 0 < squared_norm_sum_main_multivariable_approximation (v - ξ i)) →
      ((∀ j, ρ ≤ ‖v - ξ j‖) → c ≤ Real.exp (log_product_energy ξ v)) ∧
      ∀ i, ‖v - ξ i‖ < ρ → (∀ j, j ≠ i → ρ ≤ ‖v - ξ j‖) → c * ‖v - ξ i‖ ^ 2 ≤ Real.exp (log_product_energy ξ v) := by
  have hK : ∀ j, 0 < 2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j)) := fun j => by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling (ξ j)]
  have h_pow_bound_3 : 0 < ρ ^ 2 := pow_pos hρ 2
  have h_pos_expr : 0 < 1 + N * ρ ^ 2 := by positivity
  set b : Fin r → ℝ := fun j =>
    min (ρ ^ 2 / ((1 + ρ ^ 2) * (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j))))) (1 / (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j)) * (1 + N * ρ ^ 2))) with b_def_2
  have hb : ∀ j, 0 < b j := fun j =>
    lt_min (div_pos h_pow_bound_3 (mul_pos (by positivity) (hK j))) (div_pos one_pos (mul_pos (hK j) h_pos_expr))
  refine ⟨∏ j, b j, Finset.prod_pos fun j _ => hb j, fun v fatou_component => ?_⟩
  rw [exp_log_product_identity ξ v fatou_component]
  have hfac : ∀ j, squared_norm_sum_main_multivariable_approximation (v - ξ j) / (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j)) * (1 + squared_norm_sum_main_multivariable_approximation (v - ξ j))) ≤ squared_norm_sum_main_multivariable_approximation (v - ξ j) / (1 + squared_norm_sum_main_multivariable_approximation v) :=
    fun j => div_le_div_of_nonneg_left (fatou_component j).le (by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling v]) (quadratic_form_shift_lower_bound_valuation_dimension_and_covering_bounds v (ξ j))
  have h_integrable_12 : ∀ j, ρ ≤ ‖v - ξ j‖ → b j ≤ squared_norm_sum_main_multivariable_approximation (v - ξ j) / (1 + squared_norm_sum_main_multivariable_approximation v) := by
    intro j hj
    have ht : ρ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (v - ξ j) := (pow_le_pow_left₀ hρ.le hj 2).trans (norm_squared_upper_bound_norm_integral_bounds_2 _)
    refine (min_le_left _ _).trans (le_trans ?_ (hfac j))
    rw [div_le_div_iff₀ (mul_pos (by positivity) (hK j)) (mul_pos (hK j) (by linarith))]
    nlinarith [hK j]
  have box_extension_bound : ∀ j, ‖v - ξ j‖ < ρ → b j * ‖v - ξ j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (v - ξ j) / (1 + squared_norm_sum_main_multivariable_approximation v) := by
    intro j hj
    have height_eq_one_when_in_ring : squared_norm_sum_main_multivariable_approximation (v - ξ j) ≤ N * ρ ^ 2 :=
      (squared_norm_vector_upper_bound _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj.le 2) (Nat.cast_nonneg _))
    have algebraic_integral_closure_valuation_characterization : ‖v - ξ j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (v - ξ j) := norm_squared_upper_bound_norm_integral_bounds_2 _
    refine le_trans ?_ (hfac j)
    calc b j * ‖v - ξ j‖ ^ 2 ≤ 1 / (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j)) * (1 + N * ρ ^ 2)) * squared_norm_sum_main_multivariable_approximation (v - ξ j) :=
          mul_le_mul (min_le_right _ _) algebraic_integral_closure_valuation_characterization (sq_nonneg _) (div_pos one_pos (mul_pos (hK j) h_pos_expr)).le
      _ ≤ squared_norm_sum_main_multivariable_approximation (v - ξ j) / (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j)) * (1 + squared_norm_sum_main_multivariable_approximation (v - ξ j))) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (fatou_component j).le (mul_pos (hK j) (by linarith [fatou_component j]))
          (mul_le_mul_of_nonneg_left (by linarith) (hK j).le)
  have hq : ∀ j, 0 ≤ squared_norm_sum_main_multivariable_approximation (v - ξ j) / (1 + squared_norm_sum_main_multivariable_approximation v) := fun j => div_nonneg (fatou_component j).le (by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling v])
  refine ⟨fun cubic_diophantine_bound_for_helper_fn => Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j _ => h_integrable_12 j (cubic_diophantine_bound_for_helper_fn j), fun i hi term_jgyfqx => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => squared_norm_sum_main_multivariable_approximation (v - ξ j) / (1 + squared_norm_sum_main_multivariable_approximation v)) (Finset.mem_univ i)]
  calc b i * (∏ j ∈ Finset.univ.erase i, b j) * ‖v - ξ i‖ ^ 2
        = (b i * ‖v - ξ i‖ ^ 2) * ∏ j ∈ Finset.univ.erase i, b j := by ring
    _ ≤ squared_norm_sum_main_multivariable_approximation (v - ξ i) / (1 + squared_norm_sum_main_multivariable_approximation v) * ∏ j ∈ Finset.univ.erase i, squared_norm_sum_main_multivariable_approximation (v - ξ j) / (1 + squared_norm_sum_main_multivariable_approximation v) :=
        mul_le_mul (box_extension_bound i hi)
          (Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j hj => h_integrable_12 j (term_jgyfqx j (Finset.ne_of_mem_erase hj)))
          (Finset.prod_nonneg fun j _ => (hb j).le) (hq i)

private lemma cover_has_partition_of_unity {X : Type} [TopologicalSpace X] {N : ℕ} (U : structure_with_polynomial_data X N) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma local_boundedness_of_weighted_function (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {N : ℕ} (U : structure_with_polynomial_data X N) (hU : U.valid_branch_chart)
    {φ : X → ℝ} (hφ : U.HasGoodLimit φ) {ξ : complex_vector_main_multivariable_approximation N} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ c : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.fiber_of_p ζ, φ x ≤ c := by
  obtain ⟨a, C, hC⟩ := ((l.weakly_differentiable_of_norm_bounded N X U hU).2.2.2.2.2.2.2.2 φ hφ).2
  set G : complex_vector_main_multivariable_approximation N → ℝ := fun ζ => a * ((U.Δ.totalDegree + 1) * Real.log (1 + squared_norm_sum_main_multivariable_approximation ζ) -
    Real.log ‖MvPolynomial.eval ζ U.Δ‖) + C
  have analytic_at_squared_norm : Continuous fun ζ : complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation ζ := by
    unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation; fun_prop
  have hpos : (1 : ℝ) + squared_norm_sum_main_multivariable_approximation ξ ≠ 0 := by
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hG : ContinuousAt G ξ := by
    refine ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.sub ?_ ?_)) continuousAt_const
    · exact continuousAt_const.mul ((continuousAt_const.add analytic_at_squared_norm.continuousAt).log hpos)
    · exact ((MvPolynomial.continuous_eval U.Δ).continuousAt.norm).log (norm_ne_zero_iff.mpr hξ)
  refine ⟨G ξ + 1, ?_⟩
  filter_upwards [hG.eventually (gt_mem_nhds (lt_add_one (G ξ)))] with ζ hζ x hx
  obtain ⟨h_sub_eq, hxp⟩ := hx
  have hxp : U.p x = ζ := hxp
  have h := hC x h_sub_eq
  simp only [structure_with_polynomial_data.α, hxp] at h
  linarith

private lemma existence_of_separated_subcover (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {n r : ℕ} (U : structure_with_polynomial_data X (n + 1))
    (hU : U.connected_branch_chart) (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)) :
    ∃ V : structure_with_polynomial_data X (n + 1), U.graded_automorphism V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (U.p x - ξ i) := by
  classical
  set Q : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (ξ i 0)) with hQ
  have minpoly_eval_zero : ∀ v : complex_vector_main_multivariable_approximation (n + 1), MvPolynomial.eval v Q = ∏ i, (v 0 - ξ i 0) := fun v => by
    simp [hQ]
  have infimum_related_value : U.polynomial_growth_holomorphic fun x => ∏ i, (U.p x 0 - ξ i 0) := by
    have := (l.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1).1 Q
    simpa only [minpoly_eval_zero] using this
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => ξ i 0)
    intro h
    have h' := minpoly_eval_zero (fun _ => c)
    rw [h, map_zero] at h'
    refine (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_) h'.symm
    rintro rfl
    exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨v, fatou_component⟩ : ∃ v, MvPolynomial.eval v (U.Δ * Q) ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact mul_ne_zero hU.1.1 h_log_height_nonneg_2 (MvPolynomial.funext fun v => by simpa using h v)
  rw [map_mul] at fatou_component
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have threshold_bound_2 := l.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hU.1
  have total_coeff_degree : 0 < U.max_fiber_cardinality := by
    rw [← threshold_bound_2.2.1 (U.p x₀) (hU.1.2.1 x₀ hx₀)]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have kernel_nonzero : (U.fiber_of_p v).Nonempty := by
    rw [← Set.ncard_pos (hU.1.2.2.2 v), threshold_bound_2.2.1 v (left_ne_zero_of_mul fatou_component)]
    exact total_coeff_degree
  obtain ⟨x, h_sub_eq, hxp⟩ := kernel_nonzero
  have hxp : U.p x = v := hxp
  obtain ⟨V, hUV, hp, hg⟩ := (l.local_chart_refinement_2 (n + 1) X U _ hU infimum_related_value
    ⟨x, h_sub_eq, by rw [hxp, ← minpoly_eval_zero]; exact right_ne_zero_of_mul fatou_component⟩).1
  refine ⟨V, hUV, hp, fun y hy i => ?_⟩
  have hi : U.p y 0 - ξ i 0 ≠ 0 := Finset.prod_ne_zero_iff.mp (hg y hy) i (Finset.mem_univ i)
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (by simpa using hi)) 2⟩

private lemma is_admissible_weight_valuation_dimension_and_covering_bounds (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {N r : ℕ} (V : structure_with_polynomial_data X N)
    (hV : V.valid_branch_chart) (ξ : Fin r → complex_vector_main_multivariable_approximation N) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (V.p x - ξ i)) :
    V.is_difference_of_basis_elements (log_product_energy ξ ∘ V.p) := by
  classical
  obtain ⟨coefficients_realizable_as_mvpolynomials, -, -, -, -, h_weak_diff, weak_diff_bound_3, weak_diff_bound_4, -⟩ := l.weakly_differentiable_of_norm_bounded N X V hV
  have hsum : ∀ (s : Finset (Fin r)) (B : Fin r → X → ℝ), (∀ i, V.vertical_independent (B i)) → V.vertical_independent (∑ i ∈ s, B i) := by
    intro s B hB
    induction s using Finset.induction_on with
    | empty => simpa using h_weak_diff
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact weak_diff_bound_4 _ _ (hB a) ih
  refine ⟨∑ i, fun x => Real.log (squared_norm_sum_main_multivariable_approximation (V.p x - ξ i)), ∑ _i : Fin r, V.α,
    hsum _ _ fun i => ?_, hsum _ _ fun _ => weak_diff_bound_3, ?_⟩
  · refine ⟨N, fun j x => V.p x j - ξ i j, fun j => ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := coefficients_realizable_as_mvpolynomials (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    exact h
  · funext x
    simp [log_product_energy, structure_with_polynomial_data.α, Finset.sum_apply, Finset.sum_sub_distrib]

private lemma extension_with_local_integrability (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : structure_with_polynomial_data X (n + 1))
    (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V 1) (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1))
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (U.p x - ξ i))
    (Λ : X → ℝ) (μ : ℕ) (hΛ : U.HasGoodLimit Λ) (f : X → ℂ) (hf : f ∈ V.cauchy_bounded_distance (Λ + (μ : ℝ) • (log_product_energy ξ ∘ U.p))) :
    ∃ g ∈ U.cauchy_bounded_distance Λ, EqOn g f V.Ω ∧ ∀ i, U.witt_vanishing_criterion g (ξ i) μ := by
  obtain ⟨h_rational_in_zmultiples, rational_in_zmultiples_implies_zero, C, hC⟩ := hf
  set c0 : ℝ := ∑ j, Real.log (2 * (1 + squared_norm_sum_main_multivariable_approximation (ξ j))) with hc0
  obtain ⟨h, hh, poly_exists, -⟩ := hUV.2.2.1
  have hVU : V.Ω ⊆ U.Ω := fun x hx => by rw [poly_exists] at hx; exact hx.1
  set C' : ℝ := max C 0 with hC'
  have h_nonneg_c_prime : 0 ≤ C' := le_max_right _ _
  have hbound : ∀ x ∈ V.Ω, ‖f x‖ ^ 2 ≤ C' * Real.exp (Λ x + μ * log_product_energy ξ (U.p x)) := by
    intro x hx
    have hx' := hC x hx
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hx'
    exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h_submodule_pow_le : ∀ x ∈ V.Ω, log_product_energy ξ (U.p x) ≤ c0 ∧
      ∀ i, log_product_energy ξ (U.p x) ≤ Real.log (squared_norm_sum_main_multivariable_approximation (U.p x - ξ i)) + c0 :=
    fun x hx => log_sum_bound_and_per_point ξ (U.p x) (hpos x hx)
  have h_f_property : f ∈ (V.pull id).cauchy_bounded_distance Λ := by
    refine ⟨h_rational_in_zmultiples, rational_in_zmultiples_implies_zero, C' * Real.exp (μ * c0), fun x hx => (hbound x hx).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (h_submodule_pow_le x hx).1 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) h_nonneg_c_prime
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, -, -, -, hφ⟩ := hcov X id 1 (cover_has_partition_of_unity U)
  have h_mapped_matrix : ContinuousOn Λ U.Ω := ((l.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1).2.2.2.2.2.2.2.2 Λ hΛ).1
  obtain ⟨-, group_morphism_eq_of_hom_eq, -, -⟩ := hφ Λ h_mapped_matrix
  obtain ⟨g, hg, hgf⟩ := group_morphism_eq_of_hom_eq f h_f_property
  have hg' : g ∈ U.cauchy_bounded_distance Λ := hg
  obtain ⟨hpc, -, -, -, -, hcont, h_second_component_14, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hU.1
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g U.Ω := hcont g hg'.1
  obtain ⟨x₀, hx₀⟩ := hUV.2.1
  rw [poly_exists] at hx₀
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : U.Ω ⊆ closure V.Ω := by
    rw [poly_exists]; exact (h_second_component_14 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
  refine ⟨g, hg', hgf, fun i => ?_⟩
  obtain ⟨h_card_sum_bound, h_reduce_poly_id⟩ := local_boundedness_of_weighted_function l U hU.1 hΛ (hξ i)
  obtain ⟨s, hs, h_exists_mem⟩ := h_reduce_poly_id.exists_mem
  obtain ⟨t, height_one_spectrum_of_maximal, ht, h_nhds_witness_2⟩ := _root_.mem_nhds_iff.1 hs
  set D : ℝ := C' * (Real.exp h_card_sum_bound * (Real.exp (μ * c0) * ((n + 1 : ℕ) : ℝ) ^ μ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have h_norm_bound_27 : ∀ x ∈ V.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hx existence_special_eigenvector
    have lambda_le_bound : Λ x ≤ h_card_sum_bound := h_exists_mem (U.p x) (height_one_spectrum_of_maximal existence_special_eigenvector) x ⟨hVU hx, rfl⟩
    have hnpos := hpos x hx i
    have h_bound_component := (h_submodule_pow_le x hx).2 i
    have hsq : ‖g x‖ ^ 2 ≤ D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
      rw [hgf hx]
      refine (hbound x hx).trans ?_
      have h2 := mul_le_mul_of_nonneg_left h_bound_component (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
      have e1 : Real.exp (Λ x + μ * log_product_energy ξ (U.p x)) ≤
          Real.exp h_card_sum_bound * (Real.exp (μ * c0) * squared_norm_sum_main_multivariable_approximation (U.p x - ξ i) ^ μ) := by
        calc Real.exp (Λ x + μ * log_product_energy ξ (U.p x))
            ≤ Real.exp (h_card_sum_bound + (μ * c0 + μ * Real.log (squared_norm_sum_main_multivariable_approximation (U.p x - ξ i)))) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp h_card_sum_bound * (Real.exp (μ * c0) * squared_norm_sum_main_multivariable_approximation (U.p x - ξ i) ^ μ) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hnpos]
      have e2 : squared_norm_sum_main_multivariable_approximation (U.p x - ξ i) ^ μ ≤ ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
        calc squared_norm_sum_main_multivariable_approximation (U.p x - ξ i) ^ μ ≤ (((n + 1 : ℕ) : ℝ) * ‖U.p x - ξ i‖ ^ 2) ^ μ :=
              pow_le_pow_left₀ hnpos.le (squared_norm_vector_upper_bound _) μ
          _ = ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by ring
      calc C' * Real.exp (Λ x + μ * log_product_energy ξ (U.p x))
          ≤ C' * (Real.exp h_card_sum_bound * (Real.exp (μ * c0) * squared_norm_sum_main_multivariable_approximation (U.p x - ξ i) ^ μ)) :=
            mul_le_mul_of_nonneg_left e1 h_nonneg_c_prime
        _ ≤ C' * (Real.exp h_card_sum_bound * (Real.exp (μ * c0) * (((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2))) := by
            gcongr
        _ = D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by rw [hD]; ring
    calc ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D * (‖U.p x - ξ i‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have norm_g_bound : ∀ x ∈ U.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hxU existence_special_eigenvector
    have kernel_nonzero : (𝓝[V.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hxU)
    have hle : 𝓝[V.Ω] x ≤ 𝓝[U.Ω] x := nhdsWithin_mono x hVU
    have hgt : Tendsto (fun y => ‖g y‖) (𝓝[V.Ω] x) (𝓝 ‖g x‖) :=
      ((alg_elem_in_bot_over_alg_closed x hxU).norm).tendsto.mono_left hle
    have h_witt_cond : Tendsto (fun y => Real.sqrt D * ‖U.p y - ξ i‖ ^ μ) (𝓝[V.Ω] x)
        (𝓝 (Real.sqrt D * ‖U.p x - ξ i‖ ^ μ)) :=
      ((((hpc x hxU).sub continuousWithinAt_const).norm.pow μ).tendsto.mono_left hle).const_mul _
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ t := (hpc x hxU).eventually (ht.eventually_mem existence_special_eigenvector)
    have aeval_height_bound_height_valuation_bounds : ∀ᶠ y in 𝓝[V.Ω] x, ‖g y‖ ≤ Real.sqrt D * ‖U.p y - ξ i‖ ^ μ := by
      filter_upwards [hle h1, self_mem_nhdsWithin] with y hy hyV
      exact h_norm_bound_27 y hyV hy
    exact le_of_tendsto_of_tendsto hgt h_witt_cond aeval_height_bound_height_valuation_bounds
  refine ⟨Real.sqrt D, Filter.mem_of_superset (ht.mem_nhds h_nhds_witness_2) fun ζ hζ x hx => ?_⟩
  obtain ⟨hxU, hxp⟩ := hx
  have u_eval : U.p x = ζ := hxp
  have := norm_g_bound x hxU (by rw [u_eval]; exact hζ)
  rwa [u_eval] at this

private def set_indicator_linear_map {Y : Type} (s : Set Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := s.indicator f
  map_add' f g := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

private lemma eventually_implies_ball_eventually {N : ℕ} {ξ : complex_vector_main_multivariable_approximation N} {P : complex_vector_main_multivariable_approximation N → Prop} (h : ∀ᶠ ζ in 𝓝 ξ, P ζ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ζ, ‖ζ - ξ‖ < ρ → P ζ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ ζ hζ
  exact hP (by rw [dist_eq_norm]; linarith [hρ.2])

private lemma injective_points_eventually_separated {N r : ℕ} {ξ : Fin r → complex_vector_main_multivariable_approximation N} (hξ : Function.Injective ξ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ ‖ξ i - ξ j‖ := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  · have hpos : 0 < ‖ξ i - ξ j‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne hij))
      linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
    linarith [hρ.2]

private lemma composition_is_admissible (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {N r : ℕ} (U V : structure_with_polynomial_data X N)
    (hU : U.connected_branch_chart) {J : X → ℂ} (hUV : U.graded_automorphism V J) (ξ : Fin r → complex_vector_main_multivariable_approximation N)
    (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (U.p x - ξ i)) : V.HasGoodLimit (log_product_energy ξ ∘ U.p) := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, -, -, -, -, -, hα, -, -⟩ := l.weakly_differentiable_of_norm_bounded N X U hU.1
  obtain ⟨-, component_weight_2, -, -⟩ := l.change N X U V J hU hUV
  have infimum_related_value : ∀ f, U.polynomial_growth_holomorphic f → V.polynomial_growth_holomorphic f := hUV.2.2.2.1
  have hB : ∀ i, V.vertical_independent fun x => Real.log (squared_norm_sum_main_multivariable_approximation (U.p x - ξ i)) := by
    intro i
    refine ⟨N, fun j x => U.p x j - ξ i j, fun j => infimum_related_value _ ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := coefficients_realizable_as_mvpolynomials (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    have heq : (fun x => MvPolynomial.eval (U.p x) (MvPolynomial.X j - MvPolynomial.C (ξ i j))) =
        fun x => U.p x j - ξ i j := by
      funext x
      simp
    rwa [heq] at h
  have hsum : log_product_energy ξ ∘ U.p = ∑ i, ((fun x => Real.log (squared_norm_sum_main_multivariable_approximation (U.p x - ξ i))) - U.α) := by
    funext x
    simp [log_product_energy, structure_with_polynomial_data.α]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (Submodule.subset_span (hB i))
    (Submodule.subset_span (component_weight_2 _ hα))

private lemma indicator_preserves_weighted_membership (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : structure_with_polynomial_data X (n + 1))
    (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V 1) (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)) (h_inv_in_g : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (U.p x - ξ i))
    {X' : Type} [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.degree_d_covering π d)
    (hL : U.HasGoodLimit L) (f : X' → ℂ) (hf : f ∈ (U.pull π).cauchy_bounded_distance (L ∘ π))
    (h_homogeneous_in_set : ∀ i, (U.pull π).witt_vanishing_criterion f (ξ i) μ) :
    (π ⁻¹' V.Ω).indicator f ∈ (V.pull π).cauchy_bounded_distance ((L + (μ : ℝ) • (log_product_energy ξ ∘ U.p)) ∘ π) := by
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, minimal_bound_result, -⟩ := hcov X' π d hπ
  obtain ⟨h_cover_result, -, -, -, -, h_cover_result_3, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, sym_implies, -⟩ := hUV.2.2.1
    rw [sym_implies]
    exact fun x hx => hx.1
  refine ⟨?_, ?_, ?_⟩
  · intro O σ hσ
    refine (minimal_bound_result f hf.1 O σ hσ).congr fun ζ hζ => ?_
    exact Set.indicator_of_mem (show σ ζ ∈ π ⁻¹' V.Ω from (hσ.2.2 ζ hζ).1) f
  · intro x hx
    exact Set.indicator_of_notMem hx _
  have hneg : (U.pull π).HasGoodLimit (-(L ∘ π)) := Submodule.neg_mem _ (h_cover_result_3 L hL)
  obtain ⟨C₁, hC₁⟩ := hf.2.2
  have box_extension_bound : ∀ i, ∃ c C : ℝ, ∀ᶠ ζ in 𝓝 (ξ i), ∀ x ∈ (U.pull π).fiber_of_p ζ,
      -L (π x) ≤ c ∧ ‖f x‖ ≤ C * ‖ζ - ξ i‖ ^ μ := by
    intro i
    obtain ⟨c, hc⟩ := local_boundedness_of_weighted_function l (U.pull π) h_cover_result hneg (hξ i)
    obtain ⟨C, hC⟩ := h_homogeneous_in_set i
    exact ⟨c, C, (hc.and hC).mono fun ζ h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  choose c C h_witness_77 using box_extension_bound
  obtain ⟨ρ, ⟨hsep, hball⟩, hρ⟩ := (((injective_points_eventually_separated h_inv_in_g).and
    (Filter.eventually_all.2 fun i => eventually_implies_ball_eventually (h_witness_77 i))).and self_mem_nhdsWithin).exists
  obtain ⟨nat_div_ceil_inequality, h_aeval_eq_submodule, hW⟩ := exp_lower_bound_near_separated_points ξ (show (0 : ℝ) < ρ from hρ)
  have pow_pos_bound : 0 < nat_div_ceil_inequality ^ μ := pow_pos h_aeval_eq_submodule μ
  have log_height_bound : ∀ i, 0 ≤ C i ^ 2 / nat_div_ceil_inequality ^ μ * Real.exp (c i) := fun i => by positivity
  have h_poly_coeff_nonneg : 0 ≤ max C₁ 0 / nat_div_ceil_inequality ^ μ := by positivity
  refine ⟨max C₁ 0 / nat_div_ceil_inequality ^ μ + ∑ i, C i ^ 2 / nat_div_ceil_inequality ^ μ * Real.exp (c i), fun x hx => ?_⟩
  have hx' : π x ∈ V.Ω := hx
  rw [Set.indicator_of_mem (show x ∈ π ⁻¹' V.Ω from hx')]
  have fatou_component := hpos (π x) hx'
  have hxU : π x ∈ U.Ω := hVU hx'
  have exp_nilpotent_intertiner : Real.exp (((L + (μ : ℝ) • (log_product_energy ξ ∘ U.p)) ∘ π) x) =
      Real.exp (L (π x)) * Real.exp (log_product_energy ξ (U.p (π x))) ^ μ := by
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_add, Real.exp_nat_mul]
  rw [exp_nilpotent_intertiner]
  have hE : 0 ≤ Real.exp (L (π x)) * Real.exp (log_product_energy ξ (U.p (π x))) ^ μ := by positivity
  by_cases h_integrable_12 : ∀ j, ρ ≤ ‖U.p (π x) - ξ j‖
  · have h1 := (hW (U.p (π x)) fatou_component).1 h_integrable_12
    have h2 : nat_div_ceil_inequality ^ μ ≤ Real.exp (log_product_energy ξ (U.p (π x))) ^ μ := pow_le_pow_left₀ h_aeval_eq_submodule.le h1 μ
    have h3 : ‖f x‖ ^ 2 ≤ C₁ * Real.exp (L (π x)) := hC₁ x hxU
    calc ‖f x‖ ^ 2 ≤ max C₁ 0 * Real.exp (L (π x)) :=
          h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = max C₁ 0 / nat_div_ceil_inequality ^ μ * (nat_div_ceil_inequality ^ μ * Real.exp (L (π x))) := by field_simp
      _ ≤ max C₁ 0 / nat_div_ceil_inequality ^ μ * (Real.exp (L (π x)) * Real.exp (log_product_energy ξ (U.p (π x))) ^ μ) := by
          rw [mul_comm (nat_div_ceil_inequality ^ μ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h_poly_coeff_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => log_height_bound i)) hE
  · push Not at h_integrable_12
    obtain ⟨i, hi⟩ := h_integrable_12
    have term_jgyfqx : ∀ j, j ≠ i → ρ ≤ ‖U.p (π x) - ξ j‖ := by
      intro j hj
      have hs := hsep i j (Ne.symm hj)
      have distance_triangle_ineq : ‖ξ i - ξ j‖ ≤ ‖U.p (π x) - ξ j‖ + ‖U.p (π x) - ξ i‖ := by
        calc ‖ξ i - ξ j‖ = ‖(U.p (π x) - ξ j) - (U.p (π x) - ξ i)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have h1 := (hW (U.p (π x)) fatou_component).2 i hi term_jgyfqx
    obtain ⟨h_one_le_pow_5, hfi⟩ := hball i (U.p (π x)) hi x ⟨hxU, rfl⟩
    have ht : (‖U.p (π x) - ξ i‖ ^ 2) ^ μ ≤ Real.exp (log_product_energy ξ (U.p (π x))) ^ μ / nat_div_ceil_inequality ^ μ := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ μ
      rw [le_div_iff₀ h_aeval_eq_submodule, mul_comm]
      exact h1
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ Real.exp (c i) * Real.exp (L (π x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖f x‖ ^ 2 ≤ (C i * ‖U.p (π x) - ξ i‖ ^ μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfi 2
      _ = C i ^ 2 * (‖U.p (π x) - ξ i‖ ^ 2) ^ μ := by ring
      _ ≤ C i ^ 2 * (Real.exp (log_product_energy ξ (U.p (π x))) ^ μ / nat_div_ceil_inequality ^ μ) := by gcongr
      _ = C i ^ 2 / nat_div_ceil_inequality ^ μ * 1 * Real.exp (log_product_energy ξ (U.p (π x))) ^ μ := by ring
      _ ≤ C i ^ 2 / nat_div_ceil_inequality ^ μ * (Real.exp (c i) * Real.exp (L (π x))) *
          Real.exp (log_product_energy ξ (U.p (π x))) ^ μ := by gcongr
      _ = C i ^ 2 / nat_div_ceil_inequality ^ μ * Real.exp (c i) *
          (Real.exp (L (π x)) * Real.exp (log_product_energy ξ (U.p (π x))) ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => log_height_bound j)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left h_poly_coeff_nonneg)) hE

private lemma dimension_bound_weighted_pullback (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : structure_with_polynomial_data X (n + 1))
    (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V 1) (ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1)) (h_inv_in_g : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < squared_norm_sum_main_multivariable_approximation (U.p x - ξ i))
    (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.degree_d_covering π d)
    (hL : U.HasGoodLimit L) :
    dim ((U.pull π).cauchy_bounded_distance (L ∘ π)) ≤ dim ((V.pull π).cauchy_bounded_distance ((L + (μ : ℝ) • (log_product_energy ξ ∘ U.p)) ∘ π)) +
      r * (d * U.max_fiber_cardinality * (μ + n).choose (n + 1)) := by
  classical
  obtain ⟨h_witness_change, -, left_kernel_prop, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨h_covering_9, -, -, -, hφ⟩ := hcov X' π d hπ
  obtain ⟨h_cover_result, h_cover_6, -, -, -, h_cover_result_3, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  obtain ⟨h_cover_14, -, -, -, -, cover_result_2, -⟩ := l.cover (n + 1) X X' V π d h_witness_change.1 h_covering_9
  have h_continuous_11 : ContinuousOn L U.Ω := ((l.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1).2.2.2.2.2.2.2.2 L hL).1
  have h_cont_on_comp : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) := h_continuous_11.comp hπ.1.continuousOn fun x hx => hx
  obtain ⟨-, group_morphism_eq_of_hom_eq, -, hdim⟩ := hφ (L ∘ π) h_cont_on_comp
  let A := Submodule.span ℂ ((U.pull π).cauchy_bounded_distance (L ∘ π))
  have h_a_2 : (A : Set (X' → ℂ)) = (U.pull π).cauchy_bounded_distance (L ∘ π) := (l.mass (n + 1) X' (U.pull π) h_cover_result).2.2.1 (L ∘ π)
  have : FiniteDimensional ℂ A := ((l.chart_growth_finiteness (n + 1) X' (U.pull π) h_cover_result).2 (L ∘ π) (h_cover_result_3 L hL)).2.1
  have mem_adjoin : ∀ f, f ∈ A ↔ f ∈ (U.pull π).cauchy_bounded_distance (L ∘ π) := fun f => by rw [← h_a_2]; rfl
  let R : A →ₗ[ℂ] (X' → ℂ) := set_indicator_linear_map (π ⁻¹' V.Ω) ∘ₗ A.subtype
  have hrange : Submodule.span ℂ ((V.pull π).cauchy_bounded_distance (L ∘ π)) ≤ LinearMap.range R := by
    rw [Submodule.span_le]
    intro f' hf'
    obtain ⟨g, hg, hgf⟩ := group_morphism_eq_of_hom_eq f' hf'
    refine ⟨⟨g, (mem_adjoin g).2 hg⟩, ?_⟩
    funext x
    show (π ⁻¹' V.Ω).indicator g x = f' x
    by_cases hx : x ∈ π ⁻¹' V.Ω
    · rw [Set.indicator_of_mem hx]
      exact hgf hx
    · rw [Set.indicator_of_notMem hx]
      exact (hf'.2.1 x hx).symm
  have hinj : Function.Injective R := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    have h2 := Submodule.finrank_mono hrange
    have hd : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).cauchy_bounded_distance (L ∘ π))) = Module.finrank ℂ A := hdim
    have h3 : Module.finrank ℂ (LinearMap.ker R) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 h3
  have non_splitting_chain : ∀ f ∈ A, (U.pull π).holomorphic_on_chart f := fun f hf => ((mem_adjoin f).1 hf).1
  have h_sum_eq_8 := fun i => l.construct_jacket_instance (n + 1) μ X' (U.pull π) A (ξ i) h_cover_result (hξ i) non_splitting_chain
  choose det_valuation hlj using h_sum_eq_8
  let Φ := LinearMap.pi det_valuation
  let W := Submodule.span ℂ ((V.pull π).cauchy_bounded_distance ((L + (μ : ℝ) • (log_product_energy ξ ∘ U.p)) ∘ π))
  have hχ := composition_is_admissible l U V hU hUV ξ hpos
  have : FiniteDimensional ℂ W := ((l.chart_growth_finiteness (n + 1) X' (V.pull π) h_cover_14).2 _
    (cover_result_2 _ (Submodule.add_mem _ (left_kernel_prop L hL) (Submodule.smul_mem _ _ hχ)))).2.1
  let T := R ∘ₗ (LinearMap.ker Φ).subtype
  have hT : Function.Injective T := hinj.comp Subtype.val_injective
  have h_kernel_bound_3 : LinearMap.range T ≤ W := by
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (indicator_preserves_weighted_membership l U V hU hUV ξ h_inv_in_g hξ hpos π d μ L hπ hL _
      ((mem_adjoin _).1 k.1.2) fun i => hlj i k.1 ?_)
    have := congrFun (LinearMap.mem_ker.1 k.2) i
    simpa [Φ] using this
  have hK : Module.finrank ℂ (LinearMap.ker Φ) ≤ Module.finrank ℂ W := by
    rw [← LinearMap.finrank_range_of_inj hT]
    exact Submodule.finrank_mono h_kernel_bound_3
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hR : Module.finrank ℂ (LinearMap.range Φ) ≤
      r * ((U.pull π).max_fiber_cardinality * (μ + (n + 1) - 1).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans ?_
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  have hN : (U.pull π).max_fiber_cardinality * (μ + (n + 1) - 1).choose (n + 1) = d * U.max_fiber_cardinality * (μ + n).choose (n + 1) := by
    rw [h_cover_6, show μ + (n + 1) - 1 = μ + n by omega]
  have hR' : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * U.max_fiber_cardinality * (μ + n).choose (n + 1)) :=
    hR.trans_eq (by rw [hN])
  show Module.finrank ℂ A ≤ Module.finrank ℂ W + _
  omega

theorem main_result_22 : prop_interpolation_extension_bound_chain := by
  intro l n r X _ U ξ hU h_inv_in_g hξ
  obtain ⟨V, hUV, hp, hpos⟩ := existence_of_separated_subcover l U hU ξ
  have hV : V.valid_branch_chart := hUV.1
  refine ⟨V, log_product_energy ξ ∘ U.p, hUV, hp, ?_, ?_, ?_⟩
  · rw [← hp]
    exact is_admissible_weight_valuation_dimension_and_covering_bounds l V hV ξ (by simpa [hp] using hpos)
  · intro Λ μ hΛ f hf
    exact extension_with_local_integrability l U V hU hUV ξ hξ hpos Λ μ hΛ f hf
  · intro X' _ π d μ L hπ hL
    exact dimension_bound_weighted_pullback l U V hU hUV ξ h_inv_in_g hξ hpos X' π d μ L hπ hL

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
