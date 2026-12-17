import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

private theorem upper_level_set_monotone_valuation_dimension_and_covering_bounds {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.submatrix_adjugate_row φ ⊆ U.submatrix_adjugate_row ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold structure_with_polynomial_data.top_val
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private lemma cover_has_partition_of_unity {X : Type} [TopologicalSpace X] {N : ℕ} (U : structure_with_polynomial_data X N) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma nonneg_valuation_dimension_and_covering_bounds {N : ℕ} (v : lifting_data_valuation_ring_axioms N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma valuation_nonneg_on_module {X : Type} {N : ℕ} (U : structure_with_polynomial_data X N) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (nonneg_valuation_dimension_and_covering_bounds _))

private lemma dimension_monotone_in_function (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {N : ℕ} (U : structure_with_polynomial_data X N) (hU : U.valid_branch_chart)
    {φ ψ : X → ℝ} (hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ) (h : ∀ x, φ x ≤ ψ x) : dim (U.submatrix_adjugate_row φ) ≤ dim (U.submatrix_adjugate_row ψ) := by
  have := ((l.chart_growth_finiteness _ X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (upper_level_set_monotone_valuation_dimension_and_covering_bounds U h))

private lemma limsup_nonneg_of_eventually_nonneg {u : ℝ → ℝ} (h : ∀ᶠ s in atTop, 0 ≤ u s) : 0 ≤ limsup u atTop := by
  rw [limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  have ha' : ∀ᶠ s in atTop, u s ≤ a := ha
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := (h.and ha').exists
  linarith

private lemma cover_dimension_comparison_with_perturbation (l : entropy_admissibility) (dim_bound_pullback : dimension_bound_under_pullback) {X : Type} [TopologicalSpace X] {N : ℕ}
    (W : structure_with_polynomial_data X N) (hW : W.connected_branch_chart) {ψ P Q : X → ℝ} (hψ : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ) (hP : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation P) (hQ : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation Q)
    (hP0 : ∀ x, 0 ≤ P x) (h_log_height_nonneg_2 : ∀ x, 0 ≤ Q x) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {g : X → ℂ}
    (hg : g ∈ W.bounded_function_subalgebra (a • P - b • Q)) (hg0 : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, dim (W.submatrix_adjugate_row (s • (ψ + ε • Q))) ≤ dim (W.submatrix_adjugate_row (s • (ψ + δ • P))) := by
  set ε := δ * b / (2 * (a + 1)) with set_eps
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (a + 1) / δ)] with s hs
  have hsδ : 2 * (a + 1) ≤ s * δ := (div_le_iff₀ hδ).1 hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ 2 * (a + 1) / δ := by positivity
    linarith
  set m := ⌈s * ε / b⌉₊
  have height_of_finite_family_nonneg : 0 ≤ s * ε / b := by positivity
  have hm1 : s * ε / b ≤ m := Nat.le_ceil _
  have exponential_inverse_for_level_two : (m : ℝ) < s * ε / b + 1 := Nat.ceil_lt_add_one height_of_finite_family_nonneg
  have hmb : s * ε ≤ m * b := by rwa [div_le_iff₀ hb] at hm1
  have ht : s * ε / b * (2 * (a + 1)) = s * δ := by
    rw [set_eps]
    field_simp
  have integrality_from_condition : (m : ℝ) * a ≤ s * δ := by
    nlinarith [mul_le_mul_of_nonneg_right exponential_inverse_for_level_two.le ha, mul_nonneg height_of_finite_family_nonneg ha]
  have analytic_approx : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (s • (ψ + ε • Q)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hQ))
  have h_bound_121 : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (a • P - b • Q) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  have iterated_tower_bounds_2 : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (s • (ψ + δ • P)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hP))
  have hmul := (dim_bound_pullback N X X W id 1 (s • (ψ + ε • Q)) (a • P - b • Q) g m hW (cover_has_partition_of_unity W) analytic_approx h_bound_121 hg hg0).1
  refine hmul.trans (dimension_monotone_in_function l W hW.1 iterated_tower_bounds_2 fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hmb (h_log_height_nonneg_2 x), mul_le_mul_of_nonneg_right integrality_from_condition (hP0 x)]

private lemma dim_comparison_implies_weight_inequality (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : structure_with_polynomial_data X (n + 1))
    (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ)
    (h : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      dim (V.submatrix_adjugate_row (s • (φ + ε • V.α))) ≤ dim (U.submatrix_adjugate_row (s • (φ + δ • U.α)))) :
    V.atom_2 φ ≤ U.atom_2 φ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold structure_with_polynomial_data.atom_2
  refine le_ciInf fun δ => ?_
  obtain ⟨ε, hε, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h δ δ.2
  have h_max_degree_exists : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span (l.weakly_differentiable_of_norm_bounded _ X U hU).2.2.2.2.2.2.1
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ + (δ : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_max_degree_exists)
  obtain ⟨C, hC⟩ := ((l.chart_growth_finiteness _ X U hU).2 _ h_cong_lift).2.2.2.2
  refine (ciInf_le ⟨0, ?_⟩ ⟨ε, hε⟩).trans ?_
  · rintro _ ⟨e, rfl⟩
    refine limsup_nonneg_of_eventually_nonneg ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_nonneg (by positivity) (pow_nonneg hs.le _)
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, eventually_gt_atTop 0] with s hs hs0
      have hd : (dim (V.submatrix_adjugate_row (s • (φ + ε • V.α))) : ℝ) ≤ dim (U.submatrix_adjugate_row (s • (φ + (δ : ℝ) • U.α))) := by
        exact_mod_cast hs
      gcongr
    · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_gt_atTop 0] with s hs; exact div_nonneg (by positivity) (pow_nonneg hs.le _))
    · refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hpos : (0 : ℝ) < s ^ (n + 1) := pow_pos (lt_of_lt_of_le one_pos hs) _
      rw [div_le_iff₀ hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

private lemma mv_poly_eval_growth_bound_discriminant_height_main (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {N : ℕ} (U : structure_with_polynomial_data X N) (hU : U.valid_branch_chart) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (U.Δ.totalDegree + 1) := by
  obtain ⟨-, a, C₀, hC₀⟩ := (l.weakly_differentiable_of_norm_bounded N X U hU).1 U.Δ
  have spectrum_map_comp : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  refine ⟨max 1 C₀, zero_le_one.trans spectrum_map_comp, fun x hx => ?_⟩
  have hP : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := le_add_of_nonneg_right (nonneg_valuation_dimension_and_covering_bounds _)
  have hP0 : 0 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := zero_le_one.trans hP
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans spectrum_map_comp) (pow_nonneg hP0 _))
    (Nat.succ_ne_zero a)).1 ?_
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + 1)
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖MvPolynomial.eval (U.p x) U.Δ‖ := pow_succ _ _
    _ ≤ C₀ * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hC₀ x hx
    _ ≤ max 1 C₀ ^ (a + 1) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ ((a + 1) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ spectrum_map_comp (Nat.succ_ne_zero a)))
          (pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ (Nat.le_succ a))) (pow_nonneg hP0 _)
          (pow_nonneg (zero_le_one.trans spectrum_map_comp) _)
    _ = (max 1 C₀ * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ (a + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (a + 1)]

private lemma eval_power_times_function_bound (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {N : ℕ} (U : structure_with_polynomial_data X N) (hU : U.valid_branch_chart)
    {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) : ∃ a : ℕ, ∀ A, a ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, hC⟩ := hf
  obtain ⟨C₁, h_c1_nonneg, hC₁⟩ := mv_poly_eval_growth_bound_discriminant_height_main l U hU
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
  refine ⟨C₁ ^ k * max C 0, by positivity, fun x hx => ?_⟩
  have hP0 : 0 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := add_nonneg zero_le_one (nonneg_valuation_dimension_and_covering_bounds _)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (C₁ * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ k *
        (max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x hx) k)
          ((hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _)))
          (by positivity) (by positivity)
    _ = C₁ ^ k * max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ ((a + k) * (U.Δ.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul, show (a + k) * (U.Δ.totalDegree + 1) =
          (U.Δ.totalDegree + 1) * k + a * (U.Δ.totalDegree + 1) by ring, pow_add]
        ring

private lemma existence_nonzero_section_shifted (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : structure_with_polynomial_data X n) (J : X → ℂ)
    (hU : U.valid_branch_chart) (hUV : U.graded_automorphism V J) :
    ∃ (N : ℕ) (g : X → ℂ), g ∈ V.bounded_function_subalgebra ((N : ℝ) • U.α - (1 : ℝ) • V.α) ∧ g ≠ 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨h, hh, sym_implies, hpf⟩, h_uv_component, -⟩ := hUV
  choose f hf hfe using hpf
  obtain ⟨a₀, ha₀⟩ := eval_power_times_function_bound l U hU hh
  choose a ha using fun i => eval_power_times_function_bound l U hU (hf i)
  set A := a₀ + ∑ i, a i
  obtain ⟨C₀, -, hC₀⟩ := ha₀ A (Nat.le_add_right _ _)
  choose C valuation_compat_4 hC using fun i => ha i A
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  set d := U.Δ.totalDegree + 1
  have hD : V.monodromy_around_circle fun x => MvPolynomial.eval (U.p x) U.Δ := (h_uv_component _ ((l.weakly_differentiable_of_norm_bounded n X U hU).1 U.Δ)).1
  have h_not_in_ideal_2 : V.monodromy_around_circle h := (h_uv_component h hh).1
  have hx0_ne_zero : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by rw [sym_implies] at hx₀; exact hx₀
  refine ⟨2 * (A * d), V.Ω.indicator fun x => MvPolynomial.eval (U.p x) U.Δ ^ A * h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O σ hσ
    refine (((hD O σ hσ).pow A).mul (h_not_in_ideal_2 O σ hσ)).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · exact fun x hx => indicator_of_notMem hx _
  · refine ⟨C₀ ^ 2 + ∑ i, C i ^ 2, fun x hx => ?_⟩
    have hxU : x ∈ U.Ω ∧ h x ≠ 0 := by rw [sym_implies] at hx; exact hx
    rw [indicator_of_mem hx]
    have hP : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := add_pos_of_pos_of_nonneg one_pos (nonneg_valuation_dimension_and_covering_bounds _)
    have hQ : 0 < 1 + squared_norm_sum_main_multivariable_approximation (V.p x) := add_pos_of_pos_of_nonneg one_pos (nonneg_valuation_dimension_and_covering_bounds _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, structure_with_polynomial_data.α]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hP, Real.exp_log hQ, ← mul_div_assoc, le_div_iff₀ hQ]
    have e1 : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 * ‖V.p x i‖ ^ 2 =
        (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
      intro i
      rw [← hfe i x hx, norm_mul]
      ring
    have index_three : (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 ≤ (C₀ * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC₀ x hxU.1) 2
    have bi : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 ≤
        (C i * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * d)) ^ 2 := fun i =>
      pow_le_pow_left₀ (by positivity) (hC i x hxU.1) 2
    calc ‖MvPolynomial.eval (U.p x) U.Δ ^ A * h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x))
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 +
            ∑ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
          rw [mul_add, mul_one, norm_mul, norm_pow]
          unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
          rw [Finset.mul_sum]
          simp_rw [e1]
      _ ≤ (C₀ * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * d)) ^ 2 + ∑ i, (C i * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * d)) ^ 2 :=
          add_le_add index_three (Finset.sum_le_sum fun i _ => bi i)
      _ = (C₀ ^ 2 + ∑ i, C i ^ 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (2 * (A * d)) := by
          rw [add_mul (C₀ ^ 2), Finset.sum_mul]
          simp_rw [mul_pow, ← pow_mul, mul_comm (A * d) 2]
  · intro h0
    have := congrFun h0 x₀
    rw [indicator_of_mem hx₀] at this
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 x₀ hx0_ne_zero.1)) hx0_ne_zero.2 this

theorem conjunction_implies_multiplicity_chart_invariance : implication_to_valuation_dimension_and_covering_bounds_4 := by
  intro l _ dim_bound_pullback _ valuation_dim_implication n X _ U V J φ hU hUV hφ
  have hUs := hU.1
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := l.change (n + 1) X U V J hU hUV
  have hV : V.connected_branch_chart := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1
  have left_kernel_prop : ∀ ψ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2.1
  have hcov := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2.2 X id 1 (cover_has_partition_of_unity U)
  have integral_closure_to_integral_domain_hom := l.weakly_differentiable_of_norm_bounded (n + 1) X U hUs
  have weakly_diff_succ := l.weakly_differentiable_of_norm_bounded (n + 1) X V hV.1
  have h_max_degree_exists : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span integral_closure_to_integral_domain_hom.2.2.2.2.2.2.1
  have h_has_good_limit_8 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation V.α := Submodule.subset_span weakly_diff_succ.2.2.2.2.2.2.1
  have hcont : ∀ ψ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → ContinuousOn ψ U.Ω := fun ψ hψ => (integral_closure_to_integral_domain_hom.2.2.2.2.2.2.2.2 ψ hψ).1
  have hdim : ∀ ψ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → dim (V.submatrix_adjugate_row ψ) = dim (U.submatrix_adjugate_row ψ) := fun ψ hψ =>
    (hcov.2.2.2.2 ψ (hcont ψ hψ)).2.2.1
  have hsU : ∀ s δ : ℝ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (s • (φ + δ • U.α)) := fun s δ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_max_degree_exists))
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨N, g, hg, hg0⟩ := existence_nonzero_section_shifted l U V J hUs hUV
    refine dim_comparison_implies_weight_inequality l U V hUs hφ fun δ hδ => ?_
    obtain ⟨ε, hε, homogeneous_form_eval_diophantine_approximation_main_2⟩ := cover_dimension_comparison_with_perturbation l dim_bound_pullback V hV (left_kernel_prop φ hφ) (left_kernel_prop _ h_max_degree_exists) h_has_good_limit_8 (valuation_nonneg_on_module U)
      (valuation_nonneg_on_module V) one_pos (Nat.cast_nonneg N) hg hg0 hδ
    exact ⟨ε, hε, homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => hs.trans (hdim _ (hsU s δ)).le⟩
  · obtain ⟨c, k, hk, g, hg, hg0⟩ := (valuation_dim_implication n X V U.α hV (left_kernel_prop _ h_max_degree_exists)).2.2.2.2.2.2.2.2
    rw [smul_sub, smul_smul] at hg
    refine dim_comparison_implies_weight_inequality l V U hV.1 (left_kernel_prop φ hφ) fun δ hδ => ?_
    obtain ⟨ε, hε, homogeneous_form_eval_diophantine_approximation_main_2⟩ := cover_dimension_comparison_with_perturbation l dim_bound_pullback V hV (left_kernel_prop φ hφ) h_has_good_limit_8 (left_kernel_prop _ h_max_degree_exists) (valuation_nonneg_on_module V)
      (valuation_nonneg_on_module U) (Nat.cast_pos.2 hk) (by positivity) hg hg0 hδ
    exact ⟨ε, hε, homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => (hdim _ (hsU s ε)).symm.le.trans hs⟩
  · obtain ⟨h, hh, sym_implies, -⟩ := hUV.2.2.1
    constructor
    · rintro ⟨k, hk, f, hf, rational_in_zmultiples_implies_zero⟩
      have has_good_limit : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
      obtain ⟨g, hg, hgf⟩ := (hcov.2.2.2.2 _ (hcont _ has_good_limit)).2.1 f hf
      obtain ⟨x, hx⟩ := Function.ne_iff.1 rational_in_zmultiples_implies_zero
      have hxV : x ∈ V.Ω := by
        by_contra hxV
        exact hx (hf.2.1 x hxV)
      refine ⟨k, hk, g, hg, fun hg0 => hx ?_⟩
      have := hgf hxV
      rw [hg0] at this
      exact this.symm
    · rintro ⟨k, hk, g, hg, hg0⟩
      have hsub : V.Ω ⊆ U.Ω := fun x hx => by
        rw [sym_implies] at hx
        exact hx.1
      have hgV : V.monodromy_around_circle g := hcov.2.1 g hg.1
      refine ⟨k, hk, V.Ω.indicator g, ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
      · intro O σ hσ
        refine (hgV O σ hσ).congr fun ξ hξ => ?_
        simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
      · obtain ⟨C, hC⟩ := hg.2.2
        exact ⟨C, fun x hx => by rw [indicator_of_mem hx]; exact hC x (hsub hx)⟩
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hg0
        have h_mem_preimage_3 : x₁ ∈ U.Ω := by
          by_contra h'
          exact hx₁ (hg.2.1 x₁ h')
        have lintegral_tsum_ite_eq_change_of_vars := l.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hUs
        have hclo := (lintegral_tsum_ite_eq_change_of_vars.2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x₁, h_mem_preimage_3, hx₁⟩).1
        obtain ⟨x₀, hx₀⟩ := hUV.2.1
        have term_uxvmsb : ContinuousOn h U.Ω := lintegral_tsum_ite_eq_change_of_vars.2.2.2.2.2.1 h hh.1
        obtain ⟨t, ht, h_intro_20⟩ := continuousOn_iff'.1 term_uxvmsb {0}ᶜ isOpen_compl_singleton
        have hx0_ne_zero : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by
          rw [sym_implies] at hx₀
          exact hx₀
        have h_kernel_4 : x₀ ∈ t := by
          have : x₀ ∈ h ⁻¹' {0}ᶜ ∩ U.Ω := ⟨hx0_ne_zero.2, hx0_ne_zero.1⟩
          rw [h_intro_20] at this
          exact this.1
        obtain ⟨y, specialization_transfer_preservation_polynomial_evaluation_and_n, hyU, hy⟩ := mem_closure_iff.1 (hclo hx0_ne_zero.1) t ht h_kernel_4
        have hyV : y ∈ V.Ω := by
          have : y ∈ t ∩ U.Ω := ⟨specialization_transfer_preservation_polynomial_evaluation_and_n, hyU⟩
          rw [← h_intro_20] at this
          rw [sym_implies]
          exact ⟨this.2, this.1⟩
        intro h0
        have := congrFun h0 y
        rw [indicator_of_mem hyV] at this
        exact hy this

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
