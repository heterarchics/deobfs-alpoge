import Mathlib
import Proofs.analytic_local_solutions
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

section algebraic_dependence_identity

variable {d : Type}

private lemma analytic_mv_poly_eval [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma analytic_poly_of_mv_poly_eval [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => eval_mod_p R (ξ w) (φ w)) D := by
  have expand : ∀ w, eval_mod_p R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold eval_mod_p
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analytic_mv_poly_eval hξ _ w hw).mul ((hφ w hw).pow i)

private lemma analytic_coordinate_projection_symmetric_matrix_foundation [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma analytic_mv_poly_eval_alt (n0 : triangular_action_conditions) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, algebraic_dependence_identity D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    algebraic_dependence_identity D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma analytic_projection_alt (n0 : triangular_action_conditions) (D : Set (d → ℂ)) (i : d) : algebraic_dependence_identity D fun w => w i := by
  show algebraic_dependence_symmetric_matrix_foundation D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma analytic_poly_composition_alt (n0 : triangular_action_conditions) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, algebraic_dependence_identity D fun w => ξ w k) (hφ : algebraic_dependence_identity D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : algebraic_dependence_identity D fun w => eval_mod_p R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma analytic_sum (n0 : triangular_action_conditions) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : algebraic_dependence_identity D φ)
    (hψ : algebraic_dependence_identity D ψ) : algebraic_dependence_identity D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma analytic_product_symmetric_matrix_foundation (n0 : triangular_action_conditions) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : algebraic_dependence_identity D φ)
    (hψ : algebraic_dependence_identity D ψ) : algebraic_dependence_identity D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma constant_function_is_polynomial (n0 : triangular_action_conditions) (D : Set (d → ℂ)) (c : ℂ) : algebraic_dependence_identity D fun _ => c := by
  show algebraic_dependence_symmetric_matrix_foundation D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma analytic_difference (n0 : triangular_action_conditions) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : algebraic_dependence_identity D φ)
    (hψ : algebraic_dependence_identity D ψ) : algebraic_dependence_identity D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using analytic_sum n0 hφ (analytic_product_symmetric_matrix_foundation n0 (constant_function_is_polynomial n0 D (-1)) hψ)

private lemma analytic_finite_sum_symmetric_matrix_foundation (n0 : triangular_action_conditions) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, algebraic_dependence_identity D (φ i)) : algebraic_dependence_identity D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_function_is_polynomial n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact analytic_sum n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma analytic_identity_on_zero_set [Fintype d] (n1 : height_bound_implications) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : good_analytic_map_structure a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : algebraic_dependence_identity D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.h_domain_open hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end algebraic_dependence_identity

private lemma fderiv_vector_zero {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma bezout_coprime_data.poly_component_nonzero {d ι : Type} (Q : bezout_coprime_data d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section refined_local_solution_data

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : proper_analytic_action_data g m}
  {v1 : upper_triangle_function g} {C : analytic_connection_data U v1} {α : ℂ → upper_triangle_function g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma local_solution_data_group_action_analytic_solution.combined_map_well_defined (X : local_solution_data_group_action_analytic_solution C α ρ a) (j : m ⊕ topologically_generates g × topologically_generates g) :
    algebraic_dependence_identity X.D fun w => Sum.elim (X.ξ w) (fun e : topologically_generates g × topologically_generates g => X.gl_int_to_matrix_R w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.poly_component_nonzero j, fun w hw => ?_⟩
  exact (X.lt_def_2 w hw).2 j

private lemma local_solution_data_group_action_analytic_solution.xi_component_analytic (X : local_solution_data_group_action_analytic_solution C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analytic_on_domain w hw) j

private lemma local_solution_data_group_action_analytic_solution.sigma_component_analytic (X : local_solution_data_group_action_analytic_solution C α ρ a) (p : finset_inr_univ g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analytic_on_domain_2 w hw) p

private lemma local_solution_data_group_action_analytic_solution.analytic_function_vanishes_on_inl (n0 : triangular_action_conditions) (n1 : height_bound_implications) (X : local_solution_data_group_action_analytic_solution C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : algebraic_dependence_identity X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, eval_mod_p R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    algebraic_dependence_symmetric_matrix_foundation X.D (fun w i => w (.inl i)) φ := by
  have han' := analytic_poly_of_mv_poly_eval (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => analytic_coordinate_projection_symmetric_matrix_foundation (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := analytic_poly_composition_alt (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => analytic_projection_alt n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, analytic_identity_on_zero_set n1 X.perturbed_matrix han' hn' h0⟩

private lemma local_solution_data_group_action_analytic_solution.xi_nonvanishing_symmetric_matrix_foundation (X : local_solution_data_group_action_analytic_solution C α ρ a) (j : m) : algebraic_dependence_identity X.D fun w => X.ξ w j := by
  simpa using X.combined_map_well_defined (.inl j)

private lemma local_solution_data_group_action_analytic_solution.nonvanishing_symmetric_matrix_foundation (X : local_solution_data_group_action_analytic_solution C α ρ a) (k l : topologically_generates g) : algebraic_dependence_identity X.D fun w => X.gl_int_to_matrix_R w k l := by
  simpa using X.combined_map_well_defined (.inr (k, l))

private lemma refined_local_solution_data.ux_of_s_nonvanishing (h_poincare : poincare_function_statement) (symmetric_matrix_found : algebraic_dependence_criterion_symmetric_matrix_foundation) (X : refined_local_solution_data C α ρ a) (j : m) :
    algebraic_dependence_identity X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.perturbed_matrix.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.perturbed_matrix.maps hu0, rfl⟩
  have h_analytic_on_ball : AnalyticOnNhd ℂ (fun v (p : finset_inr_univ g) => U.x v (C.f p)) C.W := fun v boolean_component_weight =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analytic v (C.sub boolean_component_weight)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v boolean_component_weight =>
    (analyticAt_pi_iff.1 (U.analytic v (C.sub boolean_component_weight)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨w_is_grade_zero, hw0, rfl⟩, r_nonneg⟩, hR⟩ := h_poincare (finset_inr_univ g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen h_analytic_on_ball C.p_adic_lift_bound hcont (C.etale_nonvanishing_coefficient j)
    (Set.image_subset_iff.2 fun w hw => (X.eventually_finite_set_in_reduction w hw).1) hT
  have h_x_eq_xi : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.eventually_finite_set_in_reduction w hw).2.2 p
  refine symmetric_matrix_found (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (finset_inr_univ g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.perturbed_matrix.h_domain_open X.perturbed_matrix.conv.isPreconnected
    (fun i => analytic_coordinate_projection_symmetric_matrix_foundation i)
    (fun k => ⟨X.xi_component_analytic (C.f k), X.xi_nonvanishing_symmetric_matrix_foundation (C.f k)⟩) ⟨w_is_grade_zero, hw0, ?_⟩ ?_
  · rw [← h_x_eq_xi w_is_grade_zero hw0]
    exact r_nonneg
  · intro w hw
    show eval_mod_p R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← h_x_eq_xi w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma refined_local_solution_data.ux_s_equals_xi (n0 : triangular_action_conditions) (n1 : height_bound_implications) (h_poincare : poincare_function_statement) (symmetric_matrix_found : algebraic_dependence_criterion_symmetric_matrix_foundation) (X : refined_local_solution_data C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.analytic _ (C.sub (X.eventually_finite_set_in_reduction w hw).1)) j).comp (X.integer_nullstellensatz_bound w hw)).sub
      (X.xi_component_analytic j w hw)
  have hn := analytic_difference n0 (X.ux_of_s_nonvanishing h_poincare symmetric_matrix_found j) (X.xi_nonvanishing_symmetric_matrix_foundation j)
  refine sub_eq_zero.1 (analytic_identity_on_zero_set n1 X.perturbed_matrix han hn (fun u hu => ?_) w hw)
  simp [X.fiber_image_set_finite_branch_covering u hu, (X.val u hu).2.1]

private lemma refined_local_solution_data.sigma_w_bound (n0 : triangular_action_conditions) (n1 : height_bound_implications) (hP : main_hypothesis_bundle_derivation_property_equivalence C α ρ a) (X : refined_local_solution_data C α ρ a) :
    ∀ w ∈ X.D, (X.gl_int_to_matrix_R w).toBlocks₁₂ = sym (X.σ w) * (X.gl_int_to_matrix_R w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      algebraic_dependence_identity X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.sigma_component_analytic _, X.alg_dep_id _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.sigma_component_analytic _, X.alg_dep_id _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.gl_int_to_matrix_R w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.gl_int_to_matrix_R w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.triple_near_orthogonality_bound _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.triple_near_orthogonality_bound _ _ w hw))
  have hn : algebraic_dependence_identity X.D fun w => X.gl_int_to_matrix_R w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.gl_int_to_matrix_R w (.inr k) (.inr j) :=
    analytic_difference n0 (X.nonvanishing_symmetric_matrix_foundation _ _) (analytic_finite_sum_symmetric_matrix_foundation n0 _ fun k _ => analytic_product_symmetric_matrix_foundation n0 (hsym k).2 (X.nonvanishing_symmetric_matrix_foundation _ _))
  have hz := analytic_identity_on_zero_set n1 X.perturbed_matrix han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have boolean_component_weight : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) boolean_component_weight)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, analytic_connection_data.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma local_solution_data_group_action_analytic_solution.derivative_vanishes_inl_under_factorization (n0 : triangular_action_conditions) (n1 : height_bound_implications) (square_cubic_bound : bilinear_trace_bound)
    (X : local_solution_data_group_action_analytic_solution C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : algebraic_dependence_identity X.D φ) (hψ : algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (complex_sign_to_zmod2 : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, h_witness_20⟩ := hψ
  have halg := X.analytic_function_vanishes_on_inl n0 n1 han hn hR fun u hu => by
    rw [complex_sign_to_zmod2 u hu]
    exact h_witness_20 u (X.sub hu)
  exact square_cubic_bound.2 d1 d2 X.D φ X.perturbed_matrix.h_domain_open han halg

private lemma refined_local_solution_data.sigma_derivative_vanishes_inl (n0 : triangular_action_conditions) (n1 : height_bound_implications) (square_cubic_bound : bilinear_trace_bound) (hP : main_hypothesis_bundle_derivation_property_equivalence C α ρ a)
    (X : refined_local_solution_data C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  fderiv_vector_zero (X.analytic_on_domain_2 w hw).differentiableAt fun p =>
    X.derivative_vanishes_inl_under_factorization n0 n1 square_cubic_bound (X.sigma_component_analytic p) (X.alg_dep_id p) (hP.alg_dependence_2 p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma refined_local_solution_data.s_derivative_vanishes_inl (n0 : triangular_action_conditions) (n1 : height_bound_implications) (square_cubic_bound : bilinear_trace_bound) (hP : main_hypothesis_bundle_derivation_property_equivalence C α ρ a)
    (X : refined_local_solution_data C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have h_log_sum_bound_2 := (X.eventually_finite_set_in_reduction w hw).1
  have h_exists_f : DifferentiableAt ℂ (fun v (p : finset_inr_univ g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analytic _ (C.sub h_log_sum_bound_2)) (C.f p)).differentiableAt
  have theorem_aux : DifferentiableAt ℂ X.s w := (X.integer_nullstellensatz_bound w hw).differentiableAt
  have heq : (fun v (p : finset_inr_univ g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.perturbed_matrix.h_domain_open.mem_nhds hw) fun y hy =>
      funext fun p => (X.eventually_finite_set_in_reduction y hy).2.2 p
  have h_diff_at_2 : DifferentiableAt ℂ (fun y (p : finset_inr_univ g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.xi_component_analytic (C.f p) w hw).differentiableAt
  have house_zero_eq_zero_house_function_and_theta_polynomials : fderiv ℂ (fun y (p : finset_inr_univ g) => X.ξ y (C.f p)) w z = 0 :=
    fderiv_vector_zero h_diff_at_2 fun p =>
      X.derivative_vanishes_inl_under_factorization n0 n1 square_cubic_bound (X.xi_component_analytic (C.f p)) (X.xi_nonvanishing_symmetric_matrix_foundation (C.f p))
        (hP.etale_nonvanishing_coefficient (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.p_adic_lift_bound _ h_log_sum_bound_2
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w h_exists_f theorem_aux, heq.fderiv_eq, house_zero_eq_zero_house_function_and_theta_polynomials]

end refined_local_solution_data

theorem main_result_symmetric_matrix_foundation_2 : main_hypotheses_a := by
  intro n0 n1 h_poincare symmetric_matrix_found square_cubic_bound g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.ux_s_equals_xi n0 n1 h_poincare symmetric_matrix_found w hw, X.sigma_w_bound n0 n1 hP w hw, fun z hz =>
    ⟨X.sigma_derivative_vanishes_inl n0 n1 square_cubic_bound hP w hw z hz, X.s_derivative_vanishes_inl n0 n1 square_cubic_bound hP w hw z hz⟩⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
