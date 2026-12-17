import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X X' : Type} {n : ℕ}

private lemma integral_monotone_in_g (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.top_val g ≤ U.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma log_norm_sq_is_plurisubharmonic {U : structure_with_polynomial_data X n} {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.admissible_data_condition_linear_recurrence_and_polynomial_bounds fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : bounded_height_framework.height_bound_conjectures_2.max_abs_value (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma psh_sum_of_finite_family (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (B i)) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, bound_add_diophantine_approximation_bounds_7, -⟩ := l.weakly_differentiable_of_norm_bounded n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bound_add_diophantine_approximation_bounds_7 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma psh_scalar_multiple (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B)
    (k : ℕ) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds ((k : ℝ) • B) := by
  have := psh_sum_of_finite_family l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma psh_implies_quasi_psh (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) :
    U.is_difference_of_basis_elements B :=
  ⟨B, 0, h, (l.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma quasi_psh_sum (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ ψ : X → ℝ} (hφ : U.is_difference_of_basis_elements φ)
    (hψ : U.is_difference_of_basis_elements ψ) : U.is_difference_of_basis_elements (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := l.weakly_differentiable_of_norm_bounded n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', bound_add_diophantine_approximation_bounds_7 _ _ hB hC, bound_add_diophantine_approximation_bounds_7 _ _ hB' hC', by abel⟩

private lemma quasi_psh_difference (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ ψ : X → ℝ} (hφ : U.is_difference_of_basis_elements φ)
    (hψ : U.is_difference_of_basis_elements ψ) : U.is_difference_of_basis_elements (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := l.weakly_differentiable_of_norm_bounded n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, bound_add_diophantine_approximation_bounds_7 _ _ hB hC', bound_add_diophantine_approximation_bounds_7 _ _ hB' hC, by abel⟩

private lemma implies_valuation_dimension_and_covering_bounds {U : structure_with_polynomial_data X n} {φ : X → ℝ} (h : U.is_difference_of_basis_elements φ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma quasi_psh_transfer_between_domains {n' : ℕ} {U : structure_with_polynomial_data X n} {U' : structure_with_polynomial_data X n'} (h_generic : ∀ B, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → U'.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) {φ : X → ℝ}
    (h : U.is_difference_of_basis_elements φ) : U'.is_difference_of_basis_elements φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', h_generic B hB, h_generic B' hB', rfl⟩

private lemma bounded_on_subdomain {U U' : structure_with_polynomial_data X n} (sym_implies : U'.Ω ⊆ U.Ω) (infimum_related_value : ∀ f, U.polynomial_growth_holomorphic f → U'.polynomial_growth_holomorphic f)
    {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : U'.admissible_data_condition_linear_recurrence_and_polynomial_bounds B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => infimum_related_value _ (hW i), fun x hx => hpos x (sym_implies hx)⟩


private lemma pullback_finite_integral_bound (l : entropy_admissibility) {e : ℕ} {U V : structure_with_polynomial_data X n} {J : X → ℂ} {π : X' → X}
    (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V J) (hπ : U.degree_d_covering π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (top_val_eq : U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (h_theta_2 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).top_val (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, h_cover_23, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, h_cover_10, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [h_cover_23 _ hg]
  calc (U.pull π).top_val (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).top_val (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine integral_monotone_in_g _ fun z hz => ?_
        by_cases left_kernel_of_one_minus_eps : J (π z) = 0
        · simp [left_kernel_of_one_minus_eps]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 left_kernel_of_one_minus_eps) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [h_theta_2 z hz])
    _ = U.top_val (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := h_cover_10 _
    _ ≤ U.top_val (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine integral_monotone_in_g _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold structure_with_polynomial_data.top_val
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) top_val_eq


private lemma nonzero_univariate_poly_finite_roots {D : MvPolynomial (Fin 1) ℂ} (hD : D ≠ 0) :
    {t : ℂ | MvPolynomial.eval (fun _ => t) D = 0}.Finite := by
  set D' : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) D with hD'
  have hcomp : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Subsingleton.elim i 0]
  have hinv : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) D' = D := by
    rw [hD', ← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
  have disc_ne_zero : D' ≠ 0 := by
    intro h0
    apply hD
    rw [← hinv, h0, map_zero]
  refine (Polynomial.finite_setOfPred_isRoot disc_ne_zero).subset fun t ht => ?_
  have heval : Polynomial.eval t D' = MvPolynomial.eval (fun _ => t) D := by
    rw [hD', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    simp
  show Polynomial.IsRoot D' t
  rw [Polynomial.IsRoot.def, heval]
  exact ht

private lemma analytic_function_poly_annihilator (l : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.connected_branch_chart) {h : X → ℂ}
    (hh : U.polynomial_growth_holomorphic h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ x ∈ U.Ω, h x = 0 → MvPolynomial.eval (U.p x) Q = 0 := by
  obtain ⟨-, -, -, hnorm, -⟩ := l.weakly_differentiable_of_norm_bounded n X U hU.1
  obtain ⟨a, P, hP⟩ := hnorm h hh
  have hQ : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → MvPolynomial.eval ξ (P.coeff 0) =
      ∏ i ∈ (hU.1.2.2.2 ξ).toFinset, (0 - MvPolynomial.eval ξ U.Δ ^ a * h i) := by
    intro ξ hξ
    rw [← Polynomial.eval₂_at_zero, hP ξ hξ 0, finprod_mem_eq_finite_toFinset_prod _ (hU.1.2.2.2 ξ)]
  refine ⟨P.coeff 0, fun h_log_height_nonneg_2 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, fiber_product_construction, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
    have h_ideal_membership_5 := (fiber_product_construction hU.2.isPreconnected h hh.1 h0).2
    obtain ⟨x₀, hx₀, -⟩ := h0
    have hopen : IsOpen {ξ : lifting_data_valuation_ring_axioms n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
    have hpos := hopen.measure_pos volume ⟨U.p x₀, hU.1.2.1 x₀ hx₀⟩
    obtain ⟨ξ, hξ, xi_not_in_support⟩ : ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ξ ∉ U.p '' {x ∈ U.Ω | h x = 0} := by
      by_contra hc
      refine hpos.ne' (measure_mono_null (fun ξ hξ => ?_) h_ideal_membership_5)
      by_contra xi_not_in_support
      exact hc ⟨ξ, hξ, xi_not_in_support⟩
    have h1 := hQ ξ hξ
    rw [h_log_height_nonneg_2, map_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    rw [Set.Finite.mem_toFinset] at hx
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hx0
    rcases hx0 with hx0 | hx0
    · exact pow_ne_zero a hξ hx0
    · exact xi_not_in_support ⟨x, ⟨hx.1, hx0⟩, hx.2⟩
  · have hξ := hU.1.2.1 x hx
    rw [hQ _ hξ]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hx, rfl⟩) ?_
    rw [hx0, mul_zero, sub_zero]

private lemma nonvanishing_transfer_between_domains (l : entropy_admissibility) {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hU : U.connected_branch_chart)
    (hUV : U.graded_automorphism V J) {h : X → ℂ} (hh : U.polynomial_growth_holomorphic h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ V.Ω, h x ≠ 0 := by
  obtain ⟨-, ⟨v, frame_derivative_formula⟩, ⟨g, hg, h_extra_bound_11, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, fiber_product_construction, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (fiber_product_construction hU.2.isPreconnected h hh.1 h0).1
  rw [h_extra_bound_11] at frame_derivative_formula ⊢
  obtain ⟨W, h_is_open_w, h_t_prop⟩ := continuousOn_iff'.1 (hcont g hg.1) {0}ᶜ isOpen_compl_singleton
  have h_t_sub : v ∈ W ∩ U.Ω := by
    rw [← h_t_prop]
    exact ⟨frame_derivative_formula.2, frame_derivative_formula.1⟩
  obtain ⟨x, hxW, hxU, hx⟩ := mem_closure_iff.1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat frame_derivative_formula.1) W h_is_open_w h_t_sub.1
  have hxg : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := by
    rw [h_t_prop]
    exact ⟨hxW, hxU⟩
  exact ⟨x, ⟨hxU, hxg.1⟩, hx⟩

private lemma generic_line_finite_roots (l : entropy_admissibility) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ L in integer_real_part_set n, {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}.Finite := by
  let E : structure_with_polynomial_data (lifting_data_valuation_ring_axioms (n + 1)) (n + 1) := ⟨∅, id, Q⟩
  have hE : E.valid_branch_chart := ⟨hQ, fun x hx => hx.elim, IsCoveringMapOn.of_isEmpty _ _,
    fun ξ => Set.finite_empty.subset inter_subset_left⟩
  filter_upwards [(l.line n).2.2.2.2.2 _ E hE] with L hL
  refine (nonzero_univariate_poly_finite_roots hL.1.1).subset fun t ht => ?_
  show MvPolynomial.eval (fun _ => t) (MvPolynomial.aeval
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q) = 0
  have key := MvPolynomial.aeval_bind₁ (fun _ : Fin 1 => t)
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q
  rw [← MvPolynomial.aeval_eq_bind₁] at key
  erw [key]
  show MvPolynomial.eval (fun i => (MvPolynomial.aeval (fun _ : Fin 1 => t))
    (MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0)) Q = 0
  have ht' : MvPolynomial.eval (L.1 + t • L.2) Q = 0 := ht
  convert ht' using 3
  funext i
  simp [mul_comm]

theorem prop_d_main_implication : prop_d_hypothesis_chain := by
  intro l c E height_of_nat_inv_le_two al derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden n X _ A U V J κ θ hU hκ hθ h_diff_det_hyp top_val_eq hUV η hη
  have hUs : U.valid_branch_chart := hU.1
  have hVs : V.valid_branch_chart := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, sym_implies, -⟩ := hUV.2.2.1
    rw [sym_implies]
    exact fun x hx => hx.1
  have holomorphic_growth : V.polynomial_growth_holomorphic J := hUV.2.2.2.2.1
  have j_squared_eq_neg_one : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨hV, -, left_kernel_prop, hcov⟩ := l.change (n + 1) X U V J hU hUV
  have hUp : ∀ i, U.polynomial_growth_holomorphic fun x => U.p x i := fun i => by
    simpa using (l.weakly_differentiable_of_norm_bounded (n + 1) X U hUs).1 (MvPolynomial.X i)
  obtain ⟨m, hm, card_lower_bound⟩ : ∃ m : ℝ, 0 < m ∧ 2 * V.limit_valuation θ / m ≤ η := by
    refine ⟨2 * |V.limit_valuation θ| / η + 1, add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos, ?_⟩
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos)]
    have h1 : 2 * |V.limit_valuation θ| / η * η = 2 * |V.limit_valuation θ| := div_mul_cancel₀ _ hη.ne'
    nlinarith [le_abs_self (V.limit_valuation θ)]
  obtain ⟨h, h_coverage, height_bound_with_discriminant_height_and_lattice_definitions, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_diff_det_hyp
  obtain ⟨Q, h_log_height_nonneg_2, hQ⟩ := analytic_function_poly_annihilator l hV (hUV.2.2.2.1 h h_coverage)
    (nonvanishing_transfer_between_domains l hU hUV h_coverage height_bound_with_discriminant_height_and_lattice_definitions)
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2 m] with j hj
  obtain ⟨-, h_frobenius_eval, -⟩ := height_of_nat_inv_le_two X A j
  set π := A.proj j
  set e := (A.N j).index
  have hπ : U.degree_d_covering π e := h_frobenius_eval (n + 1) U
  obtain ⟨h_covering_9, -, cov_bound, -, -⟩ := hcov (A.finite_intermediate_fields j) π e hπ
  obtain ⟨cover_witness, -, -, h_cover_result_5, h_cover_property, -, -, -, -, -⟩ := l.cover (n + 1) X (A.finite_intermediate_fields j) U π e hUs hπ
  obtain ⟨hWs, -, -, h_cover_result_3, -, -, -, -, -, -⟩ := l.cover (n + 1) X (A.finite_intermediate_fields j) V π e hVs h_covering_9
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  have monic_poly_prop : ∀ φ, U.is_difference_of_basis_elements φ → (V.pull π).is_difference_of_basis_elements (φ ∘ π) := by
    intro φ hφ
    obtain ⟨B, B', hB, hB', obtain_from_phi⟩ := hφ
    refine ⟨B ∘ π, B' ∘ π, bounded_on_subdomain hWU cov_bound (h_cover_property B hB),
      bounded_on_subdomain hWU cov_bound (h_cover_property B' hB'), ?_⟩
    rw [obtain_from_phi]
    rfl
  have h_pull_is_diff_2 : (V.pull π).is_difference_of_basis_elements (κ ∘ π) := monic_poly_prop κ hκ
  have h_tsupport_subset_3 : (V.pull π).is_difference_of_basis_elements (θ ∘ π) := monic_poly_prop θ hθ
  have anti_commute : (V.pull π).admissible_data_condition_linear_recurrence_and_polynomial_bounds fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    log_norm_sq_is_plurisubharmonic (h_cover_result_3 J holomorphic_growth) fun z hz => j_squared_eq_neg_one _ hz
  have has_good_limit_5 : (V.pull π).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m := by
    have h1 := implies_valuation_dimension_and_covering_bounds (quasi_psh_difference l hWs h_pull_is_diff_2 (psh_implies_quasi_psh l hWs anti_commute))
    have h2 := Submodule.smul_mem _ (1 / m) (implies_valuation_dimension_and_covering_bounds h_tsupport_subset_3)
    have heq : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) =
        (κ ∘ π - fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) - (1 / m) • (θ ∘ π) := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have h_continuous_7 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) (V.pull π).Ω :=
    ((l.weakly_differentiable_of_norm_bounded (n + 1) _ (V.pull π) hWs).2.2.2.2.2.2.2.2 _ has_good_limit_5).1
  have finite_integral_bound := pullback_finite_integral_bound l hU hUV hπ (top_val_eq (1 / m) (one_div_pos.2 hm))
    (θ' := fun z => θ (π z) / m) (fun z _ => (one_div_mul_eq_div m (θ (π z))).le) h_continuous_7
  have hv_mem : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation κ := left_kernel_prop κ (implies_valuation_dimension_and_covering_bounds hκ)
  have h_kernel_nonzero_5 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation θ := left_kernel_prop θ (implies_valuation_dimension_and_covering_bounds hθ)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 _ (V.pull π) hWs,
    ((E.h_weight_limit n X V hVs).1 κ hv_mem).1, ((E.h_weight_limit n X V hVs).1 θ h_kernel_nonzero_5).1,
    c.cond_implication_g_2 n _ (V.pull π) _ hWs h_continuous_7 finite_integral_bound, generic_line_finite_roots l h_log_height_nonneg_2]
    with L h_lv_zero three_div_sqrt_t moller_char_formula h_log_bound_29 h_extend_scalars_2 finrank_mul_eq
  obtain ⟨h_obtained_17, h_second_component_20, -, -, -, h_32, -, -⟩ := h_lv_zero
  obtain ⟨hCs, -, -, h_cs_bound, h_sqrt_bound_3, -, -, -⟩ := three_div_sqrt_t
  have hC : (V.pull π).line_chart L = (V.line_chart L).pull π := rfl
  have covering_structure : (V.line_chart L).degree_d_covering π e := ⟨fun x hx => h_covering_9.1 x hx.1, fun x hx => h_covering_9.2 x hx.1⟩
  obtain ⟨-, h_homomorphism_result, -, -, -, h_cover_4, -, -, -, -⟩ := l.cover 1 X _ (V.line_chart L) π e h_obtained_17 covering_structure
  obtain ⟨-, -, -, -, h_degree_bound_22⟩ := l.degree X (V.line_chart L) h_obtained_17
  obtain ⟨-, degree_property_2, h_degree_4, -, h_degree_result_2⟩ := l.degree _ ((V.pull π).line_chart L) hCs
  obtain ⟨-, -, -, -, -, -, h_diff_witness, -, -⟩ := l.weakly_differentiable_of_norm_bounded 1 _ ((V.pull π).line_chart L) hCs
  set C := (V.pull π).line_chart L
  have eval2_hom_comp : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (κ ∘ π) := by rw [hC]; exact h_cover_4 κ (h_32 κ hv_mem)
  have h_card_bound_40 : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (θ ∘ π) := by rw [hC]; exact h_cover_4 θ (h_32 θ h_kernel_nonzero_5)
  have hJC : C.admissible_data_condition_linear_recurrence_and_polynomial_bounds fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_sqrt_bound_3 _ anti_commute
  have h_is_diff_basis : C.is_difference_of_basis_elements fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    quasi_psh_sum l hCs (quasi_psh_difference l hCs (quasi_psh_transfer_between_domains h_sqrt_bound_3 h_pull_is_diff_2)
      (psh_implies_quasi_psh l hCs hJC)) (psh_implies_quasi_psh l hCs (psh_scalar_multiple l hCs h_diff_witness n))
  have adjoin_finite_rank_eq : C.frame_degree (κ ∘ π) = e * V.limit_valuation κ := by
    rw [hC, (h_degree_bound_22 κ (h_32 κ hv_mem)).2.2.2 _ π e covering_structure, moller_char_formula]
  have h_theta_prop_4 : C.frame_degree (θ ∘ π) = e * V.limit_valuation θ := by
    rw [hC, (h_degree_bound_22 θ (h_32 θ h_kernel_nonzero_5)).2.2.2 _ π e covering_structure, h_log_bound_29]
  have h_degree_bound_56 : C.frame_degree (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    h_degree_4 (J ∘ π) (h_cs_bound _ (h_cover_result_3 J holomorphic_growth)) fun z hz => j_squared_eq_neg_one _ hz.1
  have h_seventh_component : C.frame_degree C.α = e * V.degree_2 := by
    rw [degree_property_2, hC, h_homomorphism_result, h_second_component_20]
    push_cast
    ring
  have hJt : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := implies_valuation_dimension_and_covering_bounds (psh_implies_quasi_psh l hCs hJC)
  have hαt : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((n : ℝ) • C.α) :=
    implies_valuation_dimension_and_covering_bounds (psh_implies_quasi_psh l hCs (psh_scalar_multiple l hCs h_diff_witness n))
  have h_adjoin_rank : C.frame_degree (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.limit_valuation κ + e * n * V.degree_2 := by
    have h1 := ((h_degree_result_2 _ (Submodule.sub_mem _ eval2_hom_comp hJt)).2.2.1 _ hJt).1
    have h2 := ((h_degree_result_2 _ (Submodule.sub_mem _ eval2_hom_comp hJt)).2.2.1 _ hαt).1
    have h3 := (h_degree_result_2 _ (implies_valuation_dimension_and_covering_bounds (psh_implies_quasi_psh l hCs h_diff_witness))).2.1 n
    rw [sub_add_cancel, adjoin_finite_rank_eq, h_degree_bound_56] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, h_seventh_component]
    linarith
  have h_intro_b : ∀ σ a, C.power_series_interpolation_condition σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) → log_growth_condition_height_bound_conjectures_3 σ (θ ∘ π) a →
      a = 0 ∨ a ≤ -m := by
    intro σ a hσ h_is_pull_family_4 sigma_a_def
    have phi_u : (U.pull π).power_series_interpolation_condition σ := by
      refine ⟨hσ.1.mono fun s hs => ⟨hs.1, hWU hs.2.1⟩, fun i => ?_⟩
      have h_poly_growth_9 : C.polynomial_growth_holomorphic fun z => U.p (π z) i := h_cs_bound _ (cov_bound _ (h_cover_result_5 _ (hUp i)))
      exact ((al 1 _ C hCs).1 σ hσ).1 _ h_poly_growth_9
    refine hj σ a phi_u ?_ sigma_a_def
    by_contra hc
    rw [Filter.not_frequently] at hc
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        C.p (σ s) 0 ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0} := by
      filter_upwards [hc, hσ.1] with s hs hs'
      have hz := hs'.2
      have h0 := hQ (π (σ s)) hz.1 (not_not.1 hs)
      have hp : V.p (π (σ s)) = L.1 + C.p (σ s) 0 • L.2 := hz.2
      rw [hp] at h0
      exact h0
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        ∀ t ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}, C.p (σ s) 0 ≠ t :=
      (Filter.eventually_all_finite finrank_mul_eq).2 fun t _ =>
        (h_is_pull_family_4 fun _ => t).mono fun s hs ht => hs (funext fun _ => ht)
    obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := (h1.and h2).exists
    exact pfaffian_as_determinant_of_submatrix _ hs1 rfl
  have top_val_exp_bound_2 : C.top_val (fun x => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) x - (θ ∘ π) x / m))) < ⊤ := by
    convert h_extend_scalars_2 using 4 with z
    simp only [Function.comp_apply]
    ring_nf
  have hadj := derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden _ C _ (θ ∘ π) m hCs h_is_diff_basis h_card_bound_40 hm h_intro_b top_val_exp_bound_2
  rw [h_adjoin_rank, h_theta_prop_4] at hadj
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have v_le_bound_expr : (e : ℝ) * (2 * V.limit_valuation θ / m) ≤ e * η := mul_le_mul_of_nonneg_left card_lower_bound he
  have hsplit : 2 * (e * V.limit_valuation θ) / m = (e : ℝ) * (2 * V.limit_valuation θ / m) := by ring
  rw [hsplit] at hadj
  nlinarith

end bounded_height_framework.height_bound_conjectures_2.Core
