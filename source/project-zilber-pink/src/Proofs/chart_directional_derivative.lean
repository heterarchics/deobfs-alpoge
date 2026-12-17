import Mathlib
import Proofs.graded_analytic_functions
import Proofs.bordered_matrix_killing_form
import Proofs.lie_algebra_ad_stability
import Proofs.lie_algebra_complexification
import Proofs.pp_radical_adjoint_eigenvalues
import Proofs.noetherian_analytic_equiv

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open Matrix MvPolynomial Filter Topology

section section_start_38
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem inv_fun_on_chart_compatibility (ch : group_action_analytic_solution.chart_data_structure D) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {w : Fin ch.N → ℂ} {s : ℂ} (h : ch.cd y + s • w ∈ ch.Ω) :
    Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) = ch.pt (ch.cd y + s • w) := by
  have e : D.co D.y₀ y + s • (ch.B *ᵥ w) = D.co D.y₀ (ch.pt (ch.cd y + s • w)) := by
    rw [group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul ch h, mulVec_add, mulVec_smul, (ch.bij.2 y hy).2.2]
  have hx := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) ⟨_, (ch.bij.1 _ h).1, e.symm⟩
  set x := Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) with h_x_def
  have h1 : ch.B *ᵥ ch.cd x = ch.B *ᵥ (ch.cd y + s • w) := by
    rw [(ch.bij.2 x hx.1).2.2, hx.2, e, group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul ch h]
  have h2 := ch.op.2.2.2.1 h1
  rw [← (ch.bij.2 x hx.1).2.1, h2]

theorem directional_derivative_via_chart_analytic_functions_and_graded_rings (ch : group_action_analytic_solution.chart_data_structure D) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) (f : vec_2 D.n ℝ → ℂ) :
    W.prime_span_is_prime D (ch.B *ᵥ w) f y = deriv (fun s : ℂ => f (ch.pt (ch.cd y + s • w))) 0 := by
  unfold W.prime_span_is_prime
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun s : ℂ => ch.cd y + s • w) 0 := by fun_prop
  have h0 : ch.Ω ∈ 𝓝 ((fun s : ℂ => ch.cd y + s • w) 0) := by
    simpa using ch.op.1.mem_nhds (ch.bij.2 y hy).1
  filter_upwards [hc.preimage_mem_nhds h0] with s hs
  rw [inv_fun_on_chart_compatibility ch hy hs]

theorem deriv_eq_fderiv {N : ℕ} {F : (Fin N → ℂ) → ℂ} {u : Fin N → ℂ} (hF : DifferentiableAt ℂ F u) (w : Fin N → ℂ) :
    deriv (fun s : ℂ => F (u + s • w)) 0 = fderiv ℂ F u w := by
  have hl : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF' : HasFDerivAt F (fderiv ℂ F u) ((fun s : ℂ => u + s • w) 0) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).deriv

theorem chart_directional_derivative_equals_fderiv (ch : group_action_analytic_solution.chart_data_structure D) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) {f : vec_2 D.n ℝ → ℂ}
    (hf : DifferentiableAt ℂ (fun v => f (ch.pt v)) (ch.cd y)) :
    W.prime_span_is_prime D (ch.B *ᵥ w) f y = fderiv ℂ (fun v => f (ch.pt v)) (ch.cd y) w := by
  rw [directional_derivative_via_chart_analytic_functions_and_graded_rings ch hy]; exact deriv_eq_fderiv hf w

theorem lift_basis_to_chart_coordinates (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {β : Fin (W.derivation_as_end D) → vec_2 D.n ℂ} (hβ : W.cartan_matrix_condition D β) :
    ∃ ω : Fin (W.derivation_as_end D) → Fin ch.N → ℂ, ∀ a, ch.B *ᵥ ω a = β a :=
  ⟨fun a => (group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image ch hc ce (β a)).choose, fun a => (group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image ch hc ce (β a)).choose_spec.trans (hβ.2 a)⟩

theorem directional_derivative_product_rule_analytic_functions_and_graded_rings (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses) {β : Fin (W.derivation_as_end D) → vec_2 D.n ℂ}
    (hβ : W.cartan_matrix_condition D β) (a : Fin (W.derivation_as_end D)) (f g : vec_2 D.n ℝ → ℂ) (κ : ℂ) (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) :
    D.smooth_decay_condition (W.prime_span_is_prime D (β a) f) ∧ ∀ y ∈ D.X, W.prime_span_is_prime D (β a) (f * g) y = f y * W.prime_span_is_prime D (β a) g y + g y * W.prime_span_is_prime D (β a) f y ∧
      ∀ u, Set.EqOn u (κ • f + g) D.X → W.prime_span_is_prime D (β a) u y = κ * W.prime_span_is_prime D (β a) f y + W.prime_span_is_prime D (β a) g y := by
  obtain ⟨ω, hω⟩ := lift_basis_to_chart_coordinates ch hc ce hβ
  have ratio_sequence := (group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque f).1 hf
  have component_x := (group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque g).1 hg
  rw [← hω a]
  refine ⟨(group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque _).2 ?_, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · have e : Set.EqOn (fun v => fderiv ℂ (fun v => f (ch.pt v)) v (ω a))
        (fun v => W.prime_span_is_prime D (ch.B *ᵥ ω a) f (ch.pt v)) ch.Ω := fun v boolean_component_weight => by
      have hv' := ch.bij.1 v boolean_component_weight
      dsimp only
      rw [chart_directional_derivative_equals_fderiv ch hv'.1 (ω a) (by rw [hv'.2]; exact (ratio_sequence v boolean_component_weight).differentiableAt), hv'.2]
    exact (analyticOnNhd_congr ch.op.1 e).1
      (fun v m => ((ContinuousLinearMap.apply ℂ ℂ (ω a)).analyticAt _).comp (ratio_sequence.fderiv v m))
  · have hfy := ratio_sequence _ (ch.bij.2 y hy).1
    have hgy := component_x _ (ch.bij.2 y hy).1
    rw [chart_directional_derivative_equals_fderiv ch hy _ (f := f * g) (hfy.mul hgy).differentiableAt, chart_directional_derivative_equals_fderiv ch hy _ hgy.differentiableAt,
      chart_directional_derivative_equals_fderiv ch hy _ hfy.differentiableAt,
      show (fun v => (f * g) (ch.pt v)) = (fun v => f (ch.pt v)) * (fun v => g (ch.pt v)) from rfl,
      (hfy.differentiableAt.hasFDerivAt.mul hgy.differentiableAt.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, (ch.bij.2 y hy).2.1]
  · have hfy := ratio_sequence _ (ch.bij.2 y hy).1
    have hgy := component_x _ (ch.bij.2 y hy).1
    have hU : (fun v => u (ch.pt v)) =ᶠ[𝓝 (ch.cd y)] fun v => κ * f (ch.pt v) + g (ch.pt v) := by
      filter_upwards [ch.op.1.mem_nhds (ch.bij.2 y hy).1] with v boolean_component_weight
      rw [hu (ch.bij.1 v boolean_component_weight).1]; rfl
    have hd := (hfy.differentiableAt.hasFDerivAt.const_mul κ).add hgy.differentiableAt.hasFDerivAt
    have hU' := hd.congr_of_eventuallyEq hU
    rw [chart_directional_derivative_equals_fderiv ch hy _ (f := u) hU'.differentiableAt, hU'.fderiv, chart_directional_derivative_equals_fderiv ch hy _ hfy.differentiableAt,
      chart_directional_derivative_equals_fderiv ch hy _ hgy.differentiableAt]
    simp [smul_eq_mul]

theorem ad_eigenvector_rotation {ξ : vec_2 D.n ℂ} (h : D.embed_right_real D.y₀ *ᵥ ξ = -Complex.I • ξ) :
    ad D.L ℝ D.y₀ *ᵥ group_action_analytic_solution.polynomial_data_structure.re_part_linear_map D.n ξ = group_action_analytic_solution.polynomial_data_structure.image_sublattice D.n ξ ∧ ad D.L ℝ D.y₀ *ᵥ group_action_analytic_solution.polynomial_data_structure.image_sublattice D.n ξ = -group_action_analytic_solution.polynomial_data_structure.re_part_linear_map D.n ξ := by
  have e := group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag ξ
  set a := group_action_analytic_solution.polynomial_data_structure.re_part_linear_map D.n ξ
  set b := group_action_analytic_solution.polynomial_data_structure.image_sublattice D.n ξ
  have h1 : D.embed_right_real D.y₀ *ᵥ ξ = unit_conjugate (ad D.L ℝ D.y₀ *ᵥ a) + Complex.I • unit_conjugate (ad D.L ℝ D.y₀ *ᵥ b) := by
    conv_lhs => rw [e]
    rw [mulVec_add, mulVec_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded, group_action_analytic_solution.polynomial_data_structure.ad_complex_action_on_embedded]
  have h2 : -Complex.I • ξ = unit_conjugate b + Complex.I • unit_conjugate (-a) := by
    conv_lhs => rw [e]
    ext j
    simp only [unit_conjugate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(b j : ℂ)) * Complex.I_mul_I
  rw [h, h2] at h1
  have r1 := congrArg (group_action_analytic_solution.polynomial_data_structure.re_part_linear_map D.n) h1
  have r2 := congrArg (group_action_analytic_solution.polynomial_data_structure.image_sublattice D.n) h1
  rw [group_action_analytic_solution.polynomial_data_structure.re_part_of_embedded, group_action_analytic_solution.polynomial_data_structure.re_part_of_embedded] at r1
  rw [group_action_analytic_solution.polynomial_data_structure.im_part_of_embedded, group_action_analytic_solution.polynomial_data_structure.im_part_of_embedded] at r2
  exact ⟨r1.symm, by rw [← r2]⟩

theorem chart_dim_le_adjoint_rank (ch : group_action_analytic_solution.chart_data_structure D) : 2 * ch.N ≤ (ad D.L ℝ D.y₀).rank := by
  let φ : (Fin ch.N → ℂ) →ₗ[ℝ] vec_2 D.n ℝ := group_action_analytic_solution.polynomial_data_structure.re_part_linear_map D.n ∘ₗ (ch.B.mulVecLin.restrictScalars ℝ)
  have hφ : ∀ u, φ u = group_action_analytic_solution.polynomial_data_structure.re_part_linear_map D.n (ch.B *ᵥ u) := fun u => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    obtain ⟨h1, -⟩ := ad_eigenvector_rotation (group_action_analytic_solution.bordered_matrix_and_killing_form.mulvec_KB_eq_neg_I_smul ch u)
    rw [hu, mulVec_zero] at h1
    have e := group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag (ch.B *ᵥ u)
    rw [hu, ← h1] at e
    apply ch.op.2.2.2.1
    rw [e, mulVec_zero]
    ext j; simp [unit_conjugate]
  have hle : LinearMap.range φ ≤ LinearMap.range (ad D.L ℝ D.y₀).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2⟩ := ad_eigenvector_rotation (group_action_analytic_solution.bordered_matrix_and_killing_form.mulvec_KB_eq_neg_I_smul ch u)
    exact ⟨-group_action_analytic_solution.polynomial_data_structure.image_sublattice D.n (ch.B *ᵥ u), by rw [Matrix.mulVecLin_apply, mulVec_neg, h2, neg_neg]; rfl⟩
  have := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact this

theorem lifted_basis_is_independent (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {β : Fin (W.derivation_as_end D) → vec_2 D.n ℂ} (hβ : W.cartan_matrix_condition D β)
    {ω : Fin (W.derivation_as_end D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) : LinearIndependent ℂ ω ∧ W.derivation_as_end D = ch.N := by
  have li : LinearIndependent ℂ ω := by
    refine LinearIndependent.of_comp ch.B.mulVecLin ?_
    have : ch.B.mulVecLin ∘ ω = β := funext fun a => hω a
    rw [this]; exact hβ.1
  refine ⟨li, le_antisymm ?_ ?_⟩
  · simpa using li.fintype_card_le_finrank
  · have := chart_dim_le_adjoint_rank ch
    change ch.N ≤ (ad D.L ℝ D.y₀).rank / 2
    omega

theorem matrix_determinant_scaling_identity {m N : ℕ} (x x' t : Fin (m + 1) → ℂ) (l l' : Fin (m + 1) → (Fin N → ℂ) →L[ℂ] ℂ)
    (ω : Fin m → Fin N → ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (μ : (Fin N → ℂ) →L[ℂ] ℂ)
    (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) (hx : ∀ r, x' r = t r * x r)
    (hl : ∀ r u, l' r (A u) = t r * (l r u + x r * μ u)) (hC : ∀ a, A (∑ b, C b a • ω b) = ω a) :
    (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (∏ r, t r) * (of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det * C.det := by
  have key : (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal t * ((of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        group_action_analytic_solution.bordered_matrix_and_killing_form.fromBlocks_2 1 (fun q => ∑ b, μ (ω b) * C b q) C) := by
    ext r j
    rw [diagonal_mul, mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) j
    · simp [group_action_analytic_solution.bordered_matrix_and_killing_form.fromBlocks_2, hx]
    · simp only [group_action_analytic_solution.bordered_matrix_and_killing_form.fromBlocks_2, of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← hC q, hl]
      simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [key, det_mul, det_mul, det_diagonal, group_action_analytic_solution.bordered_matrix_and_killing_form.det_border_extension, one_mul]
  ring

theorem lattice_hom_complex_map_cast (γ : gl_int D.n) : automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ = γ.1.map (Int.cast : ℤ → ℂ) := rfl

theorem lattice_char_analytic_in_chart (ch : group_action_analytic_solution.chart_data_structure D) (γ : gl_int D.n) {v : Fin ch.N → ℂ} (h : v ∈ ch.Ω) :
    AnalyticAt ℂ (fun v => D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v)) v := by
  have a : group_action_analytic_solution.analytic_matrix_valued_functions.matrix_entry_analytic_analytic_matrix_valued_functions ℂ (fun v => ad D.L ℂ (ch.B *ᵥ v)) v := .ad D.L (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations ch.B.mulVecLin v)
  refine (((((group_action_analytic_solution.analytic_matrix_valued_functions.matrix_entry_analytic_analytic_matrix_valued_functions.const (D.filter_add_step D.y₀ * automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ)).mul (((group_action_analytic_solution.analytic_matrix_valued_functions.matrix_entry_analytic_analytic_matrix_valued_functions.const 1).add a).add
    (a.e_is_idempotent.smul (2 : ℂ)⁻¹))).mul (.const (D.filter_add_step D.y₀))).add (.const (1 - D.filter_add_step D.y₀))).det.congr
      ((ch.op.1.eventually_mem h).mono fun x hx => ?_))
  beta_reduce
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul ch hx, data_bundle_almost_complex_lattice_automorphic.e2]

theorem complex_power_mul_identity {J : ℂ} (left_kernel_of_one_minus_eps : J ≠ 0) (m : ℕ) : (m : ℂ) * J ^ (m - 1) = J ^ m * ((m : ℂ) / J) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem fderiv_of_analytic_function_times_character_power (ch : group_action_analytic_solution.chart_data_structure D) {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ) {v : Fin ch.N → ℂ} (boolean_component_weight : v ∈ ch.Ω)
    {G : (Fin ch.N → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G ch.Ω) (m : ℕ)
    (measurable_g : ∀ u ∈ ch.Ω, G (ch.cd (multiplicative_action_instance γ (ch.pt u))) = D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt u) ^ m * G u) (u : Fin ch.N → ℂ) :
    fderiv ℂ G (ch.cd (multiplicative_action_instance γ (ch.pt v))) (fderiv ℂ (fun v => ch.cd (multiplicative_action_instance γ (ch.pt v))) v u) =
      D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v) ^ m * fderiv ℂ G v u +
        G v * ((m : ℂ) * D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v) ^ (m - 1)) * fderiv ℂ (fun v => D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v)) v u := by
  have m1 := (ch.bij.2 _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset g (ch.bij.1 v boolean_component_weight).1)).1
  have left_kernel_of_one_minus_eps := lattice_char_analytic_in_chart ch γ boolean_component_weight
  have e := (HasFDerivAt.comp (g := G) (f := fun v => ch.cd (multiplicative_action_instance γ (ch.pt v))) v
    (hG _ m1).differentiableAt.hasFDerivAt (ch.jet_implies γ g v boolean_component_weight).differentiableAt.hasFDerivAt).unique
      (((left_kernel_of_one_minus_eps.differentiableAt.hasFDerivAt.pow m).mul (hG v boolean_component_weight).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        ((ch.op.1.eventually_mem boolean_component_weight).mono fun x hx => measurable_g x hx))
  have := congrArg (· u) e
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  rw [this]; ring

theorem existence_of_determinant_matrix_for_chart_flow (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {β : Fin (W.derivation_as_end D) → vec_2 D.n ℂ} (hβ : W.cartan_matrix_condition D β)
    {ω : Fin (W.derivation_as_end D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ)
    {v : Fin ch.N → ℂ} (boolean_component_weight : v ∈ ch.Ω) :
    ∃ C : Matrix (Fin (W.derivation_as_end D)) (Fin (W.derivation_as_end D)) ℂ,
      (∀ a, fderiv ℂ (fun v => ch.cd (multiplicative_action_instance γ (ch.pt v))) v (∑ b, C b a • ω b) = ω a) ∧
        C.det = D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v) := by
  obtain ⟨li, hN⟩ := lifted_basis_is_independent ch hc ce hβ hω
  let linear_combination_map : (Fin (W.derivation_as_end D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective linear_combination_map := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj
  let e : (Fin (W.derivation_as_end D) → ℂ) ≃ₗ[ℂ] (Fin ch.N → ℂ) := LinearEquiv.ofBijective linear_combination_map ⟨inj, surj⟩
  have he : ∀ u, e u = ∑ b, u b • ω b := fun u => by
    show Fintype.linearCombination ℂ ω u = _
    rw [Fintype.linearCombination_apply]
  set A := fderiv ℂ (fun v => ch.cd (multiplicative_action_instance γ (ch.pt v))) v with hA
  have j := group_action_analytic_solution.bordered_matrix_and_killing_form.twisted_discriminant ch hc ce boolean_component_weight g
  rw [LinearMap.det_toMatrix'] at j
  have hd : LinearMap.det (A : (Fin ch.N → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ)) ≠ 0 := right_ne_zero_of_mul_eq_one j
  let bounded_prime_existence := LinearMap.equivOfDetNeZero _ hd
  have submatrix_from_rows : ∀ z, A z = bounded_prime_existence z := fun z => rfl
  let compatible_subring_structure : (Fin (W.derivation_as_end D) → ℂ) →ₗ[ℂ] (Fin (W.derivation_as_end D) → ℂ) :=
    (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (bounded_prime_existence.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (e : (Fin (W.derivation_as_end D) → ℂ) →ₗ[ℂ] _)
  refine ⟨LinearMap.toMatrix' compatible_subring_structure, fun a => ?_, ?_⟩
  · have h0 : e (Pi.single a 1) = ω a := by
      rw [he]; simp [Pi.single_apply]
    have h1 := he (compatible_subring_structure (Pi.single a 1))
    simp only [LinearMap.toMatrix'_apply]
    rw [← h1, submatrix_from_rows]
    simp [compatible_subring_structure, h0]
  · have h_span_ideal : compatible_subring_structure = (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (bounded_prime_existence.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ
        (e.symm.symm : (Fin (W.derivation_as_end D) → ℂ) →ₗ[ℂ] _) := by rw [LinearEquiv.symm_symm]
    rw [LinearMap.det_toMatrix', h_span_ideal, LinearMap.det_conj, LinearEquiv.det_coe_symm]
    exact (eq_inv_of_mul_eq_one_left j).symm

theorem integrability_preservation_under_directional_derivatives (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (fr : Lie.analytic_torsor_property) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses)
    {β : Fin (W.derivation_as_end D) → vec_2 D.n ℂ} (hβ : W.cartan_matrix_condition D β) (Γ : Subgroup (gl_int D.n)) (hΓ : Γ ≤ D.tag_of 3) (w k : ℕ)
    (s : vec_2 D.n ℝ → Fin (W.derivation_as_end D + 1) → ℂ) (f : vec_2 D.n ℝ → ℂ) (i : Fin (W.derivation_as_end D + 1))
    (hs : ∀ j, lie_adjugation_intertwining.modular_form_transforms D Γ w (s · j)) (hf : lie_adjugation_intertwining.modular_form_transforms D Γ (w * k) f) :
    lie_adjugation_intertwining.modular_form_transforms D Γ (w * (k + W.derivation_as_end D) + 1) (fun y => ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.prime_span_is_prime D (β a) (s · j) y :
      Fin (W.derivation_as_end D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.prime_span_is_prime D (β a) f y)).det) := by
  obtain ⟨ω, hω⟩ := lift_basis_to_chart_coordinates ch hc ce hβ
  let G : Fin (W.derivation_as_end D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then f (ch.pt u) else s (ch.pt u) r
  let X : Fin (W.derivation_as_end D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then (k : ℂ) * G r u else G r u
  have coeff_zero_ne : G i = fun u => f (ch.pt u) := funext fun u => if_pos rfl
  have h_extra_48 : ∀ r, r ≠ i → G r = fun u => s (ch.pt u) r := fun r h => funext fun u => if_neg h
  have analytic_at_g : ∀ r, AnalyticOnNhd ℂ (G r) ch.Ω := fun r => by
    by_cases h : r = i
    · subst h; rw [coeff_zero_ne]; exact (group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque _).1 hf.1.1
    · rw [h_extra_48 r h]; exact (group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque (s · r)).1 (hs r).1.1
  have h_matrix_def : ∀ y ∈ D.X, ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.prime_span_is_prime D (β a) (s · j) y :
      Fin (W.derivation_as_end D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.prime_span_is_prime D (β a) f y)).det =
      (of fun r => Fin.cons (X r (ch.cd y)) fun a => fderiv ℂ (G r) (ch.cd y) (ω a) :
        Matrix (Fin (W.derivation_as_end D + 1)) (Fin (W.derivation_as_end D + 1)) ℂ).det := by
    intro y hy
    have h_smul_eq := (ch.bij.2 y hy).1
    congr 1
    ext r l
    rw [updateRow_apply]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, coeff_zero_ne, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, chart_directional_derivative_equals_fderiv ch hy _ (f := f) ((analytic_at_g r _ h_smul_eq).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun coeff_zero_ne u).symm)), coeff_zero_ne]
    · rw [if_neg h]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, h_extra_48 r h, h, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, chart_directional_derivative_equals_fderiv ch hy _ (f := (s · r)) ((analytic_at_g r _ h_smul_eq).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun (h_extra_48 r h) u).symm)), h_extra_48 r h]
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · obtain ⟨𝓗, h1, h2, -, -⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.ring_hom_agreement_mod_J hc ce fr differentiable_implies_analytic_opaque D ch
    have m : ∀ r, G r ∈ 𝓗 := fun r => by
      refine (h1 _).2 ?_
      by_cases h : r = i
      · subst h; rw [coeff_zero_ne]
        exact group_action_analytic_solution.bordered_matrix_and_killing_form.membership_preserved_on_X hf.1 fun y hy => congrArg f (ch.bij.2 y hy).2.1
      · rw [h_extra_48 r h]
        exact group_action_analytic_solution.bordered_matrix_and_killing_form.membership_preserved_on_X (hs r).1 fun y hy => congrArg (s · r) (ch.bij.2 y hy).2.1
    let add_hom_def : Matrix (Fin (W.derivation_as_end D + 1)) (Fin (W.derivation_as_end D + 1)) 𝓗 := of fun r =>
      Fin.cons (if r = i then (k : 𝓗) * ⟨G r, m r⟩ else ⟨G r, m r⟩) fun a => ⟨fun u => fderiv ℂ (G r) u (ω a), h2 _ (m r) (ω a)⟩
    refine group_action_analytic_solution.bordered_matrix_and_killing_form.membership_preserved_on_X ((h1 _).1 add_hom_def.det.2) fun y hy => ?_
    rw [h_matrix_def y hy]
    refine Eq.trans (congrArg det (Matrix.ext fun r l => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (ch.cd y)).comp 𝓗.val.toRingHom) add_hom_def).symm
    refine Fin.cases ?_ (fun a => rfl) l
    by_cases h : r = i
    · simp [add_hom_def, X, h]
    · simp [add_hom_def, X, h]
  · have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (hΓ hγ)
    obtain ⟨v, boolean_component_weight, rfl⟩ : ∃ v ∈ ch.Ω, ch.pt v = y := ⟨_, (ch.bij.2 y hy).1, (ch.bij.2 y hy).2.1⟩
    have hy' := (ch.bij.1 v boolean_component_weight).1
    have m1 := group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset g hy'
    have j_squared_eq_neg_one : D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v) ≠ 0 := left_ne_zero_of_mul_eq_one (group_action_analytic_solution.bordered_matrix_and_killing_form.twisted_discriminant ch hc ce boolean_component_weight g)
    obtain ⟨C, hC, h_finrank_bound_5⟩ := existence_of_determinant_matrix_for_chart_flow ch hc ce hβ hω g boolean_component_weight
    have existence_special_eigenvector : ∀ u ∈ ch.Ω, ch.pt (ch.cd (multiplicative_action_instance γ (ch.pt u))) = multiplicative_action_instance γ (ch.pt u) := fun u hu =>
      (ch.bij.2 _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset g (ch.bij.1 u hu).1)).2.1
    beta_reduce
    rw [h_matrix_def _ m1, h_matrix_def _ hy', (ch.bij.1 v boolean_component_weight).2, ← lattice_hom_complex_map_cast]
    rw [matrix_determinant_scaling_identity (x := fun r => X r v) (x' := fun r => X r (ch.cd (multiplicative_action_instance γ (ch.pt v))))
      (t := fun r => if r = i then D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v) ^ (w * k) else D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v) ^ w)
      (l := fun r => fderiv ℂ (G r) v) (l' := fun r => fderiv ℂ (G r) (ch.cd (multiplicative_action_instance γ (ch.pt v)))) (ω := ω) (C := C)
      (μ := ((w : ℂ) / D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v)) • fderiv ℂ (fun v => D.twisted_determinant (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R ℂ γ) (ch.pt v)) v)
      (A := fderiv ℂ (fun v => ch.cd (multiplicative_action_instance γ (ch.pt v))) v) ?_ ?_ hC, h_finrank_bound_5, Fin.prod_univ_succAbove _ i]
    · simp only [if_pos, Fin.succAbove_ne, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro r
      by_cases h : r = i
      · subst h; simp only [X, G, if_pos, existence_special_eigenvector v boolean_component_weight, hf.2 γ hγ _ hy', ← lattice_hom_complex_map_cast]; ring
      · simp only [X, G, if_neg h, existence_special_eigenvector v boolean_component_weight, (hs r).2 γ hγ _ hy', ← lattice_hom_complex_map_cast]
    · intro r u
      by_cases h : r = i
      · subst h
        have e := fderiv_of_analytic_function_times_character_power ch g boolean_component_weight (analytic_at_g r) (w * k) (fun u hu => by
          rw [coeff_zero_ne]; simp only [existence_special_eigenvector u hu, hf.2 γ hγ _ (ch.bij.1 u hu).1, ← lattice_hom_complex_map_cast]) u
        simp only [if_pos]
        rw [e, complex_power_mul_identity j_squared_eq_neg_one, coeff_zero_ne]
        simp only [X, if_pos, coeff_zero_ne, _root_.smul_apply, smul_eq_mul, Nat.cast_mul]
        field_simp
        try ring
      · have e := fderiv_of_analytic_function_times_character_power ch g boolean_component_weight (analytic_at_g r) w (fun u hu => by
          rw [h_extra_48 r h]; simp only [existence_special_eigenvector u hu, (hs r).2 γ hγ _ (ch.bij.1 u hu).1, ← lattice_hom_complex_map_cast]) u
        simp only [if_neg h]
        rw [e, complex_power_mul_identity j_squared_eq_neg_one]
        simp only [X, if_neg h, _root_.smul_apply, smul_eq_mul]
        field_simp
        try ring

end section_start_38

theorem main_result_with_hypotheses_analytic_functions_and_graded_rings (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses) (fr : Lie.analytic_torsor_property) : derivative_properties := by
  intro D β hβ
  obtain ⟨ch⟩ := group_action_analytic_solution.analytic_matrix_valued_functions.ex hc ce differentiable_implies_analytic_opaque D
  exact ⟨fun a f g κ hf hg => directional_derivative_product_rule_analytic_functions_and_graded_rings ch hc ce differentiable_implies_analytic_opaque hβ a f g κ hf hg,
    fun Γ hΓ w k s f i hs hf => integrability_preservation_under_directional_derivatives ch hc ce fr differentiable_implies_analytic_opaque hβ Γ hΓ w k s f i hs hf⟩

theorem main_result_unconditional_analytic_functions_and_graded_rings : derivative_properties := main_result_with_hypotheses_analytic_functions_and_graded_rings almost_complex_lattice_automorphic.L.lie_algebra_property_instance almost_complex_lattice_automorphic.L.lie_instance theta_series_lie_algebra.good_uniformization_hypotheses.Q.differentiable_implies_analytic_opaque almost_complex_lattice_automorphic.L.homogeneous_polynomial_extension_holds

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
