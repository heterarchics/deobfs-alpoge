import Mathlib
import Proofs.lattice_quadratic_forms
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
variable {G g r : ℕ}

def bilinear_form_from_column (R : Type) [Field R] : is_product_function g r R →ₗ[R] is_product_function g r R →ₗ[R] neighborhood_structure r R := LinearMap.mk₂ R make_tuple
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem bilinear_map_equality {R : Type} [Field R] (x y : is_product_function g r R) : make_tuple x y = bilinear_form_from_column R x y := rfl
theorem antisymmetric_symmetric_maps_and_von_mangoldt_structure {R : Type} [Field R] (x y : is_product_function g r R) : make_tuple x y = -make_tuple y x := (neg_sub _ _).symm
theorem block_inverse_of_invertible_blocks {R : Type} [Field R] (γ : multiplicative_submultiplicative g) (x y : is_product_function g r R) : make_tuple (coord_is_special R γ * x) (coord_is_special R γ * y) = make_tuple x y := by
  unfold make_tuple
  conv_rhs => rw [← gamma_preserves_j_form R γ]
  simp only [transpose_mul, Matrix.mul_assoc]
theorem rational_cast_commutes (x y : is_product_function g r ℚ) : map_to_real_x (make_tuple x y) = make_tuple (map_to_real_x x) (map_to_real_x y) := by
  have left_kernel_of_one_minus_eps : (Matrix.J (Fin g) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have h : ∀ x y : is_product_function g r ℚ, map_to_real_x (xᵀ * Matrix.J (Fin g) ℚ * y) = (map_to_real_x x)ᵀ * Matrix.J (Fin g) ℝ * map_to_real_x y := fun x y => by
    rw [← left_kernel_of_one_minus_eps]
    exact (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * map_to_real_x y) (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [make_tuple, map_sub_is_sub, h, h, make_tuple]
def q_to_real_matrix_map (m n : Type) : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ where
  toFun := map_to_real_x
  map_add' := map_add_is_add
  map_smul' := fun c x => by rw [map_smul_is_smul, Rat.cast_smul_eq_qsmul]; rfl

section
variable {Γ : Type} [Group Γ] {π : Γ →* multiplicative_submultiplicative g}
theorem pi_twisted_eval_in_module (π : Γ →* multiplicative_submultiplicative g) (ν : matrix_over g ℚ →ₗ[ℚ] ℚ) : (fun γ => ν (coord_is_special ℚ (π γ))) ∈ coeff_existence_over_K π := by
  have h : (fun γ => ν (coord_is_special ℚ (π γ))) = ∑ i, ∑ j, ν (single i j 1) • fun γ => ((π γ).1 i j : ℚ) := by
    funext γ
    rw [matrix_eq_sum_single (coord_is_special ℚ (π γ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self ((i, j) : topologically_generates g × topologically_generates g))) _

theorem vanishing_on_span_from_relation {b : Γ → is_product_function g r ℚ} {B : Submodule ℚ (is_product_function g r ℚ)} (hd : cocycle_orthogonality π b B) (θ : is_product_function g r ℝ →ₗ[ℝ] ℝ)
    (θ' : matrix_over g ℝ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ γ, θ (map_to_real_x (b γ)) = c - θ' (coord_is_special ℝ (π γ))) : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, θ x = 0 :=
  scalar_extend_map_linear ⊥ θ fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ (θ (map_to_real_x x))).1 fun l => by
    refine hd (l ∘ₗ θ.restrictScalars ℚ ∘ₗ q_to_real_matrix_map _ _) ?_ x hx
    convert (coeff_existence_over_K π).sub_mem ((coeff_existence_over_K π).algebraMap_mem (l c)) (pi_twisted_eval_in_module π (l ∘ₗ θ'.restrictScalars ℚ ∘ₗ q_to_real_matrix_map _ _)) using 1
    funext γ
    have : map_to_real_x (coord_is_special ℚ (π γ)) = coord_is_special ℝ (π γ) := by
      ext i j
      simp [map_to_real_x, coord_is_special]
    show l (θ (map_to_real_x (b γ))) = l c - l (θ' (map_to_real_x _))
    rw [h, map_sub, this]

theorem stab_implies_mul_in_span {B : Submodule ℚ (is_product_function g r ℚ)} (h : Stab π B) (γ : Γ) : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, coord_is_special ℝ (π γ) * x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B :=
  scalar_extend_map_linear _ (mulLeftLinearMap _ ℝ (coord_is_special ℝ (π γ))) fun x hx => by
    have := scalar_mult_mem_closure (h γ x hx)
    rwa [map_commutes_with_coe] at this
end

theorem analytic_cr_condition_vanishing (u1 : beta_representation_prop) {a b : ℂ → ℝ} {u : ℂ} (hb : AnalyticAt ℝ b u)
    (h : ∀ᶠ z in 𝓝 u, ∀ w, fderiv ℝ b z (I * w) = fderiv ℝ a z w) : real_laplacian_complex a u = 0 := by
  have h1 : ∀ w, (fun z => fderiv ℝ a z w) =ᶠ[𝓝 u] fun z => fderiv ℝ b z (I * w) := fun w =>
    h.mono fun z hz => (hz w).symm
  rw [real_laplacian_complex, (h1 1).fderiv_eq, (h1 I).fderiv_eq]
  exact congrFun (congrFun (analytic_cr_equation u1 (f := fun z => of fun _ _ : Unit => b z) fun _ _ _ hx => hx ▸ hb) ()) ()

theorem cr_implies_complex_differentiable {a b : ℂ → ℝ} {u : ℂ} (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u)
    (h : ∀ w, fderiv ℝ b u (I * w) = fderiv ℝ a u w) : DifferentiableAt ℂ (fun z => (a z : ℂ) + b z * I) u := by
  have h1 := (ofRealCLM.hasFDerivAt.comp u ha.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp u hb.hasFDerivAt).mul_const I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 := h 1
  have h3 := h I
  rw [I_mul_I, map_neg] at h3
  rw [mul_one] at h2
  rw [show fderiv ℝ (fun z => (a z : ℂ) + b z * I) u = _ from h1.fderiv]
  apply Complex.ext <;> simp [h2, ← h3]

theorem bilinear_vanishing_hypotheses_conclusion : bilinear_vanishing_main_hypotheses := by
  intro u1 delta_x_expansion_sum _ _ hypotheses_for_constancy_holds h_decode_integer mk_derivative_from_leibniz R_valuation_height_diophantine_approximation polynomial_annihilator_norm_bound G g r d e _ _ h S Γ hc hconn X B y W l χ hl hχ
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨volume_bound_measure, a1, a2⟩ := coordinate_functions_are_regular X
  have exists_integer_valued_element_sharing_kernel := (R_valuation_height_diophantine_approximation G d e h S Γ hc hconn g X.toequivariant_projection).1
  have hb := fun γ => scalar_mult_mem_closure (W.mem γ)
  have hby : ∀ γ x, make_tuple (coord_is_special ℝ (X.π γ) * x) y = make_tuple x y := fun γ x => by
    conv_lhs => rw [← W.inv γ, block_inverse_of_invertible_blocks]
  have hinv : ∀ γ, ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ (coord_is_special ℝ (X.π γ) * x) = χ x := fun γ x hx => by
    refine sub_eq_zero.1 (vanishing_on_span_from_relation W.preservation_under_map_congruence_adic_lifting (χ ∘ₗ mulLeftLinearMap _ ℝ (coord_is_special ℝ (X.π γ)) - χ) 0 0 (fun δ => ?_) x hx)
    have h1 := hχ (γ * δ)
    have h2 := hχ γ
    have h3 := hχ δ
    have h4 := hl _ (hb γ) _ (stab_implies_mul_in_span W.lift_matrix_invariance γ _ (hb δ))
    have h5 := hby γ (map_to_real_x (X.b δ))
    rw [X.cocycle_property.big_o_mul_continuous_at, X.cocycle_property.sandwich_mul_distrib] at h1
    simp only [map_add_is_add, map_smul_is_smul, rational_cast_commutes, map_commutes_with_coe] at h1
    simp only [bilinear_map_equality] at h1 h2 h3 h4 h5
    simp only [map_add, map_smul, LinearMap.add_apply, h4, h5, smul_zero] at h1 h2 h3
    show χ (coord_is_special ℝ (X.π γ) * map_to_real_x (X.b δ)) - χ (map_to_real_x (X.b δ)) = 0 - 0
    linarith
  let lv : is_product_function g r ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • l ∘ₗ (bilinear_form_from_column ℝ).flip y
  have hlv : ∀ x, lv x = 2⁻¹ * l (make_tuple x y) := fun _ => rfl
  have h_l_zero : ∀ z ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∀ v, v - y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B → l (make_tuple z v) = l (make_tuple z y) := fun z hz v boolean_component_weight => by
    have := hl z hz _ boolean_component_weight
    rwa [bilinear_map_equality, map_sub, map_sub, sub_eq_zero] at this
  let F : (full_point G d e → neighborhood_structure r ℝ) → (is_product_function g r ℝ →ₗ[ℝ] ℝ) → full_point G d e → ℝ := fun s θ p => l (s p) + θ (X.v p.2.1)
  have bound_A_by_F : ∀ s θ, matrix_analytic_on ℝ s S → ∀ p ∈ S, AnalyticAt ℝ (F s θ) p := fun s θ hs p hp =>
    (analytic_comp_linear_map_analytic_matrix_operations l fun i j => hs i j p hp).fun_add (analytic_comp_linear_map_analytic_matrix_operations θ fun i j => volume_bound_measure i j p hp)
  have analytic_closure_prop : ∀ s θ, matrix_analytic_on ℝ s S → ∀ {β : ℂ → full_point G d e} {u}, AnalyticAt ℂ β u → β u ∈ S →
      AnalyticAt ℝ (fun t => F s θ (β t)) u := fun s θ hs β u hβ hu =>
    AnalyticAt.comp (f := β) (bound_A_by_F s θ hs _ hu) hβ.restrictScalars
  have vec_val_fin_to_nat_valued : ∀ s θ, matrix_analytic_on ℝ s S → ∀ {β : ℂ → full_point G d e} {u}, AnalyticAt ℂ β u → β u ∈ S → ∀ w,
      fderiv ℝ (fun t => F s θ (β t)) u w = l (matrix_fderiv ℝ (fun t => s (β t)) u w) + θ (matrix_fderiv ℝ (fun t => X.v (β t).2.1) u w) :=
    fun s θ hs β u hβ hu w => by
    have h1 := fun i j => analytic_composition_preserves_smoothness hs hβ hu i j u rfl
    have h2 := fun i j => analytic_composition_preserves_smoothness volume_bound_measure hβ hu i j u rfl
    rw [← fderiv_linear_map_composition l fun i j => (h1 i j).differentiableAt, ← fderiv_linear_map_composition θ fun i j => (h2 i j).differentiableAt]
    exact congrArg (fun L => L w) (fderiv_fun_add (analytic_comp_linear_map_analytic_matrix_operations l h1).differentiableAt (analytic_comp_linear_map_analytic_matrix_operations θ h2).differentiableAt)
  have cr : ∀ θ θ' : is_product_function g r ℝ →ₗ[ℝ] ℝ, (∀ p ∈ S, ∀ z ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, lv z - θ' (upper_to_real_block (X.pr p.2.1) * z) = θ z) →
      ∀ {β : ℂ → full_point G d e} {u}, AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → ∀ w,
        fderiv ℝ (fun t => F (fun p => X.s₂ p.2.1) θ' (β t)) u (I * w) =
          fderiv ℝ (fun t => F (fun p => X.s₁ p.2.1) θ (β t)) u w := fun θ θ' hθ β u hβ hS w => by
    have hu := hS.self_of_nhds
    have hz := derivative_in_submodule_locally _ (fun i j => (analytic_composition_preserves_smoothness volume_bound_measure hβ hu i j u rfl).differentiableAt) y
      (hS.mono fun t ht => (W.pt _ ht).1) w
    rw [vec_val_fin_to_nat_valued _ _ a1 hβ hu, vec_val_fin_to_nat_valued _ _ a2 hβ hu, (analytic_directional_derivative_identities X hβ hu w).1, (analytic_directional_derivative_identities X hβ hu w).2, ← hθ _ hu _ hz, hlv,
      map_neg, map_sub, map_smul, antisymmetric_symmetric_maps_and_von_mangoldt_structure (X.v _), map_neg, h_l_zero _ hz _ (W.pt _ hu).1, smul_eq_mul]
    ring
  have left_kernel_of_one_minus_eps : ∀ p ∈ S, upper_to_real_block (X.pr p.2.1) * upper_to_real_block (X.pr p.2.1) = -1 := fun p hp => (delta_x_expansion_sum g _ (X.analytic p hp).2).2.1.1
  have hpos : ∀ p ∈ S, (col_dual_map (X.pr p.2.1)).PosDef := fun p hp => (delta_x_expansion_sum g _ (X.analytic p hp).2).2.1.2.2
  let combined_linear_map : is_product_function g r ℝ →ₗ[ℝ] ℝ := χ ∘ₗ mulLeftLinearMap _ ℝ (upper_to_real_block (X.pr p0.2.1))
  have h_lie_action_2 : ∀ p ∈ S, ∀ z ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, combined_linear_map (upper_to_real_block (X.pr p.2.1) * z) = -χ z := fun p hp z hz => by
    have := invariant_vector_vanishing (exists_integer_valued_element_sharing_kernel p0 hp0 p hp) χ fun γ => hinv γ _ ((W.pt p hp).2 z hz)
    rw [Matrix.sub_mul, map_sub, sub_eq_zero, ← Matrix.mul_assoc (upper_to_real_block (X.pr p.2.1)), left_kernel_of_one_minus_eps p hp, Matrix.neg_mul,
      Matrix.one_mul, map_neg] at this
    exact this
  have cr_applied := @cr (lv - χ) (-combined_linear_map) fun p hp z hz => by
    rw [LinearMap.neg_apply, h_lie_action_2 p hp z hz, neg_neg, LinearMap.sub_apply]
  have hφ := hypotheses_for_constancy_holds G d e h S Γ hc hconn.isPreconnected _ (bound_A_by_F _ (lv - χ) a1) (fun γ hγ p hp => by
      obtain ⟨h1, -, h2⟩ := X.law ⟨γ, hγ⟩ p hp
      have h3 := hχ ⟨γ, hγ⟩
      have h4 := hinv ⟨γ, hγ⟩ _ (W.pt p hp).1
      have h5 := stab_implies_mul_in_span W.lift_matrix_invariance ⟨γ, hγ⟩ _ (W.pt p hp).1
      rw [Matrix.mul_sub, W.inv] at h4 h5
      show l (X.s₁ (extend_action γ p.2.1)) + (lv - χ) (X.v (extend_action γ p.2.1)) = l _ + _
      rw [h1, h2]
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, hlv, hby, h_l_zero _ (hb _) _ h5, smul_eq_mul] at h3 h4 ⊢
      linarith)
    (fun β u hβ hS => (analytic_cr_condition_vanishing u1 (analytic_closure_prop _ _ a2 hβ hS.self_of_nhds)
      ((hβ.eventually_analyticAt.and hS.eventually_nhds).mono fun z hz => cr_applied hz.1 hz.2)).ge) fun β hβ => by
      obtain ⟨C, hC⟩ := X.grow_function β hβ
      obtain ⟨C', hC'⟩ := polynomial_annihilator_norm_bound G g r d e h S Γ hc hconn X B W.lift_matrix_invariance χ hinv
      have o : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const continuous_im
      have l1 := h_decode_integer (fun u => (F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I)
        (fun u hu => (cr_implies_complex_differentiable (analytic_closure_prop _ _ a1 (hβ.analytic u hu) (hβ.mem u hu)).differentiableAt
          (analytic_closure_prop _ _ a2 (hβ.analytic u hu) (hβ.mem u hu)).differentiableAt (cr lv 0 (fun _ _ _ _ => sub_zero _) (hβ.analytic u hu)
            (Filter.mem_of_superset (o.mem_nhds hu) hβ.mem))).differentiableWithinAt)
        ⟨C * ∑ i, ∑ j, |l (single i j 1)|, fun u hu => by
          have : ((F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I).im =
              l (X.s₂ (β u).2.1) := by simp [F]
          rw [this, linear_map_matrix_expansion_symmetric_matrix_foundation_3 l, mul_right_comm, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC u hu).2 i j) (abs_nonneg _)⟩
      have choice_q_H_pi_bound : is_negligible fun u => -χ (X.v (β u).2.1) := bounded_by_weighted_norm_good_uniformization_hypotheses
        (C := 2 * χ y ^ 2 + 2 * (|C'| * (2 * C + 2 * trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr p0.2.1)) y y))) fun u hu => by
          have hm := hβ.mem u hu
          have h1 := hC' _ hm _ (W.pt _ hm).1
          have h2 := (posdef_trace_nonneg_and_definite (hpos _ hm) (X.v (β u).2.1 + y)).1
          have h3 := (posdef_trace_nonneg_and_definite (hpos _ hm) (X.v (β u).2.1 - y)).1
          have h4 := (posdef_trace_nonneg_and_definite (hpos _ hm) y).1
          have h5 := (hC u hu).1
          have hk := one_le_bound_B_on_upper_half_plane hu
          rw [orbit_invariant_pairing_equality (exists_integer_valued_element_sharing_kernel p0 hp0 _ hm) W.inv]
          rw [← bilinear_form_as_trace] at h3 h4
          have reduction_coordinate_height_dichotomy : trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr (β u).2.1)) (X.v (β u).2.1 - y) (X.v (β u).2.1 - y) ≤
              (2 * C + 2 * trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr (β u).2.1)) y y) * entropy_bound_function u := by
            have := le_mul_of_one_le_right h4 hk
            simp only [bilinear_form_as_trace, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_sub, trace_add, trace_sub] at h2 h5 this ⊢
            linarith
          have h7 := h1.trans (mul_le_mul (le_abs_self C') reduction_coordinate_height_dichotomy h3 (abs_nonneg _))
          rw [map_sub] at h7
          nlinarith [sq_nonneg (χ (X.v (β u).2.1) - 2 * χ y), le_mul_of_one_le_right (sq_nonneg (χ y)) hk]
      intro ε hε
      obtain ⟨eigenvalue_condition_pullback, h1⟩ := l1 (ε / 2) (half_pos hε)
      obtain ⟨homogeneous_valuation_norm_bounds, h2⟩ := choice_q_H_pi_bound (ε / 2) (half_pos hε)
      refine ⟨max eigenvalue_condition_pullback homogeneous_valuation_norm_bounds, fun u hx hy => ?_⟩
      have h3 := (le_abs_self _).trans (h1 u hx ((le_max_left _ _).trans hy))
      have h4 := h2 u hx ((le_max_right _ _).trans hy)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h3
      simp only [F, LinearMap.sub_apply] at h3 ⊢
      linarith
  have hψ := mk_derivative_from_leibniz G d e h S Γ hc hconn.isPreconnected _ (bound_A_by_F _ (-combined_linear_map) a2) fun β hβ hS => by
    have h1 := cr_applied hβ hS (-I)
    rw [mul_neg, I_mul_I, neg_neg, Filter.EventuallyEq.fderiv_eq (f := fun _ => _)
      (hS.mono fun t ht => hφ _ ht p0 hp0)] at h1
    simpa using h1
  have hz := vanishing_on_span_from_relation W.preservation_under_map_congruence_adic_lifting combined_linear_map (combined_linear_map ∘ₗ mulRightLinearMap _ ℝ (X.v p0.2.1)) (combined_linear_map (X.v p0.2.1)) fun γ => by
    obtain ⟨h1, h2, -⟩ := X.law γ p0 hp0
    have h3 : l (X.s₂ (extend_action γ.1 p0.2.1)) + -combined_linear_map (X.v (extend_action γ.1 p0.2.1)) = l _ + -combined_linear_map _ :=
      hψ _ (hc.u_range_countable γ.1 γ.2 p0 hp0) p0 hp0
    rw [h1, h2, map_add] at h3
    show _ = _ - combined_linear_map (coord_is_special ℝ (X.π γ) * X.v p0.2.1)
    linarith
  have hz' : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ x = 0 := fun x hx =>
    neg_eq_zero.1 ((h_lie_action_2 p0 hp0 x hx).symm.trans (hz _ ((W.pt p0 hp0).2 x hx)))
  refine ⟨hz', fun p hp q hq => ?_⟩
  have h1 := (extend_scalars_submodule_theta_series_lie_algebra ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := hz _ h1
  have h3 := hz' _ h1
  have h4 := hφ p hp q hq
  have h5 := hψ p hp q hq
  rw [map_add, map_smul, smul_eq_mul, ← hlv]
  simp only [F, LinearMap.sub_apply, LinearMap.neg_apply, map_sub] at h2 h3 h4 h5 ⊢
  constructor <;> linarith

end theta_series_lie_algebra.good_uniformization_hypotheses
