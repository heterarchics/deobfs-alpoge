import Mathlib
import Proofs.analytic_smoothness_chain_rule
import Proofs.matrix_entry_growth_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
variable {G g r : ℕ}

theorem bilinear_form_as_trace (H : matrix_over g ℝ) (x y : is_product_function g r ℝ) : trace_quadratic_form_good_uniformization_hypotheses H x y = (xᵀ * (H * y)).trace := by rw [trace_quadratic_form_good_uniformization_hypotheses, Matrix.mul_assoc]

theorem bounded_by_weighted_norm_good_uniformization_hypotheses {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, φ u ^ 2 ≤ C * entropy_bound_function u) : is_negligible φ := fun ε hε => by
  refine ⟨max 1 (5 * |C| / ε ^ 2), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have hu : u ∈ bounded_coefficient_condition_bounded_growth_radical := zero_lt_one.trans_le a1
  have a3 : entropy_bound_function u ≤ 5 * u.im := by
    rw [entropy_bound_function, div_le_iff₀ hu, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im]
    nlinarith [abs_le.1 hx]
  have a_le_t_minus_invR_times_J_with_Q := mul_le_mul (le_abs_self C) a3 (zero_le_one.trans (one_le_bound_B_on_upper_half_plane hu)) (abs_nonneg C)
  exact sq_le_sq_imp_le_measure_minkowski_constructions (by nlinarith [h u hu]) (by positivity)
where sq_le_sq_imp_le_measure_minkowski_constructions {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem locally_constant_implies_zero_derivative {f : ℂ → ℝ} {u : ℂ} {c : ℝ} (h : ∀ᶠ z in 𝓝 u, f z = c) : real_laplacian_complex f u = 0 := by
  have hz : ∀ s : ℂ, (fun z => fderiv ℝ f z s) =ᶠ[𝓝 u] fun _ => 0 := fun s =>
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) (f := fun _ => c) h).mono fun z hz => by simp [hz]
  rw [real_laplacian_complex, (hz 1).fderiv_eq, (hz I).fderiv_eq]
  simp

theorem projection_reduces_quadratic_form {H : matrix_over g ℝ} (hH : H.PosDef) (P : is_product_function g r ℝ →ₗ[ℝ] is_product_function g r ℝ) (h1 : ∀ x, P (P x) = P x)
    (h2 : ∀ x y, trace_quadratic_form_good_uniformization_hypotheses H (P x) y = trace_quadratic_form_good_uniformization_hypotheses H x (P y)) (x : is_product_function g r ℝ) : trace_quadratic_form_good_uniformization_hypotheses H (x - P x) (x - P x) ≤ trace_quadratic_form_good_uniformization_hypotheses H x x := by
  have a1 := h2 x (P x)
  have a2 := h2 x x
  have a3 := (posdef_trace_nonneg_and_definite hH (P x)).1
  simp only [bilinear_form_as_trace, h1, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at *
  linarith

theorem map_mul_is_multiplicative_good_uniformization_hypotheses (R : Type) [CommRing R] (γ δ : multiplicative_submultiplicative g) : coord_is_special R (γ * δ) = coord_is_special R γ * coord_is_special R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem map_one_is_one_good_uniformization_hypotheses (R : Type) [CommRing R] : coord_is_special R (1 : multiplicative_submultiplicative g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem map_commutes_with_coe (γ : multiplicative_submultiplicative g) (x : is_product_function g r ℚ) : map_to_real_x (coord_is_special ℚ γ * x) = coord_is_special ℝ γ * map_to_real_x x := by
  ext i j
  simp [map_to_real_x, coord_is_special, Matrix.mul_apply]
theorem map_sub_is_sub {m n : Type} (x y : Matrix m n ℚ) : map_to_real_x (x - y) = map_to_real_x x - map_to_real_x y := by
  ext i j
  simp [map_to_real_x]
theorem map_add_is_add {m n : Type} (x y : Matrix m n ℚ) : map_to_real_x (x + y) = map_to_real_x x + map_to_real_x y := by
  ext i j
  simp [map_to_real_x]
theorem map_smul_is_smul {m n : Type} (c : ℚ) (x : Matrix m n ℚ) : map_to_real_x (c • x) = (c : ℝ) • map_to_real_x x := by
  ext i j
  simp [map_to_real_x]
theorem scalar_mult_mem_closure {m n : Type} {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : map_to_real_x x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem scalar_extend_map_linear {m n V : Type} [AddCommGroup V] [Module ℝ V] {K : Submodule ℚ (Matrix m n ℚ)} (N : Submodule ℝ V)
    (T : Matrix m n ℝ →ₗ[ℝ] V) (h : ∀ x ∈ K, T (map_to_real_x x) ∈ N) : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem invariant_vector_vanishing {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V] {π : Γ →* multiplicative_submultiplicative g} {a : matrix_over g ℝ} (h : derivation_element π ℝ a)
    (χ : is_product_function g r ℝ →ₗ[ℝ] V) {x : is_product_function g r ℝ} (hx : ∀ γ, χ (coord_is_special ℝ (π γ) * x) = χ x) : χ (a * x) = 0 := by
  obtain ⟨s, t, rfl, -⟩ := h
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, map_sum, map_smul, map_sub, hx,
    sub_self, smul_zero, Finset.sum_const_zero]
theorem orbit_invariant_pairing_equality {Γ : Type} [Group Γ] {π : Γ →* multiplicative_submultiplicative g} {v v' : upper_triangle_function g} (h : derivation_element π ℝ (upper_to_real_block v - upper_to_real_block v'))
    {x : is_product_function g r ℝ} (hx : ∀ γ, coord_is_special ℝ (π γ) * x = x) : trace_quadratic_form_good_uniformization_hypotheses (col_dual_map v) x x = trace_quadratic_form_good_uniformization_hypotheses (col_dual_map v') x x := by
  have := invariant_vector_vanishing h LinearMap.id hx
  rw [LinearMap.id_apply, Matrix.sub_mul, sub_eq_zero] at this
  simp only [bilinear_form_as_trace, col_dual_map, Matrix.neg_mul, Matrix.mul_assoc, this]

section
variable {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}
  (X : extended_data_structure h S Γ g r)
theorem coordinate_functions_are_regular : matrix_analytic_on ℝ (fun p : full_point G d e => X.v p.2.1) S ∧ matrix_analytic_on ℝ (fun p : full_point G d e => X.s₁ p.2.1) S ∧
    matrix_analytic_on ℝ (fun p : full_point G d e => X.s₂ p.2.1) S :=
  have a : ∀ p : full_point G d e, AnalyticAt ℂ (fun p : full_point G d e => p.2.1) p := fun _ => analyticAt_fst.comp analyticAt_snd
  ⟨fun i j p hp => analytic_composition_preserves_smoothness (X.ran p hp).1 (a p) rfl i j p rfl,
    fun i j p hp => analytic_composition_preserves_smoothness (X.ran p hp).2.1 (a p) rfl i j p rfl,
    fun i j p hp => analytic_composition_preserves_smoothness (X.ran p hp).2.2.1 (a p) rfl i j p rfl⟩
theorem analytic_directional_derivative_identities {β : ℂ → full_point G d e} {u : ℂ} (hβ : AnalyticAt ℂ β u) (hu : β u ∈ S) (w : ℂ) :
    matrix_fderiv ℝ (fun t => X.v (β t).2.1) u (I * w) = -(upper_to_real_block (X.pr (β u).2.1) * matrix_fderiv ℝ (fun t => X.v (β t).2.1) u w) ∧
    matrix_fderiv ℝ (fun t => X.s₂ (β t).2.1) u (I * w) = matrix_fderiv ℝ (fun t => X.s₁ (β t).2.1) u w -
      (2 : ℝ)⁻¹ • make_tuple (X.v (β u).2.1) (matrix_fderiv ℝ (fun t => X.v (β t).2.1) u w) := by
  have a : AnalyticAt ℂ (fun t => (β t).2.1) u := analyticAt_fst.comp (analyticAt_snd.comp hβ)
  obtain ⟨h1, h2, h3, -⟩ := X.ran _ hu
  rw [(chain_rule_for_smooth_composition h1 a rfl w).1, (chain_rule_for_smooth_composition h1 a rfl w).2, (chain_rule_for_smooth_composition h2 a rfl w).1, (chain_rule_for_smooth_composition h3 a rfl w).2]
  exact X.cr _ hu _
end

theorem main_implication_chain_three_good_uniformization_hypotheses : main_implication_chain_3_good_uniformization_hypotheses_2 := by
  intro u1 delta_x_expansion_sum h_main_implication commutator_prop_imp hypotheses_for_constancy_holds sq mk_derivative_from_leibniz h_intro_46 G g r d e _ _ h S Γ hc hconn X K hK hb
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h_intro_46 G g r d e h S Γ hc hconn X K hK
  let Q : is_product_function g r ℝ →ₗ[ℝ] is_product_function g r ℝ := LinearMap.id - P
  have hQ : ∀ x, Q x = x - P x := fun _ => rfl
  let T : is_product_function g r ℝ →ₗ[ℝ] is_product_function g r ℝ :=
    { toFun := fun z => of fun i j => trace_quadratic_form_good_uniformization_hypotheses (Matrix.J (Fin g) ℝ) (Q (single i j 1)) z
      map_add' := fun x y => by ext i j; simp [trace_quadratic_form_good_uniformization_hypotheses, Matrix.mul_add]
      map_smul' := fun c x => by ext i j; simp [trace_quadratic_form_good_uniformization_hypotheses] }
  have hT : ∀ p ∈ S, ∀ x, col_dual_map (X.pr p.2.1) * Q x = T (-(upper_to_real_block (X.pr p.2.1) * x)) := fun p hp x => by
    ext i j
    have h1 := pow_four_le_two_pow p hp (single i j 1) x
    have h2 : (col_dual_map (X.pr p.2.1) * Q x) i j = trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr p.2.1)) (single i j 1) (Q x) := by
      rw [bilinear_form_as_trace, transpose_single, trace_single_mul, one_smul]
    rw [h2]
    show _ = trace_quadratic_form_good_uniformization_hypotheses _ _ _
    simp only [hQ, bilinear_form_as_trace, col_dual_map, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.neg_mul,
      Matrix.mul_neg, trace_neg, Matrix.mul_assoc] at h1 ⊢
    linarith
  have hpos : ∀ p ∈ S, (col_dual_map (X.pr p.2.1)).PosDef := fun p hp => (delta_x_expansion_sum g _ (X.analytic p hp).2).2.1.2.2
  have volume_bound_measure := (coordinate_functions_are_regular X).1
  have lift_to_q_module_via_pi : matrix_analytic_on ℝ (fun p : full_point G d e => upper_to_real_block (X.pr p.2.1)) S := fun i j p hp =>
    analytic_composition_preserves_smoothness (h_main_implication g).2.1 (projection_is_analytic X.toequivariant_projection hp) (X.analytic p hp).2 i j p rfl
  have aH : matrix_analytic_on ℝ (fun p : full_point G d e => col_dual_map (X.pr p.2.1)) S := (linear_map_preserves_smoothness_and_derivatives (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) lift_to_q_module_via_pi).1
  have ay := (linear_map_preserves_smoothness_and_derivatives Q volume_bound_measure).1
  have hy : ∀ γ : Γ, ∀ p ∈ S, Q (X.v (extend_action γ.1 p.2.1)) = coord_is_special ℝ (X.π γ) * Q (X.v p.2.1) := fun γ p hp => by
    rw [(X.law γ p hp).1, map_add, hQ, hQ, hQ, two_pow_le_ack_three, p2 _ (scalar_mult_mem_closure (hb γ)), sub_self, add_zero, Matrix.mul_sub]
  let φ : full_point G d e → ℝ := fun p => √(1 + trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)))
  have h0 : ∀ p ∈ S, 0 ≤ trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)) := fun p hp =>
    bilinear_form_as_trace _ _ _ ▸ (posdef_trace_nonneg_and_definite (hpos p hp) _).1
  have key : ∀ (β : ℂ → full_point G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) →
      0 ≤ real_laplacian_complex (fun t => φ (β t)) u ∧ (real_laplacian_complex (fun t => φ (β t)) u = 0 → matrix_fderiv ℝ (fun t => Q (X.v (β t).2.1)) u 1 = 0) :=
    fun β u hβ hS => by
    have hu := hS.self_of_nhds
    refine sq _ _ _ _ _ _ u (analytic_composition_preserves_smoothness aH hβ hu) (analytic_composition_preserves_smoothness lift_to_q_module_via_pi hβ hu) (analytic_composition_preserves_smoothness ay hβ hu)
      (analytic_composition_preserves_smoothness (linear_map_preserves_smoothness_and_derivatives T volume_bound_measure).1 hβ hu) ?_
    filter_upwards [hS, hβ.eventually_analyticAt] with t ht hβ'
    refine ⟨hpos _ ht, fun w => ⟨?_, ?_⟩⟩
    · have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) t := AnalyticAt.comp (f := β) (projection_is_analytic X.toequivariant_projection ht) hβ'
      obtain ⟨h1, h2⟩ := chain_rule_for_smooth_composition (h_main_implication g).2.1 hτ (X.analytic _ ht).2 w
      have h3 : upper_to_real_block (X.pr (β t).2.1) * upper_to_real_block (X.pr (β t).2.1) = -1 := (delta_x_expansion_sum g _ (X.analytic _ ht).2).2.1.1
      refine ((linear_map_preserves_smoothness_and_derivatives (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) (analytic_composition_preserves_smoothness lift_to_q_module_via_pi hβ' ht)).2 t rfl w).trans ?_
      rw [h2, (commutator_prop_imp g _ (X.analytic _ ht).2 _).1, ← h1, col_dual_map, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (upper_to_real_block _), h3,
        neg_one_mul, mul_neg]
      rfl
    · rw [(linear_map_preserves_smoothness_and_derivatives Q (analytic_composition_preserves_smoothness volume_bound_measure hβ' ht)).2 t rfl, (linear_map_preserves_smoothness_and_derivatives T (analytic_composition_preserves_smoothness volume_bound_measure hβ' ht)).2 t rfl,
        (analytic_directional_derivative_identities X hβ' ht w).1, hT _ ht]
  have hφ := hypotheses_for_constancy_holds G d e h S Γ hc hconn.isPreconnected φ (fun p hp => by
      have h1 := ((u1 ℝ _ S).1 _ _ _ _ _ ((u1 ℝ _ S).1 _ _ _ (fun p : full_point G d e => (Q (X.v p.2.1))ᵀ) _
        (fun i j => ay j i) aH).1 ay).1
      have h2 := analyticAt_const (v := (1 : ℝ)).fun_add (analytic_comp_linear_map_analytic_matrix_operations (traceLinearMap _ ℝ ℝ) fun i j => h1 i j p hp)
      exact ((h2.contDiffAt (n := ⊤)).sqrt (add_pos_of_pos_of_nonneg one_pos (h0 p hp)).ne').analyticAt)
    (fun γ hγ p hp => by
      have h1 : coord_is_special ℝ (X.π ⟨γ, hγ⟩)⁻¹ * coord_is_special ℝ (X.π ⟨γ, hγ⟩) = 1 := by rw [← map_mul_is_multiplicative_good_uniformization_hypotheses, inv_mul_cancel, map_one_is_one_good_uniformization_hypotheses]
      have h2 : (coord_is_special ℝ (X.π ⟨γ, hγ⟩))ᵀ * col_dual_map (X.pr (extend_action γ p.2.1)) * coord_is_special ℝ (X.π ⟨γ, hγ⟩) = col_dual_map (X.pr p.2.1) := by
        rw [X.r_equivariance_under_sl2z ⟨γ, hγ⟩ p hp, col_dual_map, col_dual_map, ((h_main_implication g).2.2 _).2 _ (X.analytic p hp).2, conjugate_by_gamma_group_action_analytic_solution]
        conv_rhs => rw [← gamma_preserves_j_form ℝ (X.π ⟨γ, hγ⟩)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      simp only [φ, fiber_action_on_point]
      rw [hy ⟨γ, hγ⟩ p hp, ← h2]
      simp only [trace_quadratic_form_good_uniformization_hypotheses, transpose_mul, Matrix.mul_assoc])
    (fun β u hβ hS => (key β u hβ hS).1) fun β hβ => by
      obtain ⟨C, hC⟩ := X.grow_function β hβ
      refine bounded_by_weighted_norm_good_uniformization_hypotheses (C := 1 + C) fun u hu => ?_
      have h1 := projection_reduces_quadratic_form (hpos _ (hβ.mem u hu)) P (fun x => p2 _ (p1 x)) (pow_four_le_two_pow _ (hβ.mem u hu)) (X.v (β u).2.1)
      rw [Real.sq_sqrt (add_nonneg zero_le_one (h0 _ (hβ.mem u hu))), hQ]
      linarith [(hC u hu).1, one_le_bound_B_on_upper_half_plane hu]
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hcst : ∀ p ∈ S, Q (X.v p0.2.1) = Q (X.v p.2.1) := fun p hp => by
    ext i j
    exact mk_derivative_from_leibniz G d e h S Γ hc hconn.isPreconnected (fun p => Q (X.v p.2.1) i j) (ay i j) (fun β hβ hS =>
      congrFun (congrFun ((key β 0 hβ hS).2 (locally_constant_implies_zero_derivative (hS.mono fun t ht => hφ _ ht p0 hp0))) i) j) p0 hp0 p hp
  refine ⟨Q (X.v p0.2.1), fun γ => (hy γ p0 hp0).symm.trans (hcst _ (hc.u_range_countable γ.1 γ.2 p0 hp0)).symm, fun p hp => ?_⟩
  rw [hcst p hp, hQ, sub_sub_cancel]
  exact p1 _

theorem stabilizer_bound_hypotheses_good_uniformization_hypotheses_3 : stabilizer_bound_hypotheses_good_uniformization_hypotheses_2 := by
  intro delta_x_expansion_sum R_valuation_height_diophantine_approximation h_intro_46 G g r d e _ _ h S Γ hc hconn X B _ χ hχ
  let K : Submodule ℚ (is_product_function g r ℚ) := Submodule.span ℚ {z | ∃ γ, ∃ x ∈ B, z = coord_is_special ℚ (X.π γ) * x - x}
  have hK : ∀ γ, ∀ x ∈ B, coord_is_special ℚ (X.π γ) * x - x ∈ K := fun γ x hx => Submodule.subset_span ⟨γ, x, hx, rfl⟩
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h_intro_46 G g r d e h S Γ hc hconn X K fun δ z hz => by
    refine Submodule.span_le (p := K.comap (mulLeftLinearMap _ ℚ (coord_is_special ℚ (X.π δ)))) |>.2 ?_ hz
    rintro _ ⟨γ, x, hx, rfl⟩
    have := K.sub_mem (hK (δ * γ) x hx) (hK δ x hx)
    rw [sub_sub_sub_cancel_right, map_mul, map_mul_is_multiplicative_good_uniformization_hypotheses, Matrix.mul_assoc, ← Matrix.mul_sub] at this
    exact this
  have h1 : ∀ z ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K, χ z = 0 := scalar_extend_map_linear ⊥ χ fun z hz => by
    show χ (map_to_real_x z) = 0
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨γ, x, hx, rfl⟩ := hz
      rw [map_sub_is_sub, map_commutes_with_coe, map_sub, hχ γ _ (scalar_mult_mem_closure hx), sub_self]
    | zero => rw [← sub_self 0, map_sub_is_sub, sub_self, map_zero]
    | add x y _ _ hx hy => rw [map_add_is_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul_is_smul, map_smul, hx, smul_zero]
  have h2 : ∀ γ, ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, coord_is_special ℝ (X.π γ) * x - x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K := fun γ =>
    scalar_extend_map_linear _ (mulLeftLinearMap _ ℝ (coord_is_special ℝ (X.π γ)) - LinearMap.id) fun x hx => by
      have := scalar_mult_mem_closure (hK γ x hx)
      rwa [map_sub_is_sub, map_commutes_with_coe] at this
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hpos : ∀ p ∈ S, (col_dual_map (X.pr p.2.1)).PosDef := fun p hp => (delta_x_expansion_sum g _ (X.analytic p hp).2).2.1.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : is_product_function g r ℝ, ∀ z, χ z = (zᵀ * (col_dual_map (X.pr p0.2.1) * μ)).trace :=
    ⟨(col_dual_map (X.pr p0.2.1))⁻¹ * of fun i j => χ (single i j 1), fun z => by
      rw [mul_nonsing_inv_cancel_left _ _ (hpos p0 hp0).det_pos.ne'.isUnit, linear_map_matrix_expansion_symmetric_matrix_foundation_3 χ z, Finset.sum_comm]
      rfl⟩
  refine ⟨(μᵀ * (col_dual_map (X.pr p0.2.1) * μ)).trace, fun p hp x hx => ?_⟩
  have h3 : ∀ γ, coord_is_special ℝ (X.π γ) * (x - P x) = x - P x := fun γ => by
    have := p2 _ (h2 γ x hx)
    rw [map_sub, two_pow_le_ack_three, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub] at this
    rw [Matrix.mul_sub, this]
  have h4 := posdef_cauchy_schwarz (hpos p0 hp0) (x - P x) μ
  rw [← hμ, map_sub, h1 _ (p1 x), sub_zero, ← bilinear_form_as_trace,
    orbit_invariant_pairing_equality ((R_valuation_height_diophantine_approximation G d e h S Γ hc hconn g X.toequivariant_projection).1 p0 hp0 p hp) h3, mul_comm] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (projection_reduces_quadratic_form (hpos p hp) P (fun x => p2 _ (p1 x)) (pow_four_le_two_pow p hp) x)
    (posdef_trace_nonneg_and_definite (hpos p0 hp0) μ).1)

end theta_series_lie_algebra.good_uniformization_hypotheses
