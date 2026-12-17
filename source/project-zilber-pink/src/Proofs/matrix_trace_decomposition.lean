import Mathlib
import Proofs.rational_linear_map_extension
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n]
theorem matrix_rational_decomposition (x : Matrix m n ℝ) : ∃ (ι : Type) (s : Finset ι) (b : ι → ℝ) (l : ι → ℝ →ₗ[ℚ] ℚ),
    x = ∑ k ∈ s, b k • map_to_real_x (x.map (l k)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨_, Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support, b, b.coord, ?_⟩
  ext i j
  conv_lhs => rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (x i j))
    (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (i, j)))
    (fun k a => a • b k) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_to_real_x, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
    mul_comm]
theorem trace_transpose_cyclic {R : Type} [CommRing R] (a b : Matrix m n R) : (aᵀ * b).trace = (bᵀ * a).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]
theorem linear_map_as_trace_of_mul {R : Type} [Field R] (ν : Matrix m n R →ₗ[R] R) : ∃ μ : Matrix m n R, ∀ x, ν x = (μᵀ * x).trace := by
  classical
  refine ⟨of fun i j => ν (single i j 1), fun x => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, trace, diag, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem trace_commutes_with_rational_map (μ x : Matrix m n ℚ) : ((map_to_real_x μ)ᵀ * map_to_real_x x).trace = ((μᵀ * x).trace : ℚ) := by
  simp [trace, map_to_real_x, Matrix.mul_apply]
omit [Fintype m] [Fintype n] in
theorem exists_linear_retraction_on_rationals : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ A : Matrix m n ℚ, (map_to_real_x A).map l = A := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  refine ⟨l, fun A => ?_⟩
  ext i j
  have := linear_map_rational_smul_good_uniformization_hypotheses l (A i j) 1
  rwa [mul_one, hl, mul_one] at this
def trace_linear_map_def {R : Type} [CommRing R] (μ : Matrix m n R) : Matrix m n R →ₗ[R] R :=
  traceLinearMap _ R R ∘ₗ mulLeftLinearMap _ R μᵀ
omit [Fintype m] [Fintype n] in
theorem differentiability_subtraction_rule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → Matrix m n ℝ} {u : E}
    (h : matrix_analytic_on ℝ f {u}) (h' : matrix_analytic_on ℝ f' {u}) :
    matrix_analytic_on ℝ (fun z => f z - f' z) {u} ∧ ∀ w, matrix_fderiv ℝ (fun z => f z - f' z) u w = matrix_fderiv ℝ f u w - matrix_fderiv ℝ f' u w := by
  refine ⟨fun i j => (h i j).sub (h' i j), fun w => ?_⟩
  ext i j
  simp only [matrix_fderiv, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl
end

theorem auxiliary_integrality_conditions : pair_to_lie_eval := by
  intro m n _ _
  have h1 : ∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), (∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) → x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K :=
    fun K x h => by
      obtain ⟨ι, s, b, l, e⟩ := matrix_rational_decomposition x
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (scalar_mult_mem_closure (h _))
  refine ⟨fun K x => ⟨fun hx => ?_, h1 K x⟩, fun N hN => ⟨(N.restrictScalars ℚ).comap (q_to_real_matrix_map m n), le_antisymm
    (scalar_extend_map_linear N LinearMap.id fun _ h => h) fun x hx => h1 _ x fun l => submodule_membership_via_dual N (map_to_real_x (x.map l)) fun φ hφ => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      refine fun l => Set.mem_of_eq_of_mem ?_ (K.smul_mem (l 1) hA)
      ext i j
      exact (congrArg l (mul_one _).symm).trans ((linear_map_rational_smul_good_uniformization_hypotheses l (A i j) 1).trans (mul_comm _ _))
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ K.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ K.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · obtain ⟨μ, hμ⟩ := linear_map_as_trace_of_mul φ
    obtain ⟨ι, s, b, l', e⟩ := matrix_rational_decomposition μ
    rw [hμ, trace_transpose_cyclic, e, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, trace_map_commutes_with_rational_matrix, trace_transpose_cyclic, hN μ (fun y hy => (hμ y).symm.trans (hφ y hy)) _ x hx, map_zero,
      Rat.cast_zero, smul_zero]

theorem main_implication_chain_bad_event_to_coboundary : main_implication_chain_1_good_uniformization_hypotheses_2 := by
  intro delta_x_expansion_sum unit_shift_lemma G g r d e _ _ h S Γ hc hconn X v₀
  have z : ∀ {R : Type} [Field R] (u : is_product_function g r R), bilinear_form_from_column R u u = 0 := fun u => sub_self _
  have boolean_component_weight := fun p hp => differentiability_subtraction_rule (f' := fun _ => map_to_real_x v₀) (X.ran p hp).1 fun _ _ => analyticOnNhd_const
  have hb := fun p hp => linear_map_preserves_smoothness_and_derivatives ((2 : ℝ)⁻¹ • bilinear_form_from_column ℝ (map_to_real_x v₀)) (X.ran p hp).1
  have hs := fun p hp => differentiability_subtraction_rule (X.ran p hp).2.1 (hb p hp).1
  refine ⟨⟨X.toequivariant_projection, fun x => X.v x - map_to_real_x v₀, fun x => X.s₁ x - (2 : ℝ)⁻¹ • make_tuple (map_to_real_x v₀) (X.v x), X.s₂,
    fun γ => X.b γ + coord_is_special ℚ (X.π γ) * v₀ - v₀, fun γ => X.c γ + (2 : ℚ)⁻¹ • make_tuple (X.b γ) (coord_is_special ℚ (X.π γ) * v₀) -
      (2 : ℚ)⁻¹ • make_tuple v₀ (X.b γ + coord_is_special ℚ (X.π γ) * v₀), ⟨fun γ => ?_, fun γ δ => ?_, fun γ δ => ?_⟩,
    fun p hp => ⟨(boolean_component_weight p hp).1, (hs p hp).1, (X.ran p hp).2.2.1,
      (X.ran p hp).2.2.2.1.sub (IsSymm.smul (bracket_is_symmetric _ _) _), (X.ran p hp).2.2.2.2⟩, fun γ p hp => ?_,
    fun p hp w => ?_, fun β hβ => ?_⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ((X.cocycle_property.witt_trunc_lift γ).add (IsSymm.smul (bracket_is_symmetric _ _) _)).sub (IsSymm.smul (bracket_is_symmetric _ _) _)
  · simp only [X.cocycle_property.big_o_mul_continuous_at, map_mul, map_mul_is_multiplicative_good_uniformization_hypotheses, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [← block_inverse_of_invertible_blocks (X.π γ) (X.b δ), ← block_inverse_of_invertible_blocks (X.π γ) v₀ (X.b δ + _)]
    simp only [X.cocycle_property.big_o_mul_continuous_at, X.cocycle_property.sandwich_mul_distrib, map_mul, map_mul_is_multiplicative_good_uniformization_hypotheses, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, bilinear_map_equality,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
    module
  · obtain ⟨h1, h2, h3⟩ := X.law γ p hp
    refine ⟨?_, h2, ?_⟩
    · rw [h1, map_sub_is_sub, map_add_is_add, map_commutes_with_coe, Matrix.mul_sub]
      abel
    · rw [h1, h3, ← block_inverse_of_invertible_blocks (X.π γ) (map_to_real_x v₀) (X.v p.2.1)]
      simp only [map_sub_is_sub, map_add_is_add, map_smul_is_smul, rational_cast_commutes, map_commutes_with_coe, Rat.cast_inv, Rat.cast_ofNat]
      simp only [Matrix.mul_sub, bilinear_map_equality, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
      module
  · have h0 : ∀ w, matrix_fderiv ℝ (fun x => X.v x - map_to_real_x v₀) p.2.1 w = matrix_fderiv ℝ X.v p.2.1 w := fun w => by
      rw [(boolean_component_weight p hp).2]
      ext i j
      simp [matrix_fderiv]
    rw [h0, h0]
    refine ⟨(X.cr p hp w).1, ?_⟩
    rw [(X.cr p hp w).2, show matrix_fderiv ℝ (fun x => X.s₁ x - (2 : ℝ)⁻¹ • make_tuple (map_to_real_x v₀) (X.v x)) p.2.1 w = _ from (hs p hp).2 w,
      (hb p hp).2 _ rfl]
    simp only [bilinear_map_equality, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · obtain ⟨C, hC⟩ := X.grow_function β hβ
    obtain ⟨C', hC'⟩ := unit_shift_lemma g (fun u => X.pr (β u).2.1)
      (fun u hu => AnalyticAt.comp (f := β) (projection_is_analytic X.toequivariant_projection (hβ.mem u hu)) (hβ.analytic u hu))
      fun u hu => (X.analytic _ (hβ.mem u hu)).2
    let l : matrix_over g ℝ →ₗ[ℝ] ℝ := trace_linear_map_def (map_to_real_x v₀) ∘ₗ mulRightLinearMap _ ℝ (map_to_real_x v₀) ∘ₗ
      (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ))
    refine ⟨max C (2 * C + 2 * (C' * ∑ i, ∑ j, |l (single i j 1)|)), fun u hu => ⟨le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (one_le_bound_B_on_upper_half_plane hu))), fun i j => ((hC u hu).2 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have h1 : ((map_to_real_x v₀)ᵀ * (col_dual_map (X.pr (β u).2.1) * map_to_real_x v₀)).trace ≤ (C' * ∑ i, ∑ j, |l (single i j 1)|) * entropy_bound_function u := by
      refine (linear_map_matrix_expansion_symmetric_matrix_foundation_3 l (upper_to_real_block (X.pr (β u).2.1))).trans_le ?_
      rw [mul_right_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC' u hu).2 i j) (abs_nonneg _)
    have h2 := (posdef_trace_nonneg_and_definite (M := col_dual_map (X.pr (β u).2.1)) (delta_x_expansion_sum g _ (X.analytic _ (hβ.mem u hu)).2).2.1.2.2
      (X.v (β u).2.1 + map_to_real_x v₀)).1
    have h3 := (hC u hu).1
    simp only [bilinear_form_as_trace, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub] at h2 h3 ⊢
    linarith

theorem trace_orthogonality_main_result : trace_orthogonality_main_hypotheses := by
  intro co mean coboundary_representative_existence_thm translation_by_divisor hermitian_sum_zero_under_commutation G g r d e _ _ h S Γ hc hconn X
  refine ⟨fun μ hμ p hp q hq => ?_, fun μ hμ l => ?_⟩
  · let L : Γ → is_product_function g r ℚ →ₗ[ℚ] ℚ := fun γ => trace_linear_map_def μ ∘ₗ mulLeftLinearMap _ ℚ (coord_is_special ℚ (X.π γ))
    have hK : ∀ x, x ∈ ⨅ γ, LinearMap.ker (L γ) ↔ ∀ γ, trace_linear_map_def μ (coord_is_special ℚ (X.π γ) * x) = 0 := fun x => Submodule.mem_iInf _
    obtain ⟨v₀, h0⟩ := coboundary_representative_existence_thm g r Γ X.π X.b (⨅ γ, LinearMap.ker (L γ)) (mean G d e h S Γ hc hconn g X.toequivariant_projection) X.cocycle_property.big_o_mul_continuous_at
      fun ν hν => by
        have h1 := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := ν) hν
        clear hν
        induction h1 using Submodule.span_induction with
        | mem ν hν =>
          obtain ⟨γ, rfl⟩ := hν
          refine Set.mem_of_eq_of_mem (funext fun δ => ?_)
            ((coeff_existence_over_K X.π).sub_mem ((co g Γ X.π _ hμ).2.1 γ 1) ((coeff_existence_over_K X.π).algebraMap_mem (trace_linear_map_def μ (X.b γ))))
          show trace_linear_map_def μ _ = trace_linear_map_def μ _ - trace_linear_map_def μ _
          rw [mul_one, X.cocycle_property.big_o_mul_continuous_at, map_add, add_sub_cancel_left]
          rfl
        | zero => exact (coeff_existence_over_K X.π).zero_mem
        | add x y _ _ hx hy => exact (coeff_existence_over_K X.π).add_mem hx hy
        | smul c x _ hx => exact (coeff_existence_over_K X.π).smul_mem hx c
    obtain ⟨Y, t1, t2, sum_bounded_by_next_growth⟩ := translation_by_divisor G g r d e h S Γ hc hconn X v₀
    obtain ⟨y, -, hy⟩ := hermitian_sum_zero_under_commutation G g r d e h S Γ hc hconn Y (⨅ γ, LinearMap.ker (L γ)) (fun δ x hx => (hK _).2 fun γ => by
      rw [show Y.π = X.π from congrArg equivariant_projection.π t1, ← Matrix.mul_assoc, ← map_mul_is_multiplicative_good_uniformization_hypotheses, ← map_mul]
      exact (hK _).1 hx _) fun γ => (sum_bounded_by_next_growth γ).1 ▸ h0 γ
    have h1 := Submodule.sub_mem _ (hy p hp) (hy q hq)
    rw [(t2 _).1, (t2 _).1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    refine scalar_extend_map_linear ⊥ (trace_linear_map_def (map_to_real_x μ)) (fun x hx => (trace_commutes_with_rational_map μ x).trans (Rat.cast_eq_zero.2 ?_)) _ h1
    have := (hK _).1 hx 1
    rwa [map_one, map_one_is_one_good_uniformization_hypotheses, Matrix.one_mul] at this
  · obtain ⟨p, hp⟩ := hconn.nonempty
    refine Set.mem_of_eq_of_mem (funext fun γ => ?_) ((coeff_existence_over_K X.π).sub_mem ((coeff_existence_over_K X.π).algebraMap_mem
      (l (trace_linear_map_def μ (X.v p.2.1)))) (pi_twisted_eval_in_module X.π (l ∘ₗ (trace_linear_map_def μ ∘ₗ mulRightLinearMap _ ℝ (X.v p.2.1)).restrictScalars ℚ ∘ₗ q_to_real_matrix_map _ _)))
    have h1 : trace_linear_map_def μ (X.v (extend_action γ.1 p.2.1) - _) = 0 := hμ _ (hc.u_range_countable γ.1 γ.2 p hp) p hp
    have h2 : map_to_real_x (coord_is_special ℚ (X.π γ)) = coord_is_special ℝ (X.π γ) := by
      ext i j
      simp [map_to_real_x, coord_is_special]
    have h3 := (trace_commutes_with_rational_map _ _).symm.trans (trace_map_commutes_with_rational_matrix l μ (X.b γ))
    rw [(X.law γ p hp).1, map_sub, map_add] at h1
    refine (Rat.cast_injective h3).trans ?_
    show l (trace_linear_map_def μ _) = l _ - l (trace_linear_map_def μ (map_to_real_x (coord_is_special ℚ (X.π γ)) * X.v p.2.1))
    rw [← map_sub, h2]
    exact congrArg l (by linarith)

theorem difference_span_invariance_main_result : difference_span_invariance_hypotheses := by
  intro mk_derivative_from_leibniz R_valuation_height_diophantine_approximation G g r d e _ _ h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ N := fun p hp q hq => Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  have shift_two : ∀ A : matrix_over g ℝ, (∀ p ∈ S, ∀ q ∈ S, A * (X.v p.2.1 - X.v q.2.1) ∈ N) → ∀ x ∈ N, A * x ∈ N := fun A hA x hx =>
    Submodule.span_le (p := N.comap (mulLeftLinearMap _ ℝ A)) |>.2 (by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hA p hp q hq) hx
  have degree_triple := fun γ : Γ => shift_two (coord_is_special ℝ (X.π γ)) fun p hp q hq => by
    have : X.v (extend_action γ.1 p.2.1) - X.v (extend_action γ.1 q.2.1) ∈ N := n1 _ (hc.u_range_countable γ.1 γ.2 p hp) _ (hc.u_range_countable γ.1 γ.2 q hq)
    rwa [(X.law γ p hp).1, (X.law γ q hq).1, add_sub_add_right_eq_sub, ← Matrix.mul_sub] at this
  have volume_bound_measure := (coordinate_functions_are_regular X).1
  refine fun x hx => ⟨fun γ => degree_triple γ x hx, fun p0 hp0 => shift_two _ (fun p hp q hq => submodule_membership_via_dual N _ fun l hl => ?_) x hx⟩
  rw [Matrix.mul_sub, map_sub, sub_eq_zero]
  refine mk_derivative_from_leibniz G d e h S Γ hc hconn.isPreconnected (fun p => (l ∘ₗ mulLeftLinearMap _ ℝ (upper_to_real_block (X.pr p0.2.1))) (X.v p.2.1))
    (fun p hp => analytic_comp_linear_map_analytic_matrix_operations _ fun i j => volume_bound_measure i j p hp) (fun β hβ hS => ?_) p hp q hq
  have hu := hS.self_of_nhds
  have hd := fun i j => (analytic_composition_preserves_smoothness volume_bound_measure hβ hu i j 0 rfl).differentiableAt
  have hz := derivative_in_submodule_locally N hd _ (hS.mono fun t ht => n1 _ ht _ hu)
  have h1 := invariant_vector_vanishing ((R_valuation_height_diophantine_approximation G d e h S Γ hc hconn g X.toequivariant_projection).1 p0 hp0 _ hu) l fun γ =>
    (hl _ (degree_triple γ _ (hz 1))).trans (hl _ (hz 1)).symm
  have h2 := hl _ (hz (I * 1))
  rw [(analytic_directional_derivative_identities X hβ hu 1).1, map_neg, neg_eq_zero] at h2
  rw [Matrix.sub_mul, map_sub, h2, sub_zero] at h1
  exact (fderiv_linear_map_composition _ hd 1).trans h1

theorem decomposition_main_result : decomposition_main_hypotheses := by
  intro mean integrality_conditions_main coboundary_representative_existence_thm translation_by_divisor hermitian_sum_zero_under_commutation d0 h_5 G g r d e _ _ h S Γ hc hconn X
  have hj := h_5 G g r d e h S Γ hc hconn X
  obtain ⟨d1, d2⟩ := d0 G g r d e h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ μ : is_product_function g r ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) ↔
      ∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0 := fun μ =>
    ⟨fun h p hp q hq => h _ (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩), fun h x hx =>
      Submodule.span_le (p := LinearMap.ker (trace_linear_map_def μ)) |>.2 (by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact h p hp q hq) hx⟩
  obtain ⟨B, hB⟩ := (integrality_conditions_main _ _).2 N fun μ hμ l => (n1 _).2 (d1 _ (d2 μ ((n1 μ).1 hμ) l))
  obtain ⟨p_adic_prime_nonzero, h_last_bound_4⟩ := exists_linear_retraction_on_rationals (m := fin_g_coproduct g) (n := Fin r)
  have hst : Stab X.π B := fun γ x hx => by
    have := ((integrality_conditions_main _ _).1 B _).1 (hB.ge ((hj _ (hB.le (scalar_mult_mem_closure hx))).1 γ)) p_adic_prime_nonzero
    rwa [← map_commutes_with_coe, h_last_bound_4] at this
  obtain ⟨v₀, h0⟩ := coboundary_representative_existence_thm g r Γ X.π X.b B (mean G d e h S Γ hc hconn g X.toequivariant_projection) X.cocycle_property.big_o_mul_continuous_at fun ν hν => by
    obtain ⟨μ, hμ⟩ := linear_map_as_trace_of_mul ν
    have := d2 (map_to_real_x μ) ((n1 _).1 (hB ▸ scalar_extend_map_linear ⊥ (trace_linear_map_def (map_to_real_x μ)) fun x hx =>
      (trace_commutes_with_rational_map μ x).trans (Rat.cast_eq_zero.2 ((hμ x).symm.trans (hν x hx))))) p_adic_prime_nonzero
    simpa only [h_last_bound_4, hμ] using this
  obtain ⟨Y, t1, t2, sum_bounded_by_next_growth⟩ := translation_by_divisor G g r d e h S Γ hc hconn X v₀
  have h_map_ring_hom_eq : Y.π = X.π := congrArg equivariant_projection.π t1
  have term_soudpy : Y.pr = X.pr := congrArg equivariant_projection.pr t1
  obtain ⟨y, one_le_y_x, y2⟩ := hermitian_sum_zero_under_commutation G g r d e h S Γ hc hconn Y B (h_map_ring_hom_eq ▸ hst) fun γ => (sum_bounded_by_next_growth γ).1 ▸ h0 γ
  refine ⟨v₀, Y, B, y, ⟨t1, t2, sum_bounded_by_next_growth⟩, h_map_ring_hom_eq ▸ hst, fun γ => (sum_bounded_by_next_growth γ).1 ▸ h0 γ, fun ν hν x hx => ?_, one_le_y_x,
    fun p hp => ⟨y2 p hp, fun x hx => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := linear_map_as_trace_of_mul ν
    have h1 := (d0 G g r d e h S Γ hc hconn Y).1 μ (by simpa only [hμ] using hν)
    simp only [fun x => (t2 x).1, sub_sub_sub_cancel_right] at h1
    have h2 := (n1 _).2 h1 _ (hB ▸ scalar_mult_mem_closure hx)
    rwa [trace_commutes_with_rational_map, Rat.cast_eq_zero, ← hμ] at h2
  · rw [hB] at hx ⊢
    exact term_soudpy ▸ (hj x hx).2 p hp

end theta_series_lie_algebra.good_uniformization_hypotheses
