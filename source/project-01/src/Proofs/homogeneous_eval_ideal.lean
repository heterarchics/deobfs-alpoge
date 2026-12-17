import Proofs.bounded_degree_evaluation
import Proofs.growth_bound_algebra
import Proofs.iterated_power_tower
import Proofs.injective_map_coordinate

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.bounded_set_by_valuation
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial approximation_growth_bounds.P Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym transcendence_flatness_framework tau_shifted_sum)
variable {g M b : ℕ}

theorem eval_homogeneous_scaling_polynomial_ideal_evaluation {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by
    rw [← hP (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem total_degree_from_growth_bound {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {D : ℕ} {B : ℝ}
    (h : ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖eval t P‖ ≤ B * ρ ^ D) : P.totalDegree ≤ D := by
  by_contra! hD
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hD
  have h0 : P ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
  refine mem_support_iff.1 hm ?_
  suffices homogeneousComponent P.totalDegree P = 0 by
    have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff m) this
    simp only [coeff_homogeneousComponent] at this
    rw [if_pos (show m.degree = P.totalDegree from e.symm)] at this
    simpa using this
  refine MvPolynomial.funext fun t => ?_
  let F : ℝ → ℂ := fun y => ∑ i ∈ Finset.range (P.totalDegree + 1),
    (y : ℂ) ^ (P.totalDegree - i) * eval t (homogeneousComponent i P)
  have h1 : F 0 = eval t (homogeneousComponent P.totalDegree P) := by
    simp only [F]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), zero_mul]]
    simp
  have h2 : Tendsto (fun y => ‖F y‖) (𝓝[>] 0) (𝓝 ‖F 0‖) :=
    (show Continuous fun y => ‖F y‖ by fun_prop).continuousWithinAt
  have h3 : Tendsto (fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1)) (𝓝[>] 0) (𝓝 (B * (‖t‖ + 1) ^ D * 0 ^ (r + 1))) :=
    (show Continuous fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1) by fun_prop).continuousWithinAt
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e1 : F y = (y : ℂ) ^ P.totalDegree * eval (fun i => (y : ℂ)⁻¹ * t i) P := by
      rw [← congrArg (eval _) (sum_homogeneousComponent P), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [eval_homogeneous_scaling_polynomial_ideal_evaluation (homogeneousComponent_isHomogeneous i P), ← mul_assoc, inv_pow,
        pow_sub₀ _ hy0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hy1 := hy.1
    have := h (fun i => (y : ℂ)⁻¹ * t i) (y⁻¹ * (‖t‖ + 1))
      (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hy.1).2 hy.2.le) (by simp)) fun i => by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy.1.le]
        gcongr
        linarith [norm_le_pi_norm t i]
    rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy.1.le, hr]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_pow, inv_pow]
    field_simp
    ring)
  rw [h1] at h4
  simpa using h4

theorem determinant_column_expansion {κ : Type} [Fintype κ] (Z : Fin g → κ → ℂ) (w : κ → Fin g → ℂ) :
    (of fun i => ∑ d, Z i d • w d).det = ∑ e : Fin g → κ, (∏ i, Z i (e i)) * (of fun j a => w (e a) j).det := by
  refine ((detRowAlternating (n := Fin g) (R := ℂ)).toMultilinearMap.map_sum fun i d => Z i d • w d).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [MultilinearMap.map_smul_univ, ← det_transpose]
  rfl

abbrev U (g : ℕ) := ↥(Prod.fst ⁻¹' reduction_structure_residue_map_module_structure g : Set (upper_triangle_function g × ℂ))
def tail_2 (M : ℕ) (x : upper_triangle_function g × ℂ) : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ (Fin g → extended_index_type_sieve_bilinear_intersection_axioms g M) → ℂ :=
  Sum.elim (fun c => exp x.2 * rational_theta_series M (sym x.1) c) fun e => exp x.2 ^ (g + 2) * gt_implies_trivial_gt M e (sym x.1)
def Y (g M : ℕ) (a : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ (Fin g → extended_index_type_sieve_bilinear_intersection_axioms g M)) (x : U g) : ℂ := tail_2 M x.1 a

theorem aeval_equals_eval_composition {σ X : Type} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) : aeval z P x = eval (fun a => z a x) P :=
  comp_aeval_apply z (Pi.evalAlgHom ℂ (fun _ => ℂ) x) P
theorem monic_monomial_is_nonzero_divisor {X : Type} {f : X → ℂ} (h : ∀ x, f x ≠ 0) : f ∈ nonZeroDivisors (X → ℂ) :=
  (Pi.isUnit_iff.2 fun x => (h x).isUnit).mem_nonZeroDivisors

theorem kernel_is_prime_analytic_family {E ν : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} (f : E → ν → ℂ) (ho : IsOpen s)
    (hc : IsPreconnected s) (hf : ∀ x ∈ s, ∀ a, AnalyticAt ℂ (f · a) x) (x₀ : s) :
    (RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _)).IsPrime := by
  have hk : ∀ P, P ∈ RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _) ↔
      ∀ x ∈ s, aeval (f x) P = 0 := fun P => by
    simp only [RingHom.mem_ker, funext_iff, aeval_equals_eval_composition, Subtype.forall, aeval_eq_eval, Pi.zero_apply]
  refine ⟨fun h => ?_, fun {P Q} h => or_iff_not_imp_left.2 fun hP => ?_⟩
  · simpa using (hk 1).1 (h.ge Submodule.mem_top) _ x₀.2
  rw [hk] at h hP ⊢
  push Not at hP
  obtain ⟨x₁, h0, h1⟩ := hP
  have and_of_pred : ∀ R : MvPolynomial ν ℂ, AnalyticOnNhd ℂ (fun x => aeval (f x) R) s := fun R x hx =>
    .aeval_mvPolynomial (hf x hx) R
  refine (and_of_pred Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h0 ?_
  filter_upwards [(and_of_pred P x₁ h0).continuousAt.eventually_ne h1, ho.mem_nhds h0] with x h2 h3
  have := h x h3
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2
theorem sym_additive (v Δ : upper_triangle_function g) (t : ℂ) : sym (v + t • Δ) = sym v + t • sym Δ := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> rfl
theorem sym_preserves_symmetry (Δ : upper_triangle_function g) : (sym Δ).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with a a' a'
  · cases le_antisymm a a'
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge a) a'
theorem injective_analytic_map_transcendence {ι κ : Type} [Fintype ι] [Fintype κ] (n : (ι → ℂ) → κ → ℂ) {s : Set (ι → ℂ)} (ho : IsOpen s)
    (hn : ∀ u ∈ s, ∀ c, DifferentiableAt ℂ (n · c) u) {v : ι → ℂ} (ratio_le_sum_cross : v ∈ s) {c : κ} (hc : n v c ≠ 0)
    (injective_linear_preserves_rank : ∀ (Δ : ι → ℂ) (z : ℂ), (∀ c, deriv (fun t : ℂ => n (v + t • Δ) c) 0 = z * n v c) → Δ = 0) :
    ∃ j : Option ι → κ, ∀ P : MvPolynomial (Option ι) ℂ,
      (∀ u ∈ s, ∀ ζ, eval (fun o => exp ζ * n u (j o)) P = 0) → P = 0 := by
  have e := Fintype.equivFin (Option ι)
  have hΦ : Differentiable ℂ fun w : Fin _ → ℂ => v + fun p => w (e (some p)) := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hΦ.continuous) 0 (show v + 0 ∈ s by rwa [add_zero])
  have hd : ∀ w ∈ Metric.ball 0 r, DifferentiableAt ℂ
      (fun (w : Fin _ → ℂ) c => exp (w (e none)) * n (v + fun p => w (e (some p))) c) w := fun w hw =>
    differentiableAt_pi.2 fun c => DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := (n · c)) w (hn _ (hb hw) c) (hΦ w))
  obtain ⟨j, hj⟩ := injective_derivative_coordinate_extraction_instance _ _ _ r hr (fun w hw => (hd w hw).differentiableWithinAt)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ => by
      have h1 := (hd 0 (Metric.mem_ball_self hr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).smul_const ξ) (by simp)
      rw [one_smul, hξ] at h1
      have h2 : ∀ c, deriv (fun t : ℂ => n (v + t • fun p => ξ (e (some p))) c) 0 = -ξ (e none) * n v c := fun c => by
        have h3 : HasDerivAt (fun t : ℂ => exp (t * ξ (e none)) * n (v + t • fun p => ξ (e (some p))) c) 0 0 :=
          hasDerivAt_pi.1 h1 c
        simpa [← mul_assoc, ← Complex.exp_add] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (ξ (e none))).fun_neg.cexp.fun_mul h3).deriv
      have h3 := injective_linear_preserves_rank _ _ h2
      funext i
      obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none => simpa [h3, hc] using h2 c
      | some p => exact congrFun h3 p)
  refine ⟨j ∘ e, fun P hP => rename_injective e e.injective ((hj _ fun w hw => ?_).trans (map_zero _).symm)⟩
  rw [eval_rename]
  exact hP _ (hb hw) _
theorem level2_mem_subgroup {ν F : Type} [CommRing F] [Algebra ℂ F] {y : ν → F} {a a' : F} (h : a ∈ bounded_degree_evaluation_submodule ℂ y 1) (h' : a' ∈ bounded_degree_evaluation_submodule ℂ y 1) :
    a * a' ∈ bounded_degree_evaluation_submodule ℂ y 2 := bounded_degree_evaluation_monotone (e := 1 + 1) le_rfl (SetLike.mul_mem_graded (A := bounded_degree_evaluation_submodule ℂ y) h h')

variable (weighted_step_sum : analytic_framework_hypotheses)
include weighted_step_sum
theorem sym_compatibility (c : extended_index_type_sieve_bilinear_intersection_axioms g M) (v : upper_triangle_function g) : theta_shifted_by_characteristic M c 1 v = rational_theta_series M (sym v) c := ((weighted_step_sum g).2.2.2.2.2.2.2 M c v).2.1
theorem determinant_formula_polynomial_ideal_evaluation (e : Fin g → extended_index_type_sieve_bilinear_intersection_axioms g M) (v : upper_triangle_function g) : gt_implies_trivial_gt M e (sym v) = (of fun j a => theta_shifted_by_characteristic M (e a) (fun u => u j) v).det := by
  simp only [gt_implies_trivial_gt, fun c => ((weighted_step_sum g).2.2.2.2.2.2.2 M c v).2.2]

theorem analytic_at {x : upper_triangle_function g × ℂ} (hx : x.1 ∈ reduction_structure_residue_map_module_structure g) (a) : AnalyticAt ℂ (tail_2 M · a) x := by
  have h : ∀ (c : extended_index_type_sieve_bilinear_intersection_axioms g M) F, test_data F → AnalyticAt ℂ (fun x : upper_triangle_function g × ℂ => theta_shifted_by_characteristic M c F x.1) x := fun c F hF =>
    AnalyticAt.comp (f := Prod.fst) ((coeff_function_is_polynomial weighted_step_sum M c).and_of_pred F hF _ (member_implies_in_span weighted_step_sum hx)) analyticAt_fst
  rcases a with c | e
  · simp only [tail_2, Sum.elim_inl, ← sym_compatibility weighted_step_sum]
    exact analyticAt_snd.cexp'.fun_mul (h c 1 (const_one_is_polynomial weighted_step_sum))
  · simp only [tail_2, Sum.elim_inr, determinant_formula_polynomial_ideal_evaluation weighted_step_sum, det_apply', of_apply]
    exact (analyticAt_snd.cexp'.fun_pow _).fun_mul (Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ => h _ _ (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum _)))

theorem kernel_Y_is_prime (x₀ : U g) : (RingHom.ker (aeval (Y g M) : MvPolynomial _ ℂ →ₐ[ℂ] _)).IsPrime := by
  have h1 := (weighted_step_sum g).2.2.2.2.2.1.isPreconnected.prod (isPreconnected_univ (α := ℂ))
  rw [Set.prod_univ] at h1
  have h2 := kernel_is_prime_analytic_family (tail_2 M) ((weighted_step_sum g).2.2.2.2.1.preimage continuous_fst) h1 (fun x hx a => analytic_at weighted_step_sum hx a) x₀
  unfold Y
  exact h2

theorem existence_algebraically_independent_j (h : good_basis_data g M b) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g) : ∃ j : Option (finset_inr_univ g) → extended_index_type_sieve_bilinear_intersection_axioms g M,
    ∀ P : MvPolynomial (Option (finset_inr_univ g)) ℂ, aeval (Y g M ∘ Sum.inl ∘ j) P = 0 → P = 0 := by
  obtain ⟨T, hT, h4⟩ := h.base.chi_extended _ (member_implies_in_span weighted_step_sum ratio_le_sum_cross)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 ((h.base.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  obtain ⟨j, hj⟩ := injective_analytic_map_transcendence (fun u => rational_theta_series M (sym u)) (weighted_step_sum g).2.2.2.2.1 (fun u hu c => by
    simp only [← sym_compatibility weighted_step_sum]
    exact ((coeff_function_is_polynomial weighted_step_sum M c).and_of_pred 1 (const_one_is_polynomial weighted_step_sum) _ (member_implies_in_span weighted_step_sum hu)).differentiableAt) ratio_le_sum_cross (Finset.prod_ne_zero_iff.1 h4 c hc)
    fun Δ s h2 => by
      simp only [sym_additive] at h2
      have h3 := h.base.injective_linear_preserves_rank _ (member_implies_in_span weighted_step_sum ratio_le_sum_cross) _ _ (sym_preserves_symmetry Δ) h2
      funext p
      simpa [sym, p.2] using congrFun (congrFun h3 p.1.1) p.1.2
  refine ⟨j, fun P hP => hj P fun u hu ζ => ?_⟩
  have := congrFun hP ⟨(u, ζ), hu⟩
  rw [aeval_equals_eval_composition] at this
  simpa only [Function.comp_apply, Y, tail_2, Sum.elim_inl, Pi.zero_apply] using this

theorem bounded_degree_nonzero_polynomial (h : good_basis_data g M b) (j : Option (finset_inr_univ g) → extended_index_type_sieve_bilinear_intersection_axioms g M) (a) : ∃ P : MvPolynomial (Option (Option (finset_inr_univ g))) ℂ, P ≠ 0 ∧
    P.totalDegree ≤ b ∧ aeval (fun o : Option (Option (finset_inr_univ g)) => o.elim (Y g M a) (Y g M ∘ Sum.inl ∘ j)) P = 0 := by
  rcases a with c | e
  · obtain ⟨P, p1, p2, main_composite_result_height_bounds⟩ := h.rel_zero_explicit_form fun o => o.elim c j
    refine ⟨map (algebraMap ℤ ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 p1,
      total_degree_from_growth_bound fun t ρ a a' => (congrArg _ (eval_map _ _ _)).trans_le (p2 t ρ a a'), funext fun x => ?_⟩
    rw [aeval_equals_eval_composition, eval_map, ← aeval_def]
    convert main_composite_result_height_bounds _ (member_implies_in_span weighted_step_sum x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl
  · obtain ⟨P, p1, p2, main_composite_result_height_bounds⟩ := h.bounded_homogeneous_vanishing e j
    refine ⟨P, p1, p2, funext fun x => ?_⟩
    rw [aeval_equals_eval_composition]
    convert main_composite_result_height_bounds _ (member_implies_in_span weighted_step_sum x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl

theorem det_of_subfield_matrix (Z : Fin g → extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) : (fun x : U g => exp x.1.2 ^ (g + 2) *
    (of fun i => ∑ d, Z i d • fun j => theta_shifted_by_characteristic M d (fun u => u j) x.1.1).det) ∈ bounded_degree_evaluation_submodule ℂ (Y g M) 1 := by
  convert sum_mem (t := Finset.univ) fun (e : Fin g → extended_index_type_sieve_bilinear_intersection_axioms g M) _ =>
    Submodule.smul_mem _ (∏ i, Z i (e i)) (variable_in_bounded_degree_evaluation (k := ℂ) (y := Y g M) (.inr e)) using 1
  funext x
  simp only [determinant_column_expansion, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, tail_2, Sum.elim_inr, determinant_formula_polynomial_ideal_evaluation weighted_step_sum,
    mul_left_comm]

variable (linear_combination_polynomials : box_closure_properties) (e_operator_linear_combination : nondegeneracy_and_determinant_conditions_theta_series_analytic_framework) (hM : 0 < M) (hL : delta_integrality_condition g M)
include linear_combination_polynomials hM hL
theorem scaled_in_ideal_level_one (k c) : (fun x : U g => exp x.1.2 * relation_data_fast_growing_bounds_algebraic M k c 1 x.1.1) ∈ bounded_degree_evaluation_submodule ℂ (Y g M) 1 := by
  obtain ⟨z, -, hz⟩ := linear_combination_polynomials g M k c hM (dvd_trans (by norm_num) hL.2)
  convert sum_mem (t := Finset.univ) fun (d : extended_index_type_sieve_bilinear_intersection_axioms g M) _ =>
    Submodule.smul_mem _ (z d) (variable_in_bounded_degree_evaluation (k := ℂ) (y := Y g M) (.inl d)) using 1
  funext x
  simp only [hz 1 (const_one_is_polynomial weighted_step_sum) _ (member_implies_in_span weighted_step_sum x.2), Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, tail_2,
    Sum.elim_inl, sym_compatibility weighted_step_sum, mul_left_comm]

include e_operator_linear_combination
omit weighted_step_sum linear_combination_polynomials hM in
theorem nonvanishing_polynomial_ideal_evaluation (x : U g) (i) : relation_data_fast_growing_bounds_algebraic M (e_anticommutation i) 0 1 x.1.1 ≠ 0 := by
  simpa only [show e_anticommutation (none : Option (Fin g)) = 0 from rfl, add_zero] using ((e_operator_linear_combination g M hL).2.2 _ x.2).1 i none 0

theorem in_ideal_level_two (a) : nonzero_divisor_bounded_evaluation ℂ (Y g M) 2 fun x => weighted_root_sum M a x.1.1 := by
  classical
  have hT : ∀ x : U g, spec_condition_a M x.1.1 ≠ 0 := fun x => nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x none
  have m0 : (fun x : U g => exp x.1.2 * spec_condition_a M x.1.1) ∈ bounded_degree_evaluation_submodule ℂ (Y g M) 1 := scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials hM hL 0 0
  rcases a with c | ⟨c, i⟩ | ⟨k, c⟩
  · refine nonzero_divisor_bounded_evaluation.mono ⟨_, m0, monic_monomial_is_nonzero_divisor fun x => mul_ne_zero (exp_ne_zero _) (hT x), ?_⟩ one_le_two
    convert variable_in_bounded_degree_evaluation (k := ℂ) (y := Y g M) (.inl c) using 1
    funext x
    simp only [Pi.mul_apply, weighted_root_sum, Y, tail_2, Sum.elim_inl, sym_compatibility weighted_step_sum, mul_assoc, mul_div_cancel₀ _ (hT x)]
  · choose Z _ morphism_evaluation_at_points using fun i => linear_combination_polynomials g M (e_anticommutation (some i)) 0 hM (dvd_trans (by norm_num) hL.2)
    have key : ∀ x : U g, (of fun i => ∑ d, Z i d • fun j => theta_shifted_by_characteristic M d (fun u => u j) x.1.1) =
        diagonal (fun i => relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some i)) 0 1 x.1.1) * theta_matrix_first_moment M x.1.1 := fun x => by
      ext i j
      simp only [of_apply, diagonal_mul, theta_matrix_first_moment, mul_div_cancel₀ _ (nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x _), morphism_evaluation_at_points i _ (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum j) _ (member_implies_in_span weighted_step_sum x.2),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, level2_mem_subgroup m0 (det_of_subfield_matrix weighted_step_sum Z), monic_monomial_is_nonzero_divisor fun x => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hT x))
      (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) ?_), ?_⟩
    · rw [key, det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x _) ((e_operator_linear_combination g M hL).2.2 _ x.2).2.1
    convert level2_mem_subgroup (scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials hM hL (e_anticommutation (some i)) 0)
      (det_of_subfield_matrix weighted_step_sum (Function.update Z i (Pi.single c 1))) using 1
    funext x
    obtain ⟨w, hw⟩ : ∃ w : extended_index_type_sieve_bilinear_intersection_axioms g M → Fin g → ℂ, ∀ d, (fun j => theta_shifted_by_characteristic M d (fun u => u j) x.1.1) = w d := ⟨_, fun _ => rfl⟩
    have h1 : theta_shifted_by_characteristic M c (projected_coordinate M x.1.1 i) x.1.1 = (w c ᵥ* (theta_matrix_first_moment M x.1.1)⁻¹) i := by
      rw [← hw, show projected_coordinate M x.1.1 i = fun u => ∑ j, (theta_matrix_first_moment M x.1.1)⁻¹ j i * u j from
        _root_.funext fun u => by simp only [projected_coordinate, vecMul, dotProduct, mul_comm],
        (coeff_function_is_polynomial weighted_step_sum M c).G_sum weighted_step_sum (member_implies_in_span weighted_step_sum x.2) _ _ (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum)]
      simp only [vecMul, dotProduct, mul_comm]
    have nat_index_eq := key x
    simp only [hw] at nat_index_eq
    have h2 : (of fun i' => ∑ d, Function.update Z i (Pi.single c 1) i' d • w d) = (of fun i => ∑ d, Z i d • w d).updateRow i
        (∑ l, ((w c ᵥ* (theta_matrix_first_moment M x.1.1)⁻¹) l / relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0 1 x.1.1) • (of fun i => ∑ d, Z i d • w d) l) := by
      ext i' j
      by_cases h : i' = i
      · have := congrFun (vecMul_vecMul (w c) (theta_matrix_first_moment M x.1.1)⁻¹ (theta_matrix_first_moment M x.1.1)) j
        rw [nonsing_inv_mul _ (((e_operator_linear_combination g M hL).2.2 _ x.2).2.1).isUnit, vecMul_one] at this
        rw [h, updateRow_self, nat_index_eq]
        simp only [of_apply, Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonal_mul, ← mul_assoc,
          div_mul_cancel₀ _ (nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x _)]
        exact Eq.trans (by simp [Pi.single_apply]) this.symm
      · rw [updateRow_ne h]
        simp only [of_apply, Function.update_of_ne h]
    have h3 := hT x
    have h4 := nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x (some i)
    simp only [Pi.mul_apply, weighted_root_sum, hw, h1, h2, det_updateRow_sum, smul_eq_mul]
    field_simp
  · have h1 := fun x : U g => ((e_operator_linear_combination g M hL).2.2 _ x.2).1 k.1 k.2 fun i => c i
    refine nonzero_divisor_bounded_evaluation.mono ⟨_, scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials hM hL _ _, monic_monomial_is_nonzero_divisor fun x => mul_ne_zero (exp_ne_zero _) (h1 x), ?_⟩ one_le_two
    convert m0 using 1
    funext x
    simp only [Pi.mul_apply, weighted_root_sum, mul_assoc, mul_div_cancel₀ _ (h1 x)]

theorem exponential_bound_on_variety (p : finset_inr_univ g) : nonzero_divisor_bounded_evaluation ℂ (Y g M) 2 fun x => ex (x.1.1 p + teichmuller_product M x.1.1 p) := by
  refine ⟨_, level2_mem_subgroup (scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials hM hL (e_anticommutation (some p.1.1)) 0) (scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials hM hL (e_anticommutation (some p.1.2)) 0),
    mul_mem (monic_monomial_is_nonzero_divisor fun x => mul_ne_zero (exp_ne_zero _) (nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x _))
      (monic_monomial_is_nonzero_divisor fun x => mul_ne_zero (exp_ne_zero _) (nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x _)), ?_⟩
  convert level2_mem_subgroup (scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials hM hL (e_anticommutation (some p.1.1) + e_anticommutation (some p.1.2)) 0)
    (scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials hM hL 0 0) using 1
  funext x
  have h1 := nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x (some p.1.1)
  have h2 := nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL x (some p.1.2)
  simp only [Pi.mul_apply, ((e_operator_linear_combination g M hL).2.2 _ x.2).2.2.2 p, P.spec_condition_a]
  field_simp

omit weighted_step_sum linear_combination_polynomials e_operator_linear_combination hM hL in
theorem opaque_polynomial_dependence_conclusion : implies_polynomial_dependence := by
  rintro weighted_step_sum linear_combination_polynomials e_operator_linear_combination g M b h f f' ⟨P, p1, p2⟩ ⟨P', p1', p2'⟩ h0
  rcases (reduction_structure_residue_map_module_structure g).eq_empty_or_nonempty with hR | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp, by simp [hR]⟩
  have hL : delta_integrality_condition g M := ⟨h.low, dvd_trans (by norm_num) h.dvd⟩
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.sigma_tendsto_at_top
  obtain ⟨j, hj⟩ := existence_algebraically_independent_j weighted_step_sum h hv₀
  have q := in_ideal_level_two weighted_step_sum linear_combination_polynomials e_operator_linear_combination h.to_nat_primrec hL
  have field_extension_valuation_closure := (nonzero_divisor_bounded_evaluation.height_aeval_T q p1).map_div_2 (nonzero_divisor_bounded_evaluation.height_aeval_T q p1') (z := fun x => f x.1.1 / f' x.1.1)
    (monic_monomial_is_nonzero_divisor fun x => by rw [aeval_equals_eval_composition, ← p2' _ x.2]; exact h0 _ x.2)
    (funext fun x => by rw [Pi.mul_apply, aeval_equals_eval_composition, aeval_equals_eval_composition, ← p2 _ x.2, ← p2' _ x.2, mul_div_cancel₀ _ (h0 _ x.2)])
  obtain ⟨Q, r1, r2, real_inequality_convexity⟩ := algebraic_dependence_from_bounded_cover (grow_function (kernel_Y_is_prime weighted_step_sum ⟨(v₀, 0), hv₀⟩) (Sum.inl ∘ j) hj hb (bounded_degree_nonzero_polynomial weighted_step_sum h j))
    (Fintype.card_option (α := Option (finset_inr_univ g))) (e := b * (Fintype.card (theta_nonvanishing_bound g M) * 2) + b * (Fintype.card (theta_nonvanishing_bound g M) * 2) + 2)
    (z := fun o => o.elim (fun x => exp x.1.2 * spec_condition_a M x.1.1) fun o => o.elim (fun x => f x.1.1 / f' x.1.1)
      fun p x => ex (x.1.1 p + teichmuller_product M x.1.1 p)) (by
      rintro (_ | _ | p)
      · exact nonzero_divisor_bounded_evaluation.mono (e := 1) ⟨1, bounded_degree_evaluation_monotone zero_le_one (SetLike.one_mem_graded _), one_mem _,
          by rw [one_mul]; exact scaled_in_ideal_level_one weighted_step_sum linear_combination_polynomials h.to_nat_primrec hL 0 0⟩ (by omega)
      · exact field_extension_valuation_closure.mono (by omega)
      · exact (exponential_bound_on_variety weighted_step_sum linear_combination_polynomials e_operator_linear_combination h.to_nat_primrec hL p).mono (by omega))
  refine ⟨(optionEquivLeft ℂ _ Q).leadingCoeff, by simpa using r1,
    (totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans (r2.trans (le_one_of_le_enum h.sigma_tendsto_at_top ?_)), fun v ratio_le_sum_cross => ?_⟩
  · have a1 : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms g M) ≤ b := by simpa [two_mul] using h.le.2
    have a2 := h.g_le_b
    have a3 : ∀ j, Le (j + 1) b (Fintype.card (finset_inr_univ g)) := fun j =>
      ((Le.le_of_le_R a2).mul (Le.le_of_le_R a2)).Le_antitone ((Fintype.card_subtype_le _).trans (by simp))
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := Fin g), Fintype.card_fin]
    generalize Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms g M) = m at a1
    generalize Fintype.card (finset_inr_univ g) = n at a3
    repeat' first
      | exact Le.le_of_le_R a1 | exact Le.le_of_le_R a2 | exact Le.le_of_le_R le_rfl | exact a3 _ | (apply Le.le_of_le_x; decide) | apply Le.add
      | apply Le.mul | apply Le.pow
  · have hT : spec_condition_a M v ≠ 0 := nonvanishing_polynomial_ideal_evaluation e_operator_linear_combination hL ⟨(v, 0), ratio_le_sum_cross⟩ none
    have : (optionEquivLeft ℂ _ Q).map (eval fun o : Option (finset_inr_univ g) => o.elim (f v / f' v) fun p => ex (v p + teichmuller_product M v p)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      have := congrFun real_inequality_convexity ⟨(v, log (t / spec_condition_a M v)), ratio_le_sum_cross⟩
      rw [aeval_equals_eval_composition] at this
      refine (optionEquivLeft_elim_eval _ _ _ _ _).symm.trans (Eq.trans ?_ this)
      congr 2
      funext o
      rcases o with _ | _ | p
      · exact ((congrArg (· * spec_condition_a M v) (exp_log (div_ne_zero ht hT))).trans (div_mul_cancel₀ _ hT)).symm
      · rfl
      · rfl
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

end approximation_growth_bounds.bounded_set_by_valuation
