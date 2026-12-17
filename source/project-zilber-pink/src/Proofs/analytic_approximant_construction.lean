import Proofs.symmetric_matrix_coefficient_param
import Proofs.quasi_polynomial_closure
import Proofs.symmetric_analytic_derivatives

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C.analytic_quotient_approximant_construction
open matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.P Matrix Complex Filter Topology Finset
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g M : ℕ}

def filter_mul_step (ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) (F : congruent_mod_n g → ℂ) (p : upper_triangle_function g × congruent_mod_n g) : ℂ := ν (fun u => F u * int_weight_to_lie p.2 u) p.1
def analytic_derivative_formula_analytic_quotient_approximant_construction_2 (ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) : Prop := ∀ F (p : upper_triangle_function g × congruent_mod_n g), maximal_ideal_lift_condition F → p.1 ∈ transcendence_flatness_framework g → AnalyticAt ℂ (filter_mul_step ν F) p ∧
  ∀ ξ, fderiv ℂ (filter_mul_step ν F) p ξ = ∑ q : Fin g × Fin g, Real.pi * I * sym ξ.1 q.1 q.2 * filter_mul_step ν (fun u => F u * u q.1 * u q.2) p +
    ∑ k, ξ.2 k * filter_mul_step ν (fun u => F u * u k) p
def ev_z_eval_one (g : ℕ) : upper_triangle_function g × congruent_mod_n g →L[ℂ] upper_triangle_function g × congruent_mod_n g := (ContinuousLinearMap.fst ℂ _ _).prod 0
def zmod_two (i j : Option (Fin g)) (u : congruent_mod_n g) : ℂ := basis_product i u * basis_product j u
def trace_JAJA (M : ℕ) (ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) (F : congruent_mod_n g → ℂ) (p : upper_triangle_function g × congruent_mod_n g) : ℂ := filter_mul_step ν F p / spec_condition_a M p.1
def den (M : ℕ) : (Option (Fin g) × Option (Fin g)) × separating_model_data g M ⊕ Bool → upper_triangle_function g × congruent_mod_n g → ℂ
  | .inl k => fun p => trace_JAJA M (section_retraction_structure M (exp_decay_factor k.1.1 + exp_decay_factor k.1.2) fun i => k.2 i) (zmod_two none none) (ev_z_eval_one g p)
  | .inr false => fun p => (of fun i j => trace_JAJA M (section_retraction_structure M (exp_decay_factor (some i)) 0) (zmod_two (some j) none) (ev_z_eval_one g p)).det
  | .inr true => trace_JAJA M (section_retraction_structure M 0 0) (zmod_two none none)
def germ_at_zero (g M : ℕ) : Set (upper_triangle_function g × congruent_mod_n g → ℂ) :=
  {f | (∃ c i j, f = fun p => trace_JAJA M (tau_condition M c) (zmod_two i j) (ev_z_eval_one g p)) ∨ ∃ c i, f = trace_JAJA M (tau_condition M c) (zmod_two i none)}
def h_main_conjunction (g M : ℕ) : Set (upper_triangle_function g × congruent_mod_n g → ℂ) := germ_at_zero g M ∪ Set.range fun a p => (den M a p)⁻¹

theorem pair_product_none_none_is_one : zmod_two (g := g) none none = 1 := funext fun _ => one_mul _
theorem pair_product_some_none_is_coord (j : Fin g) : zmod_two (some j) none = fun u => u j := funext fun _ => mul_one _
theorem unfold_analytic_quotient_approximant_construction (a : monic_weighted_homogeneous_structure g M) (p : upper_triangle_function g × congruent_mod_n g) : monomial_to_poly M a p = trace_JAJA M (tau_condition M a.1) (zmod_two a.2.1 a.2.2) p := by
  unfold monomial_to_poly trace_JAJA filter_mul_step zmod_two; rfl
theorem eval_at_projection_equals (ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) (F : congruent_mod_n g → ℂ) (p : upper_triangle_function g × congruent_mod_n g) : filter_mul_step ν F (ev_z_eval_one g p) = ν F p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [int_weight_to_lie, ev_z_eval_one])
theorem sup_valuation_norm_nonneg (ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) (F : congruent_mod_n g → ℂ) (p : upper_triangle_function g × congruent_mod_n g) : trace_JAJA M ν F (ev_z_eval_one g p) = ν F p.1 / spec_condition_a M p.1 := by
  rw [trace_JAJA, eval_at_projection_equals]; rfl
theorem eval_constant_function (ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) (p : upper_triangle_function g × congruent_mod_n g) : filter_mul_step ν (zmod_two none none) p = ν (int_weight_to_lie p.2) p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [pair_product_none_none_is_one])
theorem normalized_eval_congruence {ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} {F F' : congruent_mod_n g → ℂ} (h : ∀ u, F u = F' u) (p : upper_triangle_function g × congruent_mod_n g) :
    trace_JAJA M ν F p = trace_JAJA M ν F' p := by rw [funext h]
theorem diag_self (twisted_eval_hom : p_henselian_separation_property) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) : spec_condition_a M v ≠ 0 := nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight 0
theorem weight_as_functional_eval (p : upper_triangle_function g × congruent_mod_n g) : spec_condition_a M p.1 = filter_mul_step (section_retraction_structure M 0 0) 1 (ev_z_eval_one g p) := (eval_at_projection_equals (section_retraction_structure M 0 0) 1 p).symm
theorem weight_orthogonality_transfer (i j : Fin g) : sym (0 : upper_triangle_function g) i j = 0 := by simp [sym]

section
variable (weighted_step_sum : analytic_framework_hypotheses)
include weighted_step_sum

theorem lifted_option_is_smooth (i : Option (Fin g)) : maximal_ideal_lift_condition (basis_product i) := by
  cases i
  exacts [const_one_is_polynomial weighted_step_sum, coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum _]

theorem scaled_pair_is_smooth (hahn_banach_instance : affine_functional_hahn_banach) {Λ : ℕ} (hΛ : 0 < Λ) (a b : Fin g → ℝ) : analytic_derivative_formula_analytic_quotient_approximant_construction_2 (submatrix_2 Λ a b) := fun F p hF hp => by
  have f : mu_axioms (submatrix_2 Λ a b) := (weighted_step_sum g).2.2.2.2.2.2.1 _ _ _ hΛ
  have t1 := fun k => moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum hF (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum k)) (character_is_polynomial weighted_step_sum p.2)
  have t2 := fun q : Fin g × Fin g => moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum hF (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum q.1)) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum q.2)) (character_is_polynomial weighted_step_sum p.2)
  refine ⟨(hahn_banach_instance g Λ a b F p hΛ hF hp).1, fun ξ => ((hahn_banach_instance g Λ a b F p hΛ hF hp).2 ξ).trans ?_⟩
  simp only [filter_mul_step]
  rw [← f.height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum hp _ _ t1, ← f.height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum hp _ _ t2, ← f.add' hp (poly_fun_finset_sum_is_polynomial weighted_step_sum _ fun q => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (t2 q))
    (poly_fun_finset_sum_is_polynomial weighted_step_sum _ fun q => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (t1 q))]
  refine congrArg (submatrix_2 Λ a b · p.1) (funext fun u => ?_)
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, mul_sum, sum_mul, add_mul]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem theta_series_smoothness (hahn_banach_instance : affine_functional_hahn_banach) (c : separating_model_data g M) : analytic_derivative_formula_analytic_quotient_approximant_construction_2 (tau_condition M c) := fun F p hF hp => by
  obtain ⟨a, b⟩ := scaled_pair_is_smooth weighted_step_sum hahn_banach_instance one_pos (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F p hF hp
  refine ⟨analyticAt_const.mul a, fun ξ => (DFunLike.congr_fun (fderiv_const_mul a.differentiableAt _) ξ).trans ?_⟩
  rw [ContinuousLinearMap.smul_apply, b, smul_eq_mul, mul_add, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem fderiv_of_smooth_function_formula {ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (h : analytic_derivative_formula_analytic_quotient_approximant_construction_2 ν) {F : congruent_mod_n g → ℂ} (hF : maximal_ideal_lift_condition F) {p : upper_triangle_function g × congruent_mod_n g} (hp : p.1 ∈ divisibility_structure g) (k : Fin g)
    (ε : ℂ) : fderiv ℂ (filter_mul_step ν F) p (0, ε • Pi.single k 1) = ε * filter_mul_step ν (fun u => F u * u k) p := by
  rw [(h F p hF (member_implies_in_span weighted_step_sum hp)).2]
  simp [weight_orthogonality_transfer, Pi.single_apply]

theorem zero_shift_is_smooth (hahn_banach_instance : affine_functional_hahn_banach) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) : analytic_derivative_formula_analytic_quotient_approximant_construction_2 (section_retraction_structure (g := g) M 0 0) :=
  scaled_pair_is_smooth weighted_step_sum hahn_banach_instance (by have := Nat.le_of_dvd hM.to_nat_primrec hM.2; omega) _ _

theorem auxiliary_main (i j : Option (Fin g)) : maximal_ideal_lift_condition (zmod_two i j) := moderate_growth_mul weighted_step_sum (lifted_option_is_smooth weighted_step_sum i) (lifted_option_is_smooth weighted_step_sum j)

attribute [local irreducible] submatrix_2 tau_condition section_retraction_structure P.spec_condition_a

theorem cons_vector {ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (h : analytic_derivative_formula_analytic_quotient_approximant_construction_2 ν) {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) : local_chart_data_theta_series_lie_algebra fun i j t => filter_mul_step ν (zmod_two i j) (v, t) := by
  refine ⟨fun i => by simp only [show zmod_two none i = zmod_two i none from funext fun _ => mul_comm _ _], fun i j t ε => ?_⟩
  have q_parameter := auxiliary_main weighted_step_sum i none
  refine ((h _ (v, t) q_parameter (member_implies_in_span weighted_step_sum boolean_component_weight)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 v).prodMk
    ((((hasDerivAt_id' (0 : ℂ)).const_mul ε).smul_const (Pi.single j 1 : congruent_mod_n g)).const_add t)) (by simp)).congr_deriv ?_
  rw [mul_one, fderiv_of_smooth_function_formula weighted_step_sum h q_parameter boolean_component_weight, show (fun u => zmod_two i none u * u j) = zmod_two i (some j) from funext fun u => by simp [zmod_two, basis_product]]

variable {G : Set (upper_triangle_function g × congruent_mod_n g → ℂ)} {b : ℕ}

theorem weighted_matrix_sum {ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (h : analytic_derivative_formula_analytic_quotient_approximant_construction_2 ν) {F : congruent_mod_n g → ℂ} (hF : maximal_ideal_lift_condition F) (π : upper_triangle_function g × congruent_mod_n g → upper_triangle_function g × congruent_mod_n g)
    (hπ : ∀ p, (π p).1 = p.1) (η : upper_triangle_function g × congruent_mod_n g) (h1 : ∀ k, Q (nonvanishing_evaluation_set g M) G b fun p => trace_JAJA M ν (fun u => F u * u k) (π p))
    (h2 : η.1 = 0 ∨ ∀ k l, Q (nonvanishing_evaluation_set g M) G b fun p => trace_JAJA M ν (fun u => F u * u k * u l) (π p)) :
    Q (nonvanishing_evaluation_set g M) G b fun p => fderiv ℂ (filter_mul_step ν F) (π p) η / spec_condition_a M p.1 := by
  refine ((Q.height_sum_le_bounded_arithmetic_instances_3 univ (F := fun (q : Fin g × Fin g) p => Real.pi * I * sym η.1 q.1 q.2 *
    trace_JAJA M ν (fun u => F u * u q.1 * u q.2) (π p)) fun q _ => ?_).add
      (Q.height_sum_le_bounded_arithmetic_instances_3 univ fun k _ => (h1 k).sandwich_mul_distrib (η.2 k))).congr fun p hp => ?_
  · exact h2.elim (fun e => (Q.c b 0).congr fun _ _ => by rw [e, weight_orthogonality_transfer, mul_zero, zero_mul]) fun h => (h _ _).sandwich_mul_distrib _
  · rw [(h F _ hF (member_implies_in_span weighted_step_sum (hπ p ▸ hp.1))).2]
    simp only [add_div, sum_div, mul_div_assoc, trace_JAJA, hπ]

variable (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (twisted_eval_hom : p_henselian_separation_property) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M)
include hM

include twisted_eval_hom in
theorem analytic_derivative_formula_analytic_quotient_approximant_construction_3 (hahn_banach_instance : affine_functional_hahn_banach) {ν : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (h : analytic_derivative_formula_analytic_quotient_approximant_construction_2 ν) {F : congruent_mod_n g → ℂ} (hF : maximal_ideal_lift_condition F) (π : upper_triangle_function g × congruent_mod_n g →L[ℂ] upper_triangle_function g × congruent_mod_n g)
    (hπ : ∀ p, (π p).1 = p.1) {p : upper_triangle_function g × congruent_mod_n g} (hp : p ∈ nonvanishing_evaluation_set g M) :
    AnalyticAt ℂ (fun p => trace_JAJA M ν F (π p)) p ∧ ∀ ξ, fderiv ℂ (fun p => trace_JAJA M ν F (π p)) p ξ =
      fderiv ℂ (filter_mul_step ν F) (π p) (π ξ) / spec_condition_a M p.1 -
        trace_JAJA M ν F (π p) * (fderiv ℂ (filter_mul_step (section_retraction_structure M 0 0) 1) (ev_z_eval_one g p) (ev_z_eval_one g ξ) / spec_condition_a M p.1) := by
  have a1 := (h F (π p) hF (member_implies_in_span weighted_step_sum (hπ p ▸ hp.1))).1
  have a2 := (zero_shift_is_smooth weighted_step_sum hahn_banach_instance hM 1 (ev_z_eval_one g p) (const_one_is_polynomial weighted_step_sum) (member_implies_in_span weighted_step_sum hp.1)).1
  have n : filter_mul_step (section_retraction_structure M 0 0) 1 (ev_z_eval_one g p) ≠ 0 := weight_as_functional_eval (M := M) p ▸ diag_self twisted_eval_hom hM hp.1
  simp only [trace_JAJA, hπ]
  simp only [weight_as_functional_eval]
  refine ⟨(a1.comp (π.analyticAt p)).div (a2.comp ((ev_z_eval_one g).analyticAt p)) n, fun ξ => ?_⟩
  simp only [div_eq_mul_inv]
  rw [HasFDerivAt.fderiv (f := fun p => filter_mul_step ν F (π p) * (filter_mul_step (section_retraction_structure M 0 0) 1 (ev_z_eval_one g p))⁻¹)
    ((a1.differentiableAt.hasFDerivAt.comp p π.hasFDerivAt).mul ((hasDerivAt_inv n).comp_hasFDerivAt p
      (a2.differentiableAt.hasFDerivAt.comp p (ev_z_eval_one g).hasFDerivAt)))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp]
  ring

omit weighted_step_sum in
include twisted_eval_hom in
theorem denominator_determinant_invariant {p : upper_triangle_function g × congruent_mod_n g} (boolean_component_weight : p.1 ∈ divisibility_structure g) : (∀ i, trace_JAJA M (section_retraction_structure M (exp_decay_factor (some i)) 0) (zmod_two none none) (ev_z_eval_one g p) ≠ 0) ∧
    den M (.inr false) p = (∏ i, trace_JAJA M (section_retraction_structure M (exp_decay_factor (some i)) 0) (zmod_two none none) (ev_z_eval_one g p)) * (shifted_basis_orthogonal M p.1).det := by
  have n : ∀ i, section_retraction_structure M (exp_decay_factor (some i)) 0 1 p.1 ≠ 0 := fun i => by simpa [exp_decay_factor] using ((twisted_eval_hom g M hM).2.2 _ boolean_component_weight).1 (some i) none 0
  simp only [den, sup_valuation_norm_nonneg, pair_product_none_none_is_one, pair_product_some_none_is_coord]
  refine ⟨fun i => div_ne_zero (n i) (diag_self twisted_eval_hom hM boolean_component_weight), ?_⟩
  rw [← det_diagonal, ← det_mul]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [diagonal_mul, shifted_basis_orthogonal, of_apply, of_apply, mul_comm, div_mul_div_cancel₀ (n i)]

omit weighted_step_sum in
include twisted_eval_hom in
theorem positive_det_nonzero_entry (a) {p : upper_triangle_function g × congruent_mod_n g} (hp : p ∈ nonvanishing_evaluation_set g M) : den M a p ≠ 0 := by
  have k := (twisted_eval_hom g M hM).2.2 _ hp.1
  rcases a with k' | _ | _
  · simp only [den, sup_valuation_norm_nonneg, pair_product_none_none_is_one]
    exact div_ne_zero (k.1 _ _ _) (diag_self twisted_eval_hom hM hp.1)
  · rw [(denominator_determinant_invariant twisted_eval_hom hM hp.1).2]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (denominator_determinant_invariant twisted_eval_hom hM hp.1).1 i) k.2.1
  · simp only [den, trace_JAJA, eval_constant_function]
    exact div_ne_zero hp.2 (diag_self twisted_eval_hom hM hp.1)

theorem domain_is_open (hahn_banach_instance : affine_functional_hahn_banach) : IsOpen (nonvanishing_evaluation_set g M) :=
  isOpen_iff_mem_nhds.2 fun p hp => inter_mem (((weighted_step_sum g).2.2.2.2.1.preimage continuous_fst).mem_nhds hp.1)
    (((zero_shift_is_smooth weighted_step_sum hahn_banach_instance hM _ p (auxiliary_main weighted_step_sum none none) (member_implies_in_span weighted_step_sum hp.1)).1.continuousAt.eventually_ne
      ((eval_constant_function (section_retraction_structure M 0 0) p).trans_ne hp.2)).mono fun q h => (eval_constant_function (section_retraction_structure M 0 0) q).symm.trans_ne h)

include analytic_framework_implies_fourier_decomposition
theorem decomposition_into_monomials (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) : ∃ z : separating_model_data g M → ℂ, ∀ F, maximal_ideal_lift_condition F → ∀ p : upper_triangle_function g × congruent_mod_n g, p.1 ∈ divisibility_structure g →
    trace_JAJA M (section_retraction_structure M k c) F p = ∑ d, z d * trace_JAJA M (tau_condition M d) F p := by
  obtain ⟨z, -, hz⟩ := analytic_framework_implies_fourier_decomposition g M k c hM.to_nat_primrec hM.iterate_R_ge_two
  refine ⟨z, fun F hF p hp => ?_⟩
  simp only [trace_JAJA, filter_mul_step, hz _ (moderate_growth_mul weighted_step_sum hF (character_is_polynomial weighted_step_sum p.2)) _ (member_implies_in_span weighted_step_sum hp), sum_div, mul_div_assoc]

theorem quotient_property_preserved_under_decomposition (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) {F : congruent_mod_n g → ℂ} (hF : maximal_ideal_lift_condition F) (π : upper_triangle_function g × congruent_mod_n g → upper_triangle_function g × congruent_mod_n g)
    (hπ : ∀ p, (π p).1 = p.1) (h : ∀ d, Q (nonvanishing_evaluation_set g M) G b fun p => trace_JAJA M (tau_condition M d) F (π p)) :
    Q (nonvanishing_evaluation_set g M) G b fun p => trace_JAJA M (section_retraction_structure M k c) F (π p) := by
  obtain ⟨z, hz⟩ := decomposition_into_monomials weighted_step_sum analytic_framework_implies_fourier_decomposition hM k c
  exact (Q.height_sum_le_bounded_arithmetic_instances_3 univ fun d _ => (h d).sandwich_mul_distrib (z d)).congr fun p hp => hz F hF _ (hπ p ▸ hp.1)

theorem quotient_property_for_lifted_pair (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) (i j : Option (Fin g)) :
    Q (nonvanishing_evaluation_set g M) (germ_at_zero g M) 1 fun p => trace_JAJA M (section_retraction_structure M k c) (zmod_two i j) (ev_z_eval_one g p) :=
  quotient_property_preserved_under_decomposition weighted_step_sum analytic_framework_implies_fourier_decomposition hM k c (auxiliary_main weighted_step_sum i j) (ev_z_eval_one g) (fun _ => rfl) fun d => .gen (.inl ⟨d, i, j, rfl⟩)

theorem q_bound_option_fin_g (i : Option (Fin g)) : Q (nonvanishing_evaluation_set g M) (germ_at_zero g M) 1 (trace_JAJA M (section_retraction_structure M 0 0) (zmod_two i none)) :=
  quotient_property_preserved_under_decomposition weighted_step_sum analytic_framework_implies_fourier_decomposition hM 0 0 (auxiliary_main weighted_step_sum i none) (fun p => p) (fun _ => rfl) fun d => .gen (.inr ⟨d, i, rfl⟩)

attribute [local irreducible] trace_JAJA

theorem q_bound_denominator (a) : Q (nonvanishing_evaluation_set g M) (germ_at_zero g M) (g + 1) (den M a) := by
  rcases a with k | _ | _
  · exact (quotient_property_for_lifted_pair weighted_step_sum analytic_framework_implies_fourier_decomposition hM _ _ none none).mono (by omega)
  · exact (Q.det (d := 1) (A := fun p => of fun i j => trace_JAJA M (section_retraction_structure M (exp_decay_factor (some i)) 0) (zmod_two (some j) none) (ev_z_eval_one g p)) fun i j =>
      quotient_property_for_lifted_pair weighted_step_sum analytic_framework_implies_fourier_decomposition hM _ _ (some j) none).mono (by rw [Fintype.card_fin]; omega)
  · exact (q_bound_option_fin_g weighted_step_sum analytic_framework_implies_fourier_decomposition hM none).mono (by omega)

include twisted_eval_hom
theorem q_bound_six_g_plus_three (a) : Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) (6 * g + 3) fun p => case_split_complex_function M a p.1 := by
  have up : ∀ {d f}, Q (nonvanishing_evaluation_set g M) (germ_at_zero g M) d f → Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) d f := Q.le Set.subset_union_left
  have inv_apply_2 : ∀ a, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a0 : ∀ c i, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 1 fun p => trace_JAJA M (tau_condition M c) (zmod_two i none) (ev_z_eval_one g p) := fun c i => up (.gen (.inl ⟨c, i, _, rfl⟩))
  have B : ∀ i j, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 2 fun p => shifted_basis_orthogonal M p.1 i j := fun i j =>
    ((up (quotient_property_for_lifted_pair weighted_step_sum analytic_framework_implies_fourier_decomposition hM (exp_decay_factor (some i)) 0 (some j) none)).mul
      (inv_apply_2 (.inl ((some i, none), fun _ => ⟨0, hM.to_nat_primrec⟩)))).congr fun p hp => by
        show _ = _ * (trace_JAJA M (section_retraction_structure M (exp_decay_factor (some i) + 0) 0) _ _)⁻¹
        rw [add_zero, sup_valuation_norm_nonneg, sup_valuation_norm_nonneg, pair_product_none_none_is_one, pair_product_some_none_is_coord, ← div_eq_mul_inv, div_div_div_cancel_right₀ (diag_self twisted_eval_hom hM hp.1), shifted_basis_orthogonal, of_apply]
  have D : ∀ i j, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) (Fintype.card (Fin g) * 2) fun p => ((shifted_basis_orthogonal M p.1).updateRow j (Pi.single i 1)).det :=
    fun i j => Q.det fun k l => by
      simp only [updateRow_apply]; split_ifs
      exacts [Q.c _ _, B k l]
  have A : ∀ i j, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) (3 * g + 1) fun p => (shifted_basis_orthogonal M p.1)⁻¹ i j := fun i j =>
    ((((inv_apply_2 (.inr false)).mul (Q.height_prod_le univ (k := fun _ => 1) fun i => up (quotient_property_for_lifted_pair weighted_step_sum analytic_framework_implies_fourier_decomposition hM (exp_decay_factor (some i)) 0 none none))).mul
      (D i j)).mono (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)).congr fun p hp => by
      rw [inverse_entry_formula_theta_series_analytic_framework, (denominator_determinant_invariant twisted_eval_hom hM hp.1).2, mul_inv, mul_right_comm _⁻¹,
        inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ => (denominator_determinant_invariant twisted_eval_hom hM hp.1).1 i), one_mul]
  rcases a with (c | ⟨c, i⟩ | k) | k | k <;> simp only [case_split_complex_function, real_to_complex, Sum.elim_inl, Sum.elim_inr]
  · exact ((a0 c none).mono (by omega)).congr fun p _ => by rw [sup_valuation_norm_nonneg, pair_product_none_none_is_one]
  · refine ((Q.height_sum_le_bounded_arithmetic_instances_3 univ fun j _ => (A j i).mul (a0 c (some j))).mono (by omega)).congr fun p hp => ?_
    simp only [sup_valuation_norm_nonneg, pair_product_some_none_is_coord, ← mul_div_assoc, ← sum_div]
    rw [← (coeff_function_is_polynomial weighted_step_sum M c).height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum (member_implies_in_span weighted_step_sum hp.1) _ _ (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum)]
    exact congrArg (tau_condition M c · p.1 / _) (funext fun u => by simp [tau_scales_unit_v, vecMul, dotProduct, mul_comm])
  · exact ((inv_apply_2 (.inl k)).mono (by omega)).congr fun p _ => by simp only [den, sup_valuation_norm_nonneg, pair_product_none_none_is_one, inv_div]
  · exact (B _ _).mono (by omega)
  · refine ((Q.height_sum_le_bounded_arithmetic_instances_3 univ fun l _ => (Q.height_sum_le_bounded_arithmetic_instances_3 univ fun m _ => (A m k.1).mul
      (up (quotient_property_for_lifted_pair weighted_step_sum analytic_framework_implies_fourier_decomposition hM 0 0 (some m) (some l)))).mul (A l k.2)).mono (by omega)).congr fun p _ => ?_
    simp only [h_lift_zmod, factorial_power_bound_inductive_growth_and_conjugacy_bounds, Matrix.mul_apply, transpose_apply, of_apply, sup_valuation_norm_nonneg]
    rfl

theorem q_bound_level_eight (bilinear_decomposition_holds : bilinear_decomposition_property) (hahn_banach_instance : affine_functional_hahn_banach) (c i j) : Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 8 (trace_JAJA M (tau_condition M c) (zmod_two i j)) := by
  have up : ∀ {d f}, Q (nonvanishing_evaluation_set g M) (germ_at_zero g M) d f → Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) d f := Q.le Set.subset_union_left
  have inv_apply_2 : ∀ a, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a1 : ∀ c i, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 1 (trace_JAJA M (tau_condition M c) (zmod_two i none)) := fun c i => up (.gen (.inr ⟨c, i, rfl⟩))
  have a0 : ∀ c i j, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 1 fun p => trace_JAJA M (tau_condition M c) (zmod_two i j) (ev_z_eval_one g p) :=
    fun c i j => up (.gen (.inl ⟨c, i, j, rfl⟩))
  rcases j with _ | j
  · exact (a1 c i).mono (by omega)
  rcases i with _ | i
  · exact ((a1 c j).mono (by omega)).congr fun p _ => normalized_eval_congruence (fun _ => mul_comm _ _) p
  have bound_iterated := fun k => up (q_bound_option_fin_g weighted_step_sum analytic_framework_implies_fourier_decomposition hM k)
  have H : ∀ c, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 5 fun p => trace_JAJA M (tau_condition M c) (zmod_two i j) p * trace_JAJA M (section_retraction_structure M 0 0) (zmod_two none none) p -
      trace_JAJA M (tau_condition M c) (zmod_two i none) p * trace_JAJA M (section_retraction_structure M 0 0) (zmod_two j none) p - trace_JAJA M (tau_condition M c) (zmod_two j none) p * trace_JAJA M (section_retraction_structure M 0 0) (zmod_two i none) p +
      trace_JAJA M (tau_condition M c) (zmod_two none none) p * trace_JAJA M (section_retraction_structure M 0 0) (zmod_two i j) p := fun c => by
    obtain ⟨z, hz⟩ := four_R_le_A1R weighted_step_sum analytic_framework_implies_fourier_decomposition bilinear_decomposition_holds hM c
    refine ((inv_apply_2 (.inl ((none, none), c))).mul (Q.height_sum_le_bounded_arithmetic_instances_3 univ fun d _ => (((a1 (d.2 0) none).mul (a1 (d.2 1) none)).sandwich_mul_distrib (z d)).mul
      (((((a0 (d.2 2) i j).mul (a0 (d.2 3) none none)).add ((a0 (d.2 2) i none).mul (a0 (d.2 3) j none))).add
        ((a0 (d.2 2) j none).mul (a0 (d.2 3) i none))).add ((a0 (d.2 2) none none).mul (a0 (d.2 3) i j))))).congr fun p hp => ?_
    have := bilinear_operator_identity (cons_vector weighted_step_sum (theta_series_smoothness weighted_step_sum hahn_banach_instance c) hp.1) (cons_vector weighted_step_sum (zero_shift_is_smooth weighted_step_sum hahn_banach_instance hM) hp.1)
      (fun d : (separating_model_data g M × separating_model_data g M × separating_model_data g M) × (Fin 4 → separating_model_data g M) => cons_vector weighted_step_sum (theta_series_smoothness weighted_step_sum hahn_banach_instance (d.2 2)) hp.1)
      (fun d => cons_vector weighted_step_sum (theta_series_smoothness weighted_step_sum hahn_banach_instance (d.2 3)) hp.1)
      (z := fun d => z d * (filter_mul_step (tau_condition M (d.2 0)) (zmod_two none none) p * filter_mul_step (tau_condition M (d.2 1)) (zmod_two none none) p))
      (K := section_retraction_structure M 0 (fun i => c i) 1 p.1 * spec_condition_a M p.1) (s := p.2)
      (fun t => by
        have := hz _ (member_implies_in_span weighted_step_sum hp.1) (p.2 + t) (p.2 - t)
        rw [show (1 / 2 : ℂ) • (p.2 + t + (p.2 - t)) = p.2 by module,
          show (1 / 2 : ℂ) • (p.2 + t - (p.2 - t)) = t by module] at this
        simp only [eval_constant_function, ← mul_assoc] at this ⊢
        exact this) i j
    have n1 := diag_self twisted_eval_hom hM hp.1
    have e := congrArg (· / spec_condition_a M p.1 ^ 4) this
    simp only [sum_div, Prod.mk.eta] at e
    rw [eq_inv_mul_iff_mul_eq₀ (positive_det_nonzero_entry twisted_eval_hom hM _ hp)]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun d _ => ?_))
    · show trace_JAJA M (section_retraction_structure M (0 + 0) _) _ _ * _ = _
      rw [add_zero, sup_valuation_norm_nonneg, congrArg (section_retraction_structure M 0 _ · p.1) pair_product_none_none_is_one]
      simp only [trace_JAJA]; field_simp
    · simp only [trace_JAJA, show ev_z_eval_one g p = (p.1, 0) from rfl]; ring
  obtain ⟨z, hz⟩ := decomposition_into_monomials weighted_step_sum analytic_framework_implies_fourier_decomposition hM 0 0
  have k_leq_R_bound : Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 6 (trace_JAJA M (section_retraction_structure M 0 0) (zmod_two i j)) := ((inv_apply_2 (.inr true)).mul
    (((Q.height_sum_le_bounded_arithmetic_instances_3 univ fun d _ => (H d).sandwich_mul_distrib (z d)).sandwich_mul_distrib (1 / 2)).add (((bound_iterated i).mul (bound_iterated j)).mono (by omega)))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (positive_det_nonzero_entry twisted_eval_hom hM _ hp), den]
      simp only [mul_add (z _), mul_sub (z _), ← mul_assoc (z _), sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← hz _ (auxiliary_main weighted_step_sum _ _) p hp.1]
      ring
  exact ((inv_apply_2 (.inr true)).mul (((((H c).mono (by omega)).add (((a1 c i).mul (bound_iterated j)).mono (by omega))).add
    (((a1 c j).mul (bound_iterated i)).mono (by omega))).sub_2 ((a1 c none).mul k_leq_R_bound))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (positive_det_nonzero_entry twisted_eval_hom hM _ hp), den]; ring

theorem vanishing_set_closure (bilinear_decomposition_holds : bilinear_decomposition_property) (fourier_coefficient_bound_from_nondegeneracy : quality_predicate_fourier_bounds) (hahn_banach_instance : affine_functional_hahn_banach) (ξ : upper_triangle_function g × congruent_mod_n g) (hb : 100 * (6 * g + 3) ≤ b)
    (h3 : ξ.1 = 0 ∨ ∀ c i k l, Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) b fun p => trace_JAJA M (tau_condition M c) (fun u => zmod_two i none u * u k * u l) p) :
    ∀ f ∈ h_main_conjunction g M, AnalyticOnNhd ℂ f (nonvanishing_evaluation_set g M) ∧ Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) (g + 4 + b) fun p => fderiv ℂ f p ξ := by
  have u4 : ∀ c i j k l F, (∀ u, F u = basis_product i u * basis_product j u * basis_product k u * basis_product l u) →
      Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) b fun p => trace_JAJA M (tau_condition M c) F (ev_z_eval_one g p) := fun c i j k l F e => by
    obtain ⟨P, p1, p2⟩ := fourier_coefficient_bound_from_nondegeneracy g M hM c i j k l
    exact ((Q.eval (q_bound_six_g_plus_three weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom hM) p1).mono hb).congr fun p hp => by rw [sup_valuation_norm_nonneg, funext e]; exact p2 _ hp.1
  have d0 : Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) b fun p => fderiv ℂ (filter_mul_step (section_retraction_structure M 0 0) 1) (ev_z_eval_one g p) (ev_z_eval_one g ξ) / spec_condition_a M p.1 :=
    weighted_matrix_sum weighted_step_sum (zero_shift_is_smooth weighted_step_sum hahn_banach_instance hM) (const_one_is_polynomial weighted_step_sum) (ev_z_eval_one g) (fun _ => rfl) _
      (fun k => quotient_property_preserved_under_decomposition weighted_step_sum analytic_framework_implies_fourier_decomposition hM 0 0 (moderate_growth_mul weighted_step_sum (const_one_is_polynomial weighted_step_sum) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum k)) (ev_z_eval_one g) (fun _ => rfl) fun d =>
        u4 d none k none none _ fun u => by simp [basis_product])
      (.inr fun k l => quotient_property_preserved_under_decomposition weighted_step_sum analytic_framework_implies_fourier_decomposition hM 0 0 (moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum (const_one_is_polynomial weighted_step_sum) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum k)) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum l)) (ev_z_eval_one g) (fun _ => rfl)
        fun d => u4 d none k l none _ fun u => by simp [basis_product])
  have g_at_base : ∀ f ∈ germ_at_zero g M, AnalyticOnNhd ℂ f (nonvanishing_evaluation_set g M) ∧ Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) (1 + b) fun p => fderiv ℂ f p ξ := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    · have d := fun p => analytic_derivative_formula_analytic_quotient_approximant_construction_3 weighted_step_sum twisted_eval_hom hM hahn_banach_instance (theta_series_smoothness weighted_step_sum hahn_banach_instance c) (auxiliary_main weighted_step_sum i j) (ev_z_eval_one g) (fun _ => rfl) (p := p)
      exact ⟨fun p hp => (d p hp).1, (((weighted_matrix_sum weighted_step_sum (theta_series_smoothness weighted_step_sum hahn_banach_instance c) (auxiliary_main weighted_step_sum i j) (ev_z_eval_one g) (fun _ => rfl) (ev_z_eval_one g ξ) (fun k =>
        u4 c i j k none _ fun u => (mul_one _).symm) (.inr fun k l => u4 c i j k l _ fun u => rfl)).mono
          (by omega)).sub_2 ((Q.gen (.inl (.inl ⟨c, i, j, rfl⟩))).mul d0)).congr fun p hp => (d p hp).2 ξ⟩
    · have d := fun p => analytic_derivative_formula_analytic_quotient_approximant_construction_3 weighted_step_sum twisted_eval_hom hM hahn_banach_instance (theta_series_smoothness weighted_step_sum hahn_banach_instance c) (auxiliary_main weighted_step_sum i none) (.id ℂ _) (fun _ => rfl) (p := p)
      simp only [ContinuousLinearMap.id_apply] at d
      exact ⟨fun p hp => (d p hp).1, (((weighted_matrix_sum weighted_step_sum (theta_series_smoothness weighted_step_sum hahn_banach_instance c) (auxiliary_main weighted_step_sum i none) (fun p => p) (fun _ => rfl) ξ (fun k =>
        ((q_bound_level_eight weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom hM bilinear_decomposition_holds hahn_banach_instance c i k).mono (by omega)).congr fun p _ => normalized_eval_congruence (fun u => by simp [zmod_two, basis_product]) p)
          (h3.imp id fun h => h c i)).mono (by omega)).sub_2 ((Q.gen (.inl (.inr ⟨c, i, rfl⟩))).mul d0)).congr
            fun p hp => (d p hp).2 ξ⟩
  rintro f (h | ⟨a, rfl⟩)
  · exact (g_at_base f h).imp id fun h => h.mono (by omega)
  · exact (Q.action_preserves_membership (Q.shift_deriv (domain_is_open weighted_step_sum hM hahn_banach_instance) Set.subset_union_left ξ g_at_base (q_bound_denominator weighted_step_sum analytic_framework_implies_fourier_decomposition hM a)) (fun _ => positive_det_nonzero_entry twisted_eval_hom hM a)
      (.inr ⟨a, rfl⟩)).imp id fun h => h.mono (by omega)

theorem analytic_fderiv_q_bound_explicit (bilinear_decomposition_holds : bilinear_decomposition_property) (fourier_coefficient_bound_from_nondegeneracy : quality_predicate_fourier_bounds) (hahn_banach_instance : affine_functional_hahn_banach) (ξ : upper_triangle_function g × congruent_mod_n g) : ∀ f ∈ h_main_conjunction g M, AnalyticOnNhd ℂ f (nonvanishing_evaluation_set g M) ∧
    Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) fun p => fderiv ℂ f p ξ := by
  refine vanishing_set_closure weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom hM bilinear_decomposition_holds fourier_coefficient_bound_from_nondegeneracy hahn_banach_instance ξ (by omega) (.inr fun c i k l => (Q.shift_deriv (domain_is_open weighted_step_sum hM hahn_banach_instance) subset_rfl _
    (vanishing_set_closure weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom hM bilinear_decomposition_holds fourier_coefficient_bound_from_nondegeneracy hahn_banach_instance (0, (1 : ℂ) • Pi.single l 1) le_rfl (.inl rfl))
      (q_bound_level_eight weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom hM bilinear_decomposition_holds hahn_banach_instance c i k)).2.congr fun p hp => ?_)
  have d := (analytic_derivative_formula_analytic_quotient_approximant_construction_3 weighted_step_sum twisted_eval_hom hM hahn_banach_instance (theta_series_smoothness weighted_step_sum hahn_banach_instance c) (auxiliary_main weighted_step_sum i k) (.id ℂ _) (fun _ => rfl) hp).2 (0, (1 : ℂ) • Pi.single l 1)
  simp only [ContinuousLinearMap.id_apply] at d
  rw [show ev_z_eval_one g (0, (1 : ℂ) • Pi.single l 1) = 0 from rfl, map_zero, zero_div, mul_zero, sub_zero,
    fderiv_of_smooth_function_formula weighted_step_sum (theta_series_smoothness weighted_step_sum hahn_banach_instance c) (auxiliary_main weighted_step_sum i k) hp.1, one_mul, ← trace_JAJA] at d
  exact (normalized_eval_congruence (fun u => by simp [zmod_two, basis_product]) p).trans d.symm
end

theorem main_construction_result_analytic_quotient_approximant_construction (weighted_step_sum : analytic_framework_hypotheses) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (bilinear_decomposition_holds : bilinear_decomposition_property) (twisted_eval_hom : p_henselian_separation_property) (fourier_coefficient_bound_from_nondegeneracy : quality_predicate_fourier_bounds) (hahn_banach_instance : affine_functional_hahn_banach) : C.analytic_quotient_approximant_construction := fun g M hM => by
  have s0 : germ_at_zero g M ⊆ Set.range (double_poly_map M) := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    exacts [⟨.inl (c, i, j), funext fun p => unfold_analytic_quotient_approximant_construction (c, i, j) (ev_z_eval_one g p)⟩, ⟨.inr (c, i, none), funext (unfold_analytic_quotient_approximant_construction (c, i, none))⟩]
  have hb : 4096 * (g + 1) ≤ M := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + g) ≤ iterated_power_tower_bounded_height_finiteness 2 (g + 8) := Nat.pow_le_pow_right two_pos (by show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (iterated_op_monotone (show 2 ≤ 3 by norm_num) (g + 8)).trans hM.1
    rw [pow_add] at h2
    omega
  have hb' : 8 + (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) ≤ M := by linarith
  refine ⟨_, inferInstance, den M, by simp [sq, two_mul], fun a => ⟨((q_bound_denominator weighted_step_sum analytic_framework_implies_fourier_decomposition hM a).le s0).poly_eval_comp, fun _ => positive_det_nonzero_entry twisted_eval_hom hM a⟩,
    fun a => ?_⟩
  have q : Q (nonvanishing_evaluation_set g M) (h_main_conjunction g M) 8 (Sum.elim (double_poly_map M) (fun a p => (den M a p)⁻¹) a) := by
    rcases a with (a | a) | a
    · exact ((Q.gen (.inl (.inl ⟨a.1, a.2.1, a.2.2, rfl⟩))).mono (by omega)).congr fun p _ => unfold_analytic_quotient_approximant_construction a (ev_z_eval_one g p)
    · exact (q_bound_level_eight weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom hM bilinear_decomposition_holds hahn_banach_instance _ _ _).congr fun p _ => unfold_analytic_quotient_approximant_construction a p
    · exact (Q.gen (.inr ⟨a, rfl⟩)).mono (by omega)
  have k := fun ξ => Q.shift_deriv (domain_is_open weighted_step_sum hM hahn_banach_instance) subset_rfl ξ (analytic_fderiv_q_bound_explicit weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom hM bilinear_decomposition_holds fourier_coefficient_bound_from_nondegeneracy hahn_banach_instance ξ) q
  refine ⟨(k 0).1, fun ξ => (((k ξ).2.mono hb').le ?_).poly_eval_comp⟩
  rintro f (h | ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := s0 h
    exact ⟨.inl a, rfl⟩
  · exact ⟨.inr a, rfl⟩

end good_triples_height.C.analytic_quotient_approximant_construction
