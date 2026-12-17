import Mathlib
import Proofs.graded_analytic_functions
import Proofs.chart_directional_derivative
import Proofs.vanishing_order_analytic
import Proofs.analytic_function_closure
import Proofs.orthogonality_matrix_construction
import Proofs.arc_relation_property
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open Matrix MvPolynomial Filter Topology Asymptotics

section section_name_89
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem continuous_within_at_from_smooth (ch : group_action_analytic_solution.chart_data_structure D) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses) {f : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    ContinuousWithinAt f D.X y := by
  have ratio_sequence := (group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque f).1 hf
  refine ((ratio_sequence _ (ch.bij.2 y hy).1).continuousAt.comp_continuousWithinAt (ch.analytic.2 y hy)).congr (fun z hz => ?_) ?_
  · simp [Function.comp, (ch.bij.2 z hz).2.1]
  · simp [Function.comp, (ch.bij.2 y hy).2.1]

theorem smooth_congr_of_pointwise_eq {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (e : ∀ y ∈ D.X, g y = f y) : D.smooth_decay_condition g := by
  obtain ⟨φ, a, b⟩ := hf
  exact ⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩

theorem vanishes_to_order_mul_continuous {f c : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {j : ℕ} (h : frobenius_lift_framework.integrated D f y j) (hc : ContinuousWithinAt c D.X y) :
    frobenius_lift_framework.integrated D (fun z => c z * f z) y j := by
  unfold frobenius_lift_framework.integrated at *
  exact ((hc.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _

theorem vanishes_to_order_finite_sum {ι : Type} [Fintype ι] {f : ι → vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {j : ℕ} (h : ∀ i, frobenius_lift_framework.integrated D (f i) y j) :
    frobenius_lift_framework.integrated D (fun z => ∑ i, f i z) y j := by
  unfold frobenius_lift_framework.integrated at *
  exact (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _

theorem vanishes_to_order_eventually_eq {f f' : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {j : ℕ} (e : f =ᶠ[𝓝[D.X] y] f') :
    frobenius_lift_framework.integrated D f y j ↔ frobenius_lift_framework.integrated D f' y j := by
  unfold frobenius_lift_framework.integrated; exact isBigO_congr e EventuallyEq.rfl

theorem vanishes_to_order_pointwise_congr {f f' : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {j : ℕ} (e : ∀ z ∈ D.X, f z = f' z) :
    frobenius_lift_framework.integrated D f y j ↔ frobenius_lift_framework.integrated D f' y j :=
  vanishes_to_order_eventually_eq (eventually_mem_nhdsWithin.mono fun z hz => e z hz)

theorem vanishes_to_order_succ_implies {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {j : ℕ} (h : frobenius_lift_framework.integrated D f y (j + 1)) : frobenius_lift_framework.integrated D f y j := by
  unfold frobenius_lift_framework.integrated at *
  exact h.trans (((isBigO_refl (fun z => ‖z - y‖ ^ j) _).mul
    (((by fun_prop : Continuous fun z : vec_2 D.n ℝ => ‖z - y‖).continuousAt.tendsto.isBigO_one ℝ).mono
      nhdsWithin_le_nhds)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)

theorem vanishes_to_order_succ_implies_zero {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {j : ℕ} (h : frobenius_lift_framework.integrated D f y (j + 1)) (hy : y ∈ D.X) : f y = 0 := by
  unfold frobenius_lift_framework.integrated at h
  exact h.eq_zero_imp.self_of_nhdsWithin hy (by simp)

theorem vanishes_to_order_mul_nonvanishing_factor {f c : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {j : ℕ} (h : frobenius_lift_framework.integrated D (fun z => c z * f z) y j)
    (hc : ContinuousWithinAt c D.X y) (h0 : c y ≠ 0) : frobenius_lift_framework.integrated D f y j := by
  have := vanishes_to_order_mul_continuous h (hc.inv₀ h0)
  refine (vanishes_to_order_eventually_eq ?_).1 this
  exact (hc.eventually_ne h0).mono fun z hz => inv_mul_cancel_left₀ hz _

theorem det_update_row_via_adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (A.updateRow i v).det = ∑ l, (adjugate Aᵀ) i l * v l := by
  have : A.updateRow i v = ((Aᵀ).updateCol i v)ᵀ := by rw [← updateRow_transpose, transpose_transpose]
  rw [this, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem inverse_matrix_column_formula {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hA : A.det ≠ 0) (l : Fin n) :
    v l = (A.det)⁻¹ * ∑ i, A i l * (A.updateRow i v).det := by
  have e : Aᵀ *ᵥ (fun i => (A.updateRow i v).det) = A.det • v := by
    have : (fun i => (A.updateRow i v).det) = adjugate Aᵀ *ᵥ v := funext fun i => by rw [det_update_row_via_adjugate]; rfl
    rw [this, mulVec_mulVec, mul_adjugate, det_transpose, smul_mulVec, one_mulVec]
  have := congrFun e l
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, inv_mul_cancel_left₀ hA]

theorem eval_rational_function_at_unit {M w : ℕ} (r : PerfectoidData D M w) (y : D.X) : of_Over_pair r y = r.1 (y, 1) := by
  simp [of_Over_pair, y.2]

end section_name_89

theorem lie_algebra_structural_implication (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses) (h_algebraic_props : algebraic_properties) (existence_result : derivative_properties) (vanishing_characterization : vanishing_characterization_analytic_functions_and_graded_rings) (S : zeta_measure_structure) : auxiliary_condition_a S := by
  intro n
  refine ⟨0, fun D Γ M w Ξ Y s 𝔇 β hh x δ _ h_module_ext h_analytic_4 _ => ?_⟩
  obtain ⟨ch⟩ := group_action_analytic_solution.analytic_matrix_valued_functions.ex hc ce differentiable_implies_analytic_opaque D
  obtain ⟨_, _, obtain_tuple_elem, h_congruence_subgroup⟩ := h_module_ext.tag_of.1
  have R := h_algebraic_props D M w
  have tempered_analytic_functions : ∀ r : PerfectoidData D M w, of_Over_pair r ∈ D.tempered_analytic_functions := R.2.1
  have common_zero_exists_for_analytic_family : ∀ k r, r ∈ upper_triangle_function M w Γ k ↔ lie_adjugation_intertwining.modular_form_transforms D Γ (w * k) (of_Over_pair r) ∧ r.1 = hat D k (of_Over_pair r) := R.2.2.2.2 Γ h_congruence_subgroup
  have h_upper_triangle_iff : ∀ k r, r ∈ upper_triangle_function M w (D.tag_of M) k ↔ lie_adjugation_intertwining.modular_form_transforms D (D.tag_of M) (w * k) (of_Over_pair r) ∧ r.1 = hat D k (of_Over_pair r) :=
    R.2.2.2.2 (D.tag_of M) (obtain_tuple_elem.trans h_congruence_subgroup)
  have h_continuous_within_2 : ∀ r : PerfectoidData D M w, ∀ y ∈ D.X, ContinuousWithinAt (of_Over_pair r) D.X y := fun r y hy => continuous_within_at_from_smooth ch differentiable_implies_analytic_opaque (tempered_analytic_functions r).1 hy
  have operator_additive_filtration_shift_and_stabilization : ∀ a b : PerfectoidData D M w, of_Over_pair (a + b) = fun z => of_Over_pair a z + of_Over_pair b z := fun a b => funext fun z => by
    unfold of_Over_pair; split_ifs <;> simp
  have operator_multiplicative : ∀ a b : PerfectoidData D M w, of_Over_pair (a * b) = fun z => of_Over_pair a z * of_Over_pair b z := fun a b => funext fun z => by
    unfold of_Over_pair; split_ifs <;> simp
  have linear_map_zero_frobenius_manin_step_functions_3 : of_Over_pair (0 : PerfectoidData D M w) = fun _ => 0 := funext fun z => by unfold of_Over_pair; split_ifs <;> simp
  have key : ∀ (y : D.X) j (r : PerfectoidData D M w), r ∈ subring_def y j ↔ frobenius_lift_framework.integrated D (of_Over_pair r) y j := by
    intro y j
    let I : Ideal (PerfectoidData D M w) :=
      { carrier := {r | frobenius_lift_framework.integrated D (of_Over_pair r) y j}
        zero_mem' := by
          show frobenius_lift_framework.integrated D (of_Over_pair (0 : PerfectoidData D M w)) y j
          rw [linear_map_zero_frobenius_manin_step_functions_3]; unfold frobenius_lift_framework.integrated; exact isBigO_zero _ _
        add_mem' := fun {a b} ha hb => by
          show frobenius_lift_framework.integrated D (of_Over_pair (a + b)) y j
          rw [operator_additive_filtration_shift_and_stabilization]; unfold frobenius_lift_framework.integrated at *; exact ha.add hb
        smul_mem' := fun c r hr => by
          show frobenius_lift_framework.integrated D (of_Over_pair (c * r)) y j
          rw [operator_multiplicative]; exact vanishes_to_order_mul_continuous hr (h_continuous_within_2 c y y.2) }
    have : (subring_def y j : Ideal (PerfectoidData D M w)) = I := Ideal.span_eq I
    intro r; rw [this]; rfl
  obtain ⟨hβ, ⟨m, h_measurable_3, -⟩, hwr⟩ := h_module_ext.growth_rate_existence
  have non_splitting_chain : D.smooth_decay_condition hh := h_measurable_3.1.1
  have hs : ∀ i, D.smooth_decay_condition (s · i) := fun i => smooth_congr_of_pointwise_eq (tempered_analytic_functions (x i)).1 fun z hz => by
    rw [eval_rational_function_at_unit (x i) ⟨z, hz⟩, (h_analytic_4 i).1]; simp [hat]
  let structure_jordan_hom_data : vec_2 D.n ℝ → Matrix (Fin (W.derivation_as_end D + 1)) (Fin (W.derivation_as_end D + 1)) ℂ := fun z =>
    of fun j => Fin.cons (s z j) fun a => W.prime_span_is_prime D (β a) (s · j) z
  have hW : ∀ y ∈ D.X, ContinuousWithinAt structure_jordan_hom_data D.X y := fun y hy => by
    refine continuousWithinAt_pi.2 fun j => continuousWithinAt_pi.2 fun l => ?_
    refine Fin.cases ?_ (fun a => ?_) l
    · simp only [structure_jordan_hom_data, of_apply, Fin.cons_zero]; exact continuous_within_at_from_smooth ch differentiable_implies_analytic_opaque (hs j) hy
    · simp only [structure_jordan_hom_data, of_apply, Fin.cons_succ]; exact continuous_within_at_from_smooth ch differentiable_implies_analytic_opaque ((existence_result D β hβ).1 a _ _ 0 (hs j) (hs j)).1 hy
  refine ⟨⟨fun y t k r hr => ?_, fun y => ?_, fun y j k r hr => ?_⟩, fun r y j => key y j r⟩
  · have e := ((common_zero_exists_for_analytic_family k r).1 hr).2
    show r.1 (y, t) = t ^ k * r.1 (y, 1)
    rw [e]; simp [hat]
  · refine ⟨eq_top_iff.2 fun r _ => (key y 0 r).2 ?_, fun j r hr => ⟨(key y j r).2 (vanishes_to_order_succ_implies ((key y (j + 1) r).1 hr)), ?_⟩⟩
    · unfold frobenius_lift_framework.integrated; exact ((h_continuous_within_2 r y y.2).tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
    · have := vanishes_to_order_succ_implies_zero ((key y (j + 1) r).1 hr) y.2
      rw [eval_rational_function_at_unit] at this
      exact this
  · have hrM : r ∈ upper_triangle_function M w (D.tag_of M) k := (h_upper_triangle_iff k r).2
      ⟨⟨((common_zero_exists_for_analytic_family k r).1 hr).1.1, fun γ hγ => ((common_zero_exists_for_analytic_family k r).1 hr).1.2 γ (obtain_tuple_elem hγ)⟩, ((common_zero_exists_for_analytic_family k r).1 hr).2⟩
    have hD : ∀ i, ∀ z ∈ D.X, of_Over_pair (δ i r) z = hh z * ((structure_jordan_hom_data z).updateRow i
        (Fin.cons (k * of_Over_pair r z) fun a => W.prime_span_is_prime D (β a) (of_Over_pair r) z)).det := fun i z hz => (h_analytic_4 i).2 k r hrM z hz
    have hg := (tempered_analytic_functions r).1
    have one_le_I_one := ((vanishing_characterization D).1 β (of_Over_pair r) hβ hg y y.2).2 j
    have hadj : ContinuousWithinAt (fun z => adjugate (structure_jordan_hom_data z)ᵀ) D.X y :=
      (continuous_id.matrix_transpose.matrix_adjugate).continuousAt.comp_continuousWithinAt (hW y y.2)
    refine ⟨fun hr1 i => ?_, fun hD0 hr0 hδ => ?_⟩
    · rw [key]
      obtain ⟨-, ga⟩ := one_le_I_one.1 ((key y (j + 1) r).1 hr1)
      rw [vanishes_to_order_pointwise_congr (hD i)]
      refine vanishes_to_order_mul_continuous ?_ (continuous_within_at_from_smooth ch differentiable_implies_analytic_opaque non_splitting_chain y.2)
      rw [vanishes_to_order_pointwise_congr (fun z _ => det_update_row_via_adjugate (structure_jordan_hom_data z) _ i)]
      refine vanishes_to_order_finite_sum fun l => vanishes_to_order_mul_continuous ?_
        (((continuous_apply l).comp (continuous_apply i) :
          Continuous fun A : Matrix (Fin (W.derivation_as_end D + 1)) (Fin (W.derivation_as_end D + 1)) ℂ => A i l).continuousAt.comp_continuousWithinAt hadj)
      refine Fin.cases ?_ (fun a => ?_) l
      · simp only [Fin.cons_zero]
        exact vanishes_to_order_mul_continuous (vanishes_to_order_succ_implies ((key y (j + 1) r).1 hr1)) continuousWithinAt_const
      · simp only [Fin.cons_succ]; exact ga a
    · have e1 : evaluation_equivariance y 1 (aeval x 𝔇) = eval (s y) 𝔇 := by
        rw [show evaluation_equivariance y 1 (aeval x 𝔇) = ((evaluation_equivariance y 1).comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
        have hx : (fun i => evaluation_equivariance y 1 (x i)) = s y := funext fun i => by
          show (x i).1 (y, 1) = s y i
          rw [(h_analytic_4 i).1]; simp [hat]
        rw [hx, MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
      rw [e1, hwr y y.2] at hD0
      obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, hw0⟩ := mul_ne_zero_iff.1 hD0
      have g_at_base : of_Over_pair r y = 0 := by rw [eval_rational_function_at_unit]; exact hr0
      have commutator_in_r : ∀ i, frobenius_lift_framework.integrated D (fun z => ((structure_jordan_hom_data z).updateRow i
          (Fin.cons (k * of_Over_pair r z) fun a => W.prime_span_is_prime D (β a) (of_Over_pair r) z)).det) y j := fun i => by
        have := (key y j _).1 (hδ i)
        rw [vanishes_to_order_pointwise_congr (hD i)] at this
        exact vanishes_to_order_mul_nonvanishing_factor this (continuous_within_at_from_smooth ch differentiable_implies_analytic_opaque non_splitting_chain y.2) height_bound_with_discriminant_height_and_lattice_definitions
      have differentiability_of_matrix_determinant : ContinuousWithinAt (fun z => (structure_jordan_hom_data z).det) D.X y :=
        (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hW y y.2)
      have h_weighted_hom : (structure_jordan_hom_data y).det ≠ 0 := hw0
      rw [key]
      refine one_le_I_one.2 ⟨g_at_base, fun a => ?_⟩
      have ev : (fun z => W.prime_span_is_prime D (β a) (of_Over_pair r) z) =ᶠ[𝓝[D.X] (y : vec_2 D.n ℝ)] fun z => ((structure_jordan_hom_data z).det)⁻¹ *
          ∑ i, structure_jordan_hom_data z i a.succ * ((structure_jordan_hom_data z).updateRow i (Fin.cons (k * of_Over_pair r z) fun a => W.prime_span_is_prime D (β a) (of_Over_pair r) z)).det :=
        (differentiability_of_matrix_determinant.eventually_ne h_weighted_hom).mono fun z hz => by
          have := inverse_matrix_column_formula (structure_jordan_hom_data z) (Fin.cons (k * of_Over_pair r z) fun a => W.prime_span_is_prime D (β a) (of_Over_pair r) z) hz a.succ
          simpa using this
      rw [vanishes_to_order_eventually_eq ev]
      refine vanishes_to_order_mul_continuous (vanishes_to_order_finite_sum fun i => vanishes_to_order_mul_continuous (commutator_in_r i) ?_) (differentiability_of_matrix_determinant.inv₀ h_weighted_hom)
      exact ((continuous_apply a.succ).comp (continuous_apply i) :
        Continuous fun A : Matrix (Fin (W.derivation_as_end D + 1)) (Fin (W.derivation_as_end D + 1)) ℂ => A i a.succ).continuousAt.comp_continuousWithinAt (hW y y.2)

theorem state_machine_auxiliary_condition (S : zeta_measure_structure) : auxiliary_condition_a S :=
  lie_algebra_structural_implication almost_complex_lattice_automorphic.L.lie_algebra_property_instance almost_complex_lattice_automorphic.L.lie_instance theta_series_lie_algebra.good_uniformization_hypotheses.Q.differentiable_implies_analytic_opaque
    (trivial_implication_placeholder (almost_complex_lattice_automorphic.L.main_result_assembly_simultaneous_diagonalization_lie almost_complex_lattice_automorphic.L.lie_algebra_property_instance almost_complex_lattice_automorphic.L.lie_instance almost_complex_lattice_automorphic.L.arc_relation_property_instance almost_complex_lattice_automorphic.L.eventual_algebraicity_holds)) main_result_unconditional_analytic_functions_and_graded_rings vanishing_characterization_unconditional S

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
