import Proofs.symmetric_matrix_coefficient_param
import Proofs.symmetric_analytic_derivatives

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C.quality_predicate_fourier_bounds
open matrix_quadratic_form_bounds Matrix Complex approximation_growth_bounds approximation_growth_bounds.P
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework)
variable {g M : ℕ}

def Q (c : separating_model_data g M) (b : ℕ) (F : upper_triangle_function g → congruent_mod_n g → ℂ) : Prop :=
  (∀ v ∈ divisibility_structure g, maximal_ideal_lift_condition (F v)) ∧ transcendental_witness (case_split_complex_function M) b fun v => tau_condition M c (F v) v / spec_condition_a M v
def minimal_sub_object (M : ℕ) (v : upper_triangle_function g) (i : Option (Fin g)) (u : congruent_mod_n g) : ℂ := i.elim 1 fun i => tau_scales_unit_v M v i u
variable {c : separating_model_data g M} {b b' : ℕ} {F F' : upper_triangle_function g → congruent_mod_n g → ℂ}
theorem Q.mono (h : Q c b F) (hb : b ≤ b' := by norm_num) : Q c b' F := ⟨h.1, h.2.mono hb⟩
theorem Q.congr (h : Q c b F) (e : ∀ v ∈ divisibility_structure g, ∀ u, F' v u = F v u) : Q c b F' :=
  ⟨fun v boolean_component_weight => by rw [funext (e v boolean_component_weight)]; exact h.1 v boolean_component_weight, h.2.congr fun v boolean_component_weight => by rw [funext (e v boolean_component_weight)]⟩
variable (weighted_step_sum : analytic_framework_hypotheses)
include weighted_step_sum
theorem Q.add (h : Q c b F) (h' : Q c b F') : Q c b fun v u => F v u + F' v u :=
  ⟨fun v boolean_component_weight => moderate_growth_add weighted_step_sum (h.1 v boolean_component_weight) (h'.1 v boolean_component_weight), (h.2.add h'.2).congr fun v boolean_component_weight => by
    rw [(coeff_function_is_polynomial weighted_step_sum M c).add' (member_implies_in_span weighted_step_sum boolean_component_weight) (h.1 v boolean_component_weight) (h'.1 v boolean_component_weight), add_div]⟩
theorem Q.mul (h : Q c b F) (a : triangular_action_conditions g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g) : Q c (b + 1) fun v u => case_split_complex_function M a v * F v u :=
  ⟨fun v boolean_component_weight => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (h.1 v boolean_component_weight), (h.2.mul (transcendental_witness.projection_2 a)).congr fun v boolean_component_weight => by
    rw [(coeff_function_is_polynomial weighted_step_sum M c).sandwich_mul_distrib]; ring⟩
theorem Q.h (h : Q c b F) (i j : Fin g) : Q c (b + 1) fun v u => h_lift_zmod M v i j * F v u := h.mul weighted_step_sum (.inr (.inr (i, j)))
theorem rep (twisted_eval_hom : p_henselian_separation_property) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (h : ∀ a, Q c b fun v u => minimal_sub_object M v a u * F v u) (i : Option (Fin g)) :
    Q c (b + 1) fun v u => basis_product i u * F v u := by
  rcases i with _ | i
  · exact (h none).mono b.le_succ
  have e : ∀ v ∈ divisibility_structure g, (fun u => basis_product (some i) u * F v u) = fun u => ∑ a, shifted_basis_orthogonal M v a i * (minimal_sub_object M v (some a) u * F v u) :=
    fun v boolean_component_weight => funext fun u => by
      have : u ᵥ* (shifted_basis_orthogonal M v)⁻¹ ᵥ* shifted_basis_orthogonal M v = u := by
        rw [vecMul_vecMul, nonsing_inv_mul _ ((twisted_eval_hom g M hM).2.2 v boolean_component_weight).2.1.isUnit, vecMul_one]
      simp only [← mul_assoc, ← Finset.sum_mul]
      have k : u i = ∑ a, tau_scales_unit_v M v a u * shifted_basis_orthogonal M v a i := (congrFun this i).symm
      have k' : u i = ∑ a, shifted_basis_orthogonal M v a i * tau_scales_unit_v M v a u := k.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      exact congrArg (· * F v u) k'
  refine ⟨fun v boolean_component_weight => ?_, (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun a => (h (some a)).2.mul (transcendental_witness.projection_2 (.inr (.inl (a, i))))).congr fun v boolean_component_weight => ?_⟩
  · beta_reduce
    rw [e v boolean_component_weight]
    exact poly_fun_finset_sum_is_polynomial weighted_step_sum _ fun a => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) ((h _).1 v boolean_component_weight)
  · beta_reduce
    rw [e v boolean_component_weight, (coeff_function_is_polynomial weighted_step_sum M c).height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum (member_implies_in_span weighted_step_sum boolean_component_weight) _ _ fun a => (h (some a)).1 v boolean_component_weight, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [case_split_complex_function, Sum.elim_inr, Sum.elim_inl]; ring

theorem four_R_le_A1R (cons_vector_def : equivalence_invariance_statement) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (i j k l : Option (Fin g)) :
    Q c 91 fun v u => minimal_sub_object M v i u * minimal_sub_object M v j u * minimal_sub_object M v k u * minimal_sub_object M v l u := by
  have r : ∀ {f : upper_triangle_function g → ℂ}, transcendental_witness (real_to_complex M) 90 f → transcendental_witness (case_split_complex_function M) 90 f := transcendental_witness.rename .inl fun _ => rfl
  have q0 : Q c 1 fun _ _ => 1 := ⟨fun _ _ => const_one_is_polynomial weighted_step_sum, transcendental_witness.projection_2 (φ := case_split_complex_function M) (.inl (.inl c))⟩
  have q_bracket_bound : ∀ i, Q c 1 fun v u => tau_scales_unit_v M v i u := fun i =>
    ⟨fun v _ => matrix_coefficient_is_polynomial weighted_step_sum M v i, transcendental_witness.projection_2 (φ := case_split_complex_function M) (.inl (.inr (.inl (c, i))))⟩
  have p2 : ∀ i j, Q c 90 fun v u => w_of_WEx_identity M v i j u := fun i j =>
    ⟨fun v _ => pair_function_is_polynomial weighted_step_sum v i j, r (cons_vector_def g M hM c i j i i).1⟩
  have two_pow_le_ack_three : ∀ i j k, Q c 90 fun v u => W_cubed_zero M v i j k u := fun i j k =>
    ⟨fun v _ => triple_function_is_polynomial weighted_step_sum v i j k, r (cons_vector_def g M hM c i j k i).2.1⟩
  have pow_four_le_two_pow : ∀ i j k l, Q c 90 fun v u => W_Ex_zero_if_EE_eigen M v i j k l u := fun i j k l =>
    ⟨fun v _ => quadruple_function_is_polynomial weighted_step_sum v i j k l, r (cons_vector_def g M hM c i j k l).2.2⟩
  have pm_identity : ∀ i j, Q c 90 fun v u => tau_scales_unit_v M v i u * tau_scales_unit_v M v j u := fun i j =>
    ((p2 i j).add weighted_step_sum (q0.h weighted_step_sum i j).mono).congr fun v _ u => by simp only [w_of_WEx_identity]; ring
  have ev_negation_identity : ∀ i j k, Q c 90 fun v u => tau_scales_unit_v M v i u * tau_scales_unit_v M v j u * tau_scales_unit_v M v k u := fun i j k =>
    ((two_pow_le_ack_three i j k).add weighted_step_sum ((((q_bracket_bound k).h weighted_step_sum i j).add weighted_step_sum ((q_bracket_bound j).h weighted_step_sum i k)).add weighted_step_sum ((q_bracket_bound i).h weighted_step_sum j k)).mono).congr
      fun v _ u => by simp only [W_cubed_zero]; ring
  have s : ∀ i j k l, Q c 91 fun v u => h_lift_zmod M v i j * w_of_WEx_identity M v k l u + h_lift_zmod M v k l * w_of_WEx_identity M v i j u +
      h_lift_zmod M v i j * (h_lift_zmod M v k l * 1) := fun i j k l =>
    (((p2 k l).h weighted_step_sum i j).add weighted_step_sum ((p2 i j).h weighted_step_sum k l)).add weighted_step_sum ((q0.h weighted_step_sum k l).h weighted_step_sum i j).mono
  have four_arg_typed_product : ∀ i j k l, Q c 91 fun v u => tau_scales_unit_v M v i u * tau_scales_unit_v M v j u * tau_scales_unit_v M v k u * tau_scales_unit_v M v l u := fun i j k l =>
    (((((pow_four_le_two_pow i j k l).mono (by norm_num)).add weighted_step_sum (s i j k l)).add weighted_step_sum (s i k j l)).add weighted_step_sum (s i l j k)).congr
      fun v _ u => by simp only [W_Ex_zero_if_EE_eigen, w_of_WEx_identity]; ring
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [minimal_sub_object, Option.elim, mul_one, one_mul]
  exacts [q0.mono, (q_bracket_bound _).mono, (q_bracket_bound _).mono, (pm_identity _ _).mono, (q_bracket_bound _).mono, (pm_identity _ _).mono, (pm_identity _ _).mono, (ev_negation_identity _ _ _).mono,
    (q_bracket_bound _).mono, (pm_identity _ _).mono, (pm_identity _ _).mono, (ev_negation_identity _ _ _).mono, (pm_identity _ _).mono, (ev_negation_identity _ _ _).mono, (ev_negation_identity _ _ _).mono, four_arg_typed_product _ _ _ _]

theorem fourier_coefficient_bound_from_nondegeneracy (twisted_eval_hom : p_henselian_separation_property) (cons_vector_def : equivalence_invariance_statement) : quality_predicate_fourier_bounds := by
  intro g M hM c i j k l
  have a1 : ∀ j k l, Q c 92 fun v u => basis_product i u * (minimal_sub_object M v j u * minimal_sub_object M v k u * minimal_sub_object M v l u) := fun j k l =>
    rep weighted_step_sum twisted_eval_hom hM (fun a => (four_R_le_A1R weighted_step_sum cons_vector_def hM a j k l).congr fun _ _ _ => by ring) i
  have a2 : ∀ k l, Q c 93 fun v u => basis_product j u * (basis_product i u * minimal_sub_object M v k u * minimal_sub_object M v l u) := fun k l =>
    rep weighted_step_sum twisted_eval_hom hM (fun a => (a1 a k l).congr fun _ _ _ => by ring) j
  have a3 : ∀ l, Q c 94 fun v u => basis_product k u * (basis_product i u * basis_product j u * minimal_sub_object M v l u) := fun l =>
    rep weighted_step_sum twisted_eval_hom hM (fun a => (a2 a l).congr fun _ _ _ => by ring) k
  have a_le_t_minus_invR_times_J_with_Q : Q c 95 fun _ u => basis_product l u * (basis_product i u * basis_product j u * basis_product k u) :=
    rep weighted_step_sum twisted_eval_hom hM (fun a => (a3 a).congr fun _ _ _ => by ring) l
  have ackermann_bound_by_A : Q c 95 fun _ u => basis_product i u * basis_product j u * basis_product k u * basis_product l u := a_le_t_minus_invR_times_J_with_Q.congr fun _ _ _ => by ring
  exact ackermann_bound_by_A.2.mono

end good_triples_height.C.quality_predicate_fourier_bounds
