module
public import Proofs.restricted_function_eval
public import Proofs.zmod_surjection_bounds_2
public import Proofs.modular_reduction_crt
public import Proofs.event_probability_bounds
public import Proofs.uniform_random_var_equiv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.discriminant_weighted_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def swap_prod_left (α β γ : Type) : α × β × γ ≃ β × α × γ :=
  (Equiv.prodAssoc α β γ).symm.trans ((Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)).trans
    (Equiv.prodAssoc β α γ))

theorem exists_good_evaluation : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, ∀ j : Fin F.M,
    ∃ Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ (2 * F.r)),
      uniform_random_variable (fun ω => ((fun _ : Unit => Ê ω), (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω))) ∧
      probability_x (fun ω => Ê ω ≠ E.lift_to_power (2 * F.r) (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c₁, h_intro_55⟩ := reduce_single_box_modulus_with_error (L := L)
  obtain ⟨c₂, h_extend_w⟩ := reduce_sum_of_boxes_modulus_with_error (L := L)
  obtain ⟨c₃, unit_factorization_2⟩ := existence_of_constants (L := L)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE F j
  obtain ⟨-, depth_bound_hypothesis, -, -⟩ := unit_factorization_2 E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) F
  have hs₁ : E.P ^ (2 * F.r) * E.Υ ^ 2 ≤ F.q₁ := (depth_bound_hypothesis F.q₁ (by simp)).2.1
  let e : vec_mod_q E.w.D F.q × (Fin F.M → vec_mod_q E.w.D F.q₁) ≃
      vec_mod_q E.w.D F.q₁ × (vec_mod_q E.w.D F.q × ({i : Fin F.M // i ≠ j} → vec_mod_q E.w.D F.q₁)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun _ => vec_mod_q E.w.D F.q₁)).trans
      (swap_prod_left _ _ _)
  have j_le_vj : uniform_random_variable (fun ω => (F.is_bounded_element_bounded_integer_matrix_constructions j ω, (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω))) := independent_family_measure.indep_equiv_map F.unit_interval_measure e
  obtain ⟨convolution_arg_2, encoding_bound, combined_to_right_projection⟩ := h_intro_55 E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) (2 * F.r) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω)) j_le_vj hs₁
  let e₂ : vec_mod_q E.w.D F.q₁ × (vec_mod_q E.w.D F.q × ({i : Fin F.M // i ≠ j} → vec_mod_q E.w.D F.q₁)) ≃
      (vec_mod_q E.w.D F.q × vec_mod_q E.w.D F.q₁) × ({i : Fin F.M // i ≠ j} → vec_mod_q E.w.D F.q₁) :=
    (swap_prod_left _ _ _).trans (Equiv.prodAssoc _ _ _).symm
  have h_proper_analytic_10 : uniform_random_variable (fun ω => (F.X ω, F.is_bounded_element_bounded_integer_matrix_constructions j ω)) :=
    independent_family_measure.indep_fst (E := fun ω => (F.X ω, F.is_bounded_element_bounded_integer_matrix_constructions j ω))
      (E' := fun ω => fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω) (independent_family_measure.indep_equiv_map j_le_vj e₂)
  have hq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have h_projection := (h_extend_w E (valid_encoding_structure_conditional_midpoint_protocol.mono (by simp) hE) (2 * F.r) F.q F.q₁ F.X (F.is_bounded_element_bounded_integer_matrix_constructions j) h_proper_analytic_10 hq).2
  let κ : vec_mod_q E.w.D F.q × ({i : Fin F.M // i ≠ j} → vec_mod_q E.w.D F.q₁) → vec_mod_q E.w.D (E.P ^ (2 * F.r)) :=
    fun v d => (((v.1 d).val : ℤ) : ZMod (E.P ^ (2 * F.r)))
  have hres : (fun ω => convolution_arg_2 ω + E.lift_to_power (2 * F.r) F.X ω) = fun ω => convolution_arg_2 ω + κ (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω) := by
    funext ω
    congr 1
    funext d
    exact modular_reduction_crt_lift.reduce_mod_cast E (2 * F.r) F.X ω d
  refine ⟨fun ω => convolution_arg_2 ω + E.lift_to_power (2 * F.r) F.X ω, ?_, ?_⟩
  · have h1 := uniform_random_variable.add_shift (E := convolution_arg_2) (E' := fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω)) encoding_bound κ
    have h2 : uniform_random_variable (shifted_pair (fun ω => convolution_arg_2 ω + E.lift_to_power (2 * F.r) F.X ω)
        (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.is_bounded_element_bounded_integer_matrix_constructions i.1 ω))) := by
      rw [hres]
      exact h1
    exact independent_family_measure.indep_equiv_map h2 (Equiv.prodCongr (Equiv.funUnique Unit _).symm (Equiv.refl _))
  · have hτ : 0 ≤ E.sc.τ := E.sc.tau_positive_2.le
    refine (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union (B := fun ω => convolution_arg_2 ω ≠ E.lift_to_power (2 * F.r) (F.is_bounded_element_bounded_integer_matrix_constructions j) ω)
      (C := fun ω => E.lift_to_power (2 * F.r) (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) ω ≠
        E.lift_to_power (2 * F.r) F.X ω + E.lift_to_power (2 * F.r) (F.is_bounded_element_bounded_integer_matrix_constructions j) ω) fun ω hB hC hA => hA ?_).trans ?_
    · linarith [combined_to_right_projection, h_projection]
    · rw [not_not] at hB hC
      beta_reduce
      rw [hB, hC, add_comm]

end spectral_character_approximation.main_structure_spectral_character_approximation.discriminant_weighted_bounds

end
