module
public import Proofs.restricted_function_eval
import Proofs.approximation_existence
import Proofs.zmod_surjection_bounds_2
import Proofs.independent_family_props
import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace matrix_transformed_family_decomposition

theorem none_decomposition (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (ω : product_finite_type) :
    E.matrix_transformed_family (option_matrix μ) r X none ω = E.lift_to_power r (X none) ω := by
  simp [main_structure_spectral_character_approximation.matrix_transformed_family, option_matrix, Fintype.sum_option]

theorem some_decomposition (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (k : μ) (ω : product_finite_type) :
    E.matrix_transformed_family (option_matrix μ) r X (some k) ω = E.lift_to_power r (X none) ω + E.lift_to_power r (X (some k)) ω := by
  simp [main_structure_spectral_character_approximation.matrix_transformed_family, option_matrix, Fintype.sum_option]

end matrix_transformed_family_decomposition

open matrix_transformed_family_decomposition

theorem top : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    ∃ W : Option (Fin F.M) → product_finite_type → vec_mod_q E.w.D E.top, E.family_independence W ∧
      (∀ i, probability_x (fun ω => E.lift_to_power (2 * F.r) (W i) ω ≠ E.matrix_transformed_family (option_matrix (Fin F.M)) (2 * F.r) F.select_vector i ω) ≤
        E.sc.τ / 16) ∧
      ∀ j, probability_x (fun ω => E.lift_to_power (2 * F.r) (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) ω ≠ E.lift_to_power (2 * F.r) (W (some j)) ω) ≤
        E.sc.τ / 8 := by
  classical
  obtain ⟨c₁, h₁⟩ := approximation_existence_and_bounds.lift_top_x (L := L)
  obtain ⟨c₂, h₂⟩ := existence_of_constants (L := L)
  obtain ⟨c₃, h₃⟩ := reduce_sum_of_boxes_modulus_with_error (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (by omega)
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (by omega)
  obtain ⟨-, depth_bound_hypothesis, -, -⟩ := h₂ E h_prob_indep_bound_5 F
  have h_height_data : ∀ i, E.good_norm_condition F.m (2 * F.r) (F.select_dimension i) := by
    intro i
    cases i with
    | none => exact depth_bound_hypothesis F.q (by simp)
    | some _ => exact depth_bound_hypothesis F.q₁ (by simp)
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hr : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
    have h2 := F.m_le_z
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (2 : ℝ) * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hZ2 (by linarith)
    push_cast
    linarith
  obtain ⟨-, -, -, filtered_submodule_zero⟩ := vector_properties F
  obtain ⟨is_bounded_element_bounded_integer_matrix_constructions, hXs, h_bounded_result⟩ := h₁ E h_approx_condition F.m (2 * F.r) F.select_dimension F.select_vector hr h_height_data filtered_submodule_zero
  obtain ⟨hW, hWr⟩ := approximation_existence_and_bounds.matrix_linear_combination_preserves_structure E (option_matrix (Fin F.M)) is_bounded_element_bounded_integer_matrix_constructions (Or.inr rfl) hXs
  have key : ∀ i ω, E.lift_to_power (2 * F.r) (fun ω => ∑ j, option_matrix (Fin F.M) i j • is_bounded_element_bounded_integer_matrix_constructions j ω) ω =
      E.matrix_transformed_family (option_matrix (Fin F.M)) (2 * F.r) is_bounded_element_bounded_integer_matrix_constructions i ω := fun i ω => congrFun (hWr (2 * F.r) hr i) ω
  have hτ : 0 ≤ E.sc.τ / 32 := (modular_update_probability.nonneg_modular_update_probability _).trans (h_bounded_result none)
  refine ⟨fun i ω => ∑ j, option_matrix (Fin F.M) i j • is_bounded_element_bounded_integer_matrix_constructions j ω, hW, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    simp only [key]
    cases i with
    | none =>
      simp only [none_decomposition]
      linarith [h_bounded_result none]
    | some k =>
      simp only [some_decomposition]
      refine (modular_update_probability.measure_subadditivity_union (B := fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions none) ω ≠ E.lift_to_power (2 * F.r) (F.select_vector none) ω)
        (C := fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions (some k)) ω ≠ E.lift_to_power (2 * F.r) (F.select_vector (some k)) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        push_neg at h1 h2
        exact h3 (by rw [h1, h2])
      · linarith [h_bounded_result none, h_bounded_result (some k)]
  · beta_reduce
    simp only [key, some_decomposition]
    have hq₁ : F.q₁ * E.Υ ≤ F.q := by
      rw [F.q₁_eq]
      exact Nat.div_mul_le_self _ _
    have hU : uniform_random_variable (fun o => (F.X o, F.is_bounded_element_bounded_integer_matrix_constructions j o)) := by
      let f : (vec_mod_q E.w.D F.q × (Fin F.M → vec_mod_q E.w.D F.q₁)) →+ (vec_mod_q E.w.D F.q × vec_mod_q E.w.D F.q₁) :=
        AddMonoidHom.prodMap (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => vec_mod_q E.w.D F.q₁) j)
      have hs : Function.Surjective f := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
      exact uniform_random_variable.comp F.unit_interval_measure (surjective_add_hom_is_measurable f hs)
    have h_discrepancy_bound := (h₃ E w_unipotent (2 * F.r) F.q F.q₁ F.X (F.is_bounded_element_bounded_integer_matrix_constructions j) hU hq₁).2
    have etale_lifting_3 : probability_x (fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions none) ω ≠ E.lift_to_power (2 * F.r) F.X ω) ≤ E.sc.τ / 32 := h_bounded_result none
    have p_adic_instances : probability_x (fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions (some j)) ω ≠ E.lift_to_power (2 * F.r) (F.is_bounded_element_bounded_integer_matrix_constructions j) ω) ≤ E.sc.τ / 32 :=
      h_bounded_result (some j)
    have hC : probability_x (fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions none) ω ≠ E.lift_to_power (2 * F.r) F.X ω ∨
        E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions (some j)) ω ≠ E.lift_to_power (2 * F.r) (F.is_bounded_element_bounded_integer_matrix_constructions j) ω) ≤ E.sc.τ / 32 + E.sc.τ / 32 := by
      refine (modular_update_probability.measure_subadditivity_union (B := fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions none) ω ≠ E.lift_to_power (2 * F.r) F.X ω)
        (C := fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions (some j)) ω ≠ E.lift_to_power (2 * F.r) (F.is_bounded_element_bounded_integer_matrix_constructions j) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        rcases h3 with h3 | h3
        · exact h1 h3
        · exact h2 h3
      · linarith
    refine (modular_update_probability.measure_subadditivity_union (B := fun ω => E.lift_to_power (2 * F.r) (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) ω ≠
        E.lift_to_power (2 * F.r) F.X ω + E.lift_to_power (2 * F.r) (F.is_bounded_element_bounded_integer_matrix_constructions j) ω)
        (C := fun ω => E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions none) ω ≠ E.lift_to_power (2 * F.r) F.X ω ∨
          E.lift_to_power (2 * F.r) (is_bounded_element_bounded_integer_matrix_constructions (some j)) ω ≠ E.lift_to_power (2 * F.r) (F.is_bounded_element_bounded_integer_matrix_constructions j) ω) ?_).trans ?_
    · intro ω h1 h2 h3
      push_neg at h1 h2
      apply h3
      rw [h1, h2.1, h2.2]
    · linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality

end
