module
public import Proofs.crt_measure_norm_bounds
public import Proofs.product_modulus_lift
public import Proofs.measure_discrepancy
public import Proofs.perturbed_vector_bound
public import Proofs.crt_measurable_constructions
public import Proofs.division_crt_measurable
public import Proofs.bounding_constant_existence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {scaled_ker_projection : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc scaled_ker_projection (q α) (S α).iterative_join}
  {p : transcendental_witness L} {s : σ → ℝ} {cS : ℕ}

theorem construction_field_galois_approximation (ST : auxiliary_structure_for_main_construction w sc g scaled_ker_projection S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (h_finset_property : NumberField.house (π : L) ≤ sc.T) (hW : w.supported_by_K_only ^ 10 ≤ sc.T) {theta_value : σ → Type} [∀ α, Fintype (theta_value α)]
    (X : saturation_set → ∀ α, uniform_ball w.D (q α)) (Rx : saturation_set → ∀ α, theta_value α) (U : saturation_set → ∀ α, uniform_ball w.D (ST.exponent_bound α))
    (V₀ : saturation_set → ∀ _ : σ, uniform_ball w.D (ST.h ^ 2)) (H : saturation_set → ∀ _ : σ, uniform_ball w.D ST.h)
    (Lt : saturation_set → ∀ α, uniform_ball w.D (ST.D α)) (Y₀ : saturation_set → ∀ α, uniform_ball w.D (ST.D α))
    (boolean_component_weight : proper_analytic_action_data (pair_height_add (pair_height_add X Rx) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H Lt))) Y₀))) :
    let local_index_type := combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := adjust_X_mod_q (w.ext_galois_basis scaled_ker_projection) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U local_index_type
    let U₀ : saturation_set → ∀ α, uniform_ball w.D (ST.exponent_bound α) := fun ω α =>
      U ω α - basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (ST.exponent_bound α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (local_index_type ω α))
    proper_analytic_action_data (fun ω α => (Z ω α, U₀ ω α, local_index_type ω α)) ∧ proper_analytic_action_data U₀ ∧
      (∀ α, measurable_wrt (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, local_index_type ω α))) ∧
      (∀ α, proper_analytic_action_data (pair_height_add (fun ω => X ω α) (fun ω => local_index_type ω α))) ∧
      ∀ α, probability_x (fun ω => w.twisted_module_map scaled_ker_projection (fun ω => X ω α) ω ≠
        w.twisted_module_map scaled_ker_projection (fun ω => Z ω α) ω + w.twisted_module_map scaled_ker_projection (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro local_index_type Z U₀
  have hT : proper_analytic_action_data (fun ω α => (Z ω α, U₀ ω α, local_index_type ω α)) :=
    crt_injectivity_measurable_constructions.measurable_triple_construction (w.ext_galois_basis scaled_ker_projection) π X Rx U V₀ H Lt Y₀ boolean_component_weight
  have hXY : proper_analytic_action_data (fun ω α => (X ω α, local_index_type ω α)) := crt_injectivity_measurable_constructions.measurable_pair_construction X Rx U V₀ H Lt Y₀ boolean_component_weight
  have forall_m_in_finset_icc : proper_analytic_action_data U := independent_family_measure.joint_valid_implies_component_valid (independent_family_measure.joint_valid_implies_component_valid (independent_family_measure.pairwise_indep_proj_right boolean_component_weight))
  have k : ∀ ω α, X ω α = Z ω α + basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (q α) (inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (U ω α)) -
      basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (q α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (local_index_type ω α)) := by
    intro ω α
    simp only [Z, adjust_X_mod_q]
    ring
  refine ⟨hT, ?_, ?_, fun α => (indep_pi_iff.1 hXY).1 α, ?_⟩
  · let e : (∀ α, uniform_ball w.D (q α) × uniform_ball w.D (ST.exponent_bound α) × uniform_ball w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, uniform_ball w.D (ST.exponent_bound α)) × (∀ α, uniform_ball w.D (q α) × uniform_ball w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact independent_family_measure.joint_valid_implies_component_valid (independent_family_measure.equiv_preserves_valid_config hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, S_maps_basis_into_U, teichmuller_lift_one_teichmuller_lift_aggregation⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (ST.exponent_bound α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (local_index_type ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (ST.exponent_bound α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (local_index_type ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, S_maps_basis_into_U, teichmuller_lift_one_teichmuller_lift_aggregation]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, teichmuller_lift_one_teichmuller_lift_aggregation]
  · intro α
    obtain ⟨B, hB, hnum⟩ := bounding_constant_existence.existence_of_bounding_constant_bounding_constant_existence ST h_finset_property hW α
    have proper_analytic_2 : proper_analytic_action_data (fun ω => Z ω α) := independent_family_measure.joint_valid_implies_component_valid ((indep_pi_iff.1 hT).1 α)
    have weak_diff_bound : proper_analytic_action_data (fun ω => U ω α) := (indep_pi_iff.1 forall_m_in_finset_icc).1 α
    exact le_trans (measure_discrepancy_bounds.measure_bound_for_coordinate_mismatch (w.ext_galois_basis scaled_ker_projection) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (local_index_type ω α)) proper_analytic_2 weak_diff_bound (fun ω => k ω α)
      (fun ω => hB (local_index_type ω α))) hnum

theorem and_collision_bound (ST : auxiliary_structure_for_main_construction w sc g scaled_ker_projection S hi q J p s cS) {theta_value : σ → Type} [∀ α, Fintype (theta_value α)]
    (X : saturation_set → ∀ α, uniform_ball w.D (q α)) (Rx : saturation_set → ∀ α, theta_value α) (U : saturation_set → ∀ α, uniform_ball w.D (ST.exponent_bound α))
    (V₀ : saturation_set → ∀ _ : σ, uniform_ball w.D (ST.h ^ 2)) (H : saturation_set → ∀ _ : σ, uniform_ball w.D ST.h)
    (Lt : saturation_set → ∀ α, uniform_ball w.D (ST.D α)) (Y₀ : saturation_set → ∀ α, uniform_ball w.D (ST.D α))
    (boolean_component_weight : proper_analytic_action_data (pair_height_add (pair_height_add X Rx) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H Lt))) Y₀))) :
    proper_analytic_action_data (combine_zmod_components ST V₀ H Lt) ∧ ∀ α, probability_x (fun ω => add_W_to_mod_DH2 (fun _ => ST.h) ST.D
      (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ combine_zmod_components ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : proper_analytic_action_data (pair_height_add U (pair_height_add V₀ (pair_height_add H Lt))) := independent_family_measure.joint_valid_implies_component_valid (independent_family_measure.pairwise_indep_proj_right boolean_component_weight)
  refine ⟨crt_injectivity_measurable_constructions.zmod_combination_measurable (n := ST.D) hG, fun α => ?_⟩
  have orthogonal_nilpotent_hyp : proper_analytic_action_data H := independent_family_measure.joint_valid_implies_component_valid (independent_family_measure.pairwise_indep_proj_right (independent_family_measure.pairwise_indep_proj_right hG))
  have hH : proper_analytic_action_data (fun ω => H ω α) := (indep_pi_iff.1 orthogonal_nilpotent_hyp).1 α
  have hb := measure_discrepancy_bounds.modular_combination_discrepancy_bound (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem with_pi_and_fiber_bound (ST : auxiliary_structure_for_main_construction w sc g scaled_ker_projection S hi q J p s cS) {π : 𝓞 L} {theta_value : σ → Type}
    [∀ α, Fintype (theta_value α)] (X : saturation_set → ∀ α, uniform_ball w.D (q α)) (Rx : saturation_set → ∀ α, theta_value α)
    (U : saturation_set → ∀ α, uniform_ball w.D (ST.exponent_bound α)) (V₀ : saturation_set → ∀ _ : σ, uniform_ball w.D (ST.h ^ 2))
    (H : saturation_set → ∀ _ : σ, uniform_ball w.D ST.h) (Lt : saturation_set → ∀ α, uniform_ball w.D (ST.D α)) (Y₀ : saturation_set → ∀ α, uniform_ball w.D (ST.D α))
    (boolean_component_weight : proper_analytic_action_data (pair_height_add (pair_height_add X Rx) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H Lt))) Y₀))) (equiv_relabeling : equiv_relabeling_as_monodromy_matrix)
    (map_homogeneous_eq : loc_action equiv_relabeling (adjust_X_mod_q (w.ext_galois_basis scaled_ker_projection) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U
        (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀)) =
      adjust_X_mod_q (w.ext_galois_basis scaled_ker_projection) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀))
    (phi_u : loc_action equiv_relabeling U = U)
    (sigma_exists : loc_action equiv_relabeling (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀) = combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀)
    (sigma_y_prime_eq : loc_action equiv_relabeling (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) =
      add_W_to_mod_DH2 (fun _ => ST.h) ST.D (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀)) :
    proper_analytic_action_data (fun ω α => (X ω α, combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, probability_x (fun ω => loc_action equiv_relabeling X ω α ≠ w.elementary_row_map scaled_ker_projection (fun ω => X ω α)
        (fun ω => -(π * w.twisted_module_map scaled_ker_projection (fun ω => combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨crt_injectivity_measurable_constructions.product_process_measurable X Rx U V₀ H Lt Y₀ boolean_component_weight, fun α => ?_⟩
  have h_proper_analytic_21 : proper_analytic_action_data (fun ω => combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    independent_family_measure.pairwise_indep_proj_right ((indep_pi_iff.1 (crt_injectivity_measurable_constructions.measurable_pair_construction X Rx U V₀ H Lt Y₀ boolean_component_weight)).1 α)
  set local_index_type := combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ with h_aeval_eq_y
  set W := combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := adjust_X_mod_q (w.ext_galois_basis scaled_ker_projection) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U local_index_type with one_point_weighted_sum_probabilistic_independence_bounds
  have k : ∀ ω, X ω α = Z ω α + basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (q α) (inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (U ω α)) -
      basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (q α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (local_index_type ω α)) := by
    intro ω
    rw [one_point_weighted_sum_probabilistic_independence_bounds]
    simp only [adjust_X_mod_q]
    ring
  have hX' : ∀ ω, loc_action equiv_relabeling X ω α = X ω α + basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (q α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (local_index_type ω α)) -
      basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (q α) (π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection)
        (fun j => local_index_type ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (equiv_relabeling.1.symm ω) α = Z ω α := congrFun (congrFun map_homogeneous_eq ω) α
    have S_maps_basis_into_U : U (equiv_relabeling.1.symm ω) α = U ω α := congrFun (congrFun phi_u ω) α
    have teichmuller_lift_one_teichmuller_lift_aggregation : local_index_type (equiv_relabeling.1.symm ω) α = fun j => local_index_type ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun sigma_y_prime_eq ω) α
    show X (equiv_relabeling.1.symm ω) α = _
    rw [k (equiv_relabeling.1.symm ω), eZ, S_maps_basis_into_U, teichmuller_lift_one_teichmuller_lift_aggregation, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := measure_discrepancy_bounds.perturbed_vector_nonvanishing_bound (w.ext_galois_basis scaled_ker_projection) π (X := fun ω => X ω α) (X' := fun ω => loc_action equiv_relabeling X ω α)
    (Y := fun ω => local_index_type ω α) (W := fun ω => W ω α) h_proper_analytic_21 hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end additive_combinatorics_sieve.Field.field_galois_approximation
