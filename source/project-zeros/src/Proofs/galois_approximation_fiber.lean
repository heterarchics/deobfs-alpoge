module
public import Proofs.crt_measure_norm_bounds
public import Proofs.product_modulus_lift
public import Proofs.measure_discrepancy_bounds
public import Proofs.perturbed_modular_bound
public import Proofs.measurable_pair_construction
public import Proofs.division_crt_measurable
public import Proofs.bounding_constant_existence

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join}
  {p : place_type_measure_minkowski_constructions L} {s : σ → ℝ} {cS : ℕ}

theorem main_conclusion_truncated (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (h_finset_property : NumberField.house (π : L) ≤ sc.T) (hW : w.supported_by_K_only ^ 10 ≤ sc.T) {theta_value : σ → Type} [∀ α, Fintype (theta_value α)]
    (X : product_finite_type → ∀ α, vec_mod_q w.D (q α)) (Rx : product_finite_type → ∀ α, theta_value α) (U : product_finite_type → ∀ α, vec_mod_q w.D (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, vec_mod_q w.D (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, vec_mod_q w.D ST.h)
    (Lt : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α)) (Y₀ : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α))
    (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt))) Y₀))) :
    let divisibility_witness := combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := adjust_X_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U divisibility_witness
    let U₀ : product_finite_type → ∀ α, vec_mod_q w.D (ST.exponent_bound α) := fun ω α =>
      U ω α - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω α))
    uniform_random_variable (fun ω α => (Z ω α, U₀ ω α, divisibility_witness ω α)) ∧ uniform_random_variable U₀ ∧
      (∀ α, measurable_wrt (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, divisibility_witness ω α))) ∧
      (∀ α, uniform_random_variable (shifted_pair (fun ω => X ω α) (fun ω => divisibility_witness ω α))) ∧
      ∀ α, probability_x (fun ω => w.twisted_module_map approximation_step_frobenius_approximation_convergence (fun ω => X ω α) ω ≠
        w.twisted_module_map approximation_step_frobenius_approximation_convergence (fun ω => Z ω α) ω + w.twisted_module_map approximation_step_frobenius_approximation_convergence (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro divisibility_witness Z U₀
  have hT : uniform_random_variable (fun ω α => (Z ω α, U₀ ω α, divisibility_witness ω α)) :=
    crt_injectivity_measurable_constructions.lift_u_component (w.basis_poly_term approximation_step_frobenius_approximation_convergence) π X Rx U V₀ H Lt Y₀ boolean_component_weight
  have hXY : uniform_random_variable (fun ω α => (X ω α, divisibility_witness ω α)) := crt_injectivity_measurable_constructions.lift_v0_component X Rx U V₀ H Lt Y₀ boolean_component_weight
  have forall_m_in_finset_icc : uniform_random_variable U := independent_family_measure.indep_fst (independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd boolean_component_weight))
  have k : ∀ ω α, X ω α = Z ω α + basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (U ω α)) -
      basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω α)) := by
    intro ω α
    simp only [Z, adjust_X_mod_q]
    ring
  refine ⟨hT, ?_, ?_, fun α => (indep_pi_iff.1 hXY).1 α, ?_⟩
  · let e : (∀ α, vec_mod_q w.D (q α) × vec_mod_q w.D (ST.exponent_bound α) × vec_mod_q w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, vec_mod_q w.D (ST.exponent_bound α)) × (∀ α, vec_mod_q w.D (q α) × vec_mod_q w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, teichmuller_lift_one_teichmuller_lift_aggregation]
  · intro α
    obtain ⟨B, hB, hnum⟩ := bounding_constant_existence.existence_of_bounding_constant_bounding_constant_existence ST h_finset_property hW α
    have proper_analytic : uniform_random_variable (fun ω => Z ω α) := independent_family_measure.indep_fst ((indep_pi_iff.1 hT).1 α)
    have weak_diff_bound : uniform_random_variable (fun ω => U ω α) := (indep_pi_iff.1 forall_m_in_finset_icc).1 α
    exact le_trans (measure_discrepancy_bounds.measure_bound_for_coordinate_mismatch (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω α)) proper_analytic weak_diff_bound (fun ω => k ω α)
      (fun ω => hB (divisibility_witness ω α))) hnum

theorem main_density_bound (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) {theta_value : σ → Type} [∀ α, Fintype (theta_value α)]
    (X : product_finite_type → ∀ α, vec_mod_q w.D (q α)) (Rx : product_finite_type → ∀ α, theta_value α) (U : product_finite_type → ∀ α, vec_mod_q w.D (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, vec_mod_q w.D (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, vec_mod_q w.D ST.h)
    (Lt : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α)) (Y₀ : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α))
    (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt))) Y₀))) :
    uniform_random_variable (combine_zmod_components ST V₀ H Lt) ∧ ∀ α, probability_x (fun ω => add_W_to_mod_DH2 (fun _ => ST.h) ST.D
      (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ combine_zmod_components ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : uniform_random_variable (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt))) := independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd boolean_component_weight)
  refine ⟨crt_injectivity_measurable_constructions.zmod_combination_measurable (n := ST.D) hG, fun α => ?_⟩
  have orthogonal_nilpotent_hyp : uniform_random_variable H := independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd (independent_family_measure.pair_independent_snd hG))
  have hH : uniform_random_variable (fun ω => H ω α) := (indep_pi_iff.1 orthogonal_nilpotent_hyp).1 α
  have hb := measure_discrepancy_bounds.modular_combination_discrepancy_bound (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem with_pi_and_fiber_bound (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) {π : 𝓞 L} {theta_value : σ → Type}
    [∀ α, Fintype (theta_value α)] (X : product_finite_type → ∀ α, vec_mod_q w.D (q α)) (Rx : product_finite_type → ∀ α, theta_value α)
    (U : product_finite_type → ∀ α, vec_mod_q w.D (ST.exponent_bound α)) (V₀ : product_finite_type → ∀ _ : σ, vec_mod_q w.D (ST.h ^ 2))
    (H : product_finite_type → ∀ _ : σ, vec_mod_q w.D ST.h) (Lt : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α)) (Y₀ : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α))
    (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt))) Y₀))) (equiv_relabeling : equiv_relabeling_as_monodromy_matrix)
    (map_homogeneous_eq : loc_action equiv_relabeling (adjust_X_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U
        (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀)) =
      adjust_X_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀))
    (phi_u : loc_action equiv_relabeling U = U)
    (sigma_exists : loc_action equiv_relabeling (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀) = combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀)
    (sigma_y_prime_eq : loc_action equiv_relabeling (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) =
      add_W_to_mod_DH2 (fun _ => ST.h) ST.D (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀)) :
    uniform_random_variable (fun ω α => (X ω α, combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, probability_x (fun ω => loc_action equiv_relabeling X ω α ≠ w.elementary_row_map approximation_step_frobenius_approximation_convergence (fun ω => X ω α)
        (fun ω => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence (fun ω => combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨crt_injectivity_measurable_constructions.lift_hl_component X Rx U V₀ H Lt Y₀ boolean_component_weight, fun α => ?_⟩
  have h_proper_analytic_39 : uniform_random_variable (fun ω => combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    independent_family_measure.pair_independent_snd ((indep_pi_iff.1 (crt_injectivity_measurable_constructions.lift_v0_component X Rx U V₀ H Lt Y₀ boolean_component_weight)).1 α)
  set divisibility_witness := combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ with h_aeval_eq_y
  set W := combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := adjust_X_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U divisibility_witness with one_point_weighted_sum_probabilistic_independence_bounds
  have k : ∀ ω, X ω α = Z ω α + basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (U ω α)) -
      basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω α)) := by
    intro ω
    rw [one_point_weighted_sum_probabilistic_independence_bounds]
    simp only [adjust_X_mod_q]
    ring
  have hX' : ∀ ω, loc_action equiv_relabeling X ω α = X ω α + basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω α)) -
      basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence)
        (fun j => divisibility_witness ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (equiv_relabeling.1.symm ω) α = Z ω α := congrFun (congrFun map_homogeneous_eq ω) α
    have C_eps_plus_T_pow_plus_r2_term_plus_exp : U (equiv_relabeling.1.symm ω) α = U ω α := congrFun (congrFun phi_u ω) α
    have teichmuller_lift_one_teichmuller_lift_aggregation : divisibility_witness (equiv_relabeling.1.symm ω) α = fun j => divisibility_witness ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun sigma_y_prime_eq ω) α
    show X (equiv_relabeling.1.symm ω) α = _
    rw [k (equiv_relabeling.1.symm ω), eZ, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := measure_discrepancy_bounds.perturbed_vector_nonvanishing_bound (w.basis_poly_term approximation_step_frobenius_approximation_convergence) π (X := fun ω => X ω α) (X' := fun ω => loc_action equiv_relabeling X ω α)
    (Y := fun ω => divisibility_witness ω α) (W := fun ω => W ω α) h_proper_analytic_39 hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end additive_combinatorics_sieve.Field.field_galois_approximation
