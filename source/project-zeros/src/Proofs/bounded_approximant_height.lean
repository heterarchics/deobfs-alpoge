module

public import Proofs.filtration_measure_construction
public import Proofs.symmetric_approximation_bound
public import Proofs.diophantine_approximation_stability
public import Proofs.energy_residual_bounds
public import Proofs.modular_reduction_crt
public import Proofs.bounded_approximant_exists
public import Proofs.finprod_independent_family
public import Proofs.kernel_equivariance_local
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.bounded_approximant_coordinate_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_decomposition_bounded_approximant_coordinate_decomposition (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10) (o : product_finite_type) (c : E.w.D) :
    (F.X.X 0 o c).val = F.S.Ω * (F.X.V o c).val + (F.X.select_vector o c).val := by
  have h_subset_orbit : (F.X.select_vector o c).val < F.S.Ω := ZMod.val_lt _
  have hV : (F.X.V o c).val < F.S.max_power_def := ZMod.val_lt _
  have hlt : F.S.Ω * (F.X.V o c).val + (F.X.select_vector o c).val < F.S.N 0 := by
    rw [modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.S_N_zero_eq_omega]
    nlinarith
  have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.select_vector o c).val : ℕ) : ZMod (F.S.N 0)) := by
    simp [modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.X, modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.local_coefficient, modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.T,
      modular_action_structure.modular_frame_parameters.prop_to_sign]
  rw [hX, ZMod.val_natCast_of_lt hlt]

theorem height_bound_exists_bounded_approximant_coordinate_decomposition : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      inner_product_form (E.S.residual_map F.B) (E.S.residual_map (kernel_quotient_path_construction E.w.W F.X.V)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k', c₁, h₁⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.main_approximation_theorem_diophantine_approximation_main_10 (L := L) 6 k
  obtain ⟨c₂, h₂⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) 6
  obtain ⟨c₃, h₃⟩ := existence_of_bounded_approximant_bounded_approximant_coordinate_decomposition (L := L)
  refine ⟨k', max c₁ (max c₂ c₃), fun E hE F hR => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, -, -, hVn, -, -⟩ := h₃ E lie_adj_intertwining F
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have h_proper_analytic_2 : uniform_random_variable (shifted_pair F.X.select_vector F.X.V) := by
    let f : vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+ vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact uniform_random_variable.comp F.X.unit_interval_measure (surjective_add_hom_is_measurable f hf)
  have hV : uniform_random_variable F.X.V := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_analytic_2).2.1
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → vec_mod_q E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+
        vec_mod_q E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact uniform_random_variable.comp h (surjective_add_hom_is_measurable g hg)
  have : NeZero (E.P ^ F.r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ F.r ∣ F.S.Ω := by
    unfold modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.Ω
    rw [F.theta_projection_eigenvalue, F.r_eq]
    exact dvd_mul_right _ _
  have h_omega_ne_zero : ((F.S.Ω : ℕ) : ZMod (E.P ^ F.r)) = 0 := (CharP.cast_eq_zero_iff (ZMod (E.P ^ F.r)) _ _).2 hdvd
  have hres : ∀ o, E.lift_to_power F.r (F.X.X 0) o = E.lift_to_power F.r F.X.select_vector o := fun o => by
    funext j
    rw [modular_reduction_crt_lift.reduce_mod_cast, modular_reduction_crt_lift.reduce_mod_cast, coordinate_decomposition_bounded_approximant_coordinate_decomposition E F o j]
    push_cast
    rw [h_omega_ne_zero, zero_mul, zero_add]
  have h_proper_analytic_38 : uniform_random_variable (fun ω => ((fun _ : Unit => E.lift_to_power F.r (F.X.X 0) ω), F.X.V ω)) := by
    have h0 : uniform_random_variable (shifted_pair (E.lift_to_power F.r F.X.select_vector) F.X.V) :=
      modular_reduction_crt_lift.preservation_under E F.r hdvd F.X.select_vector F.X.V h_proper_analytic_2
    let f : vec_mod_q E.w.D (E.P ^ F.r) × vec_mod_q E.w.D F.S.max_power_def →+ (Unit → vec_mod_q E.w.D (E.P ^ F.r)) × vec_mod_q E.w.D F.S.max_power_def :=
      { toFun := fun p => (fun _ => p.1, p.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨(y.1 (), y.2), Prod.ext (funext fun _ => rfl) rfl⟩
    have e : (fun ω => ((fun _ : Unit => E.lift_to_power F.r (F.X.X 0) ω), F.X.V ω)) =
        fun ω => f (shifted_pair (E.lift_to_power F.r F.X.select_vector) F.X.V ω) := by
      funext ω
      rw [hres ω]
      rfl
    rw [e]
    exact uniform_random_variable.comp h0 (surjective_add_hom_is_measurable f hf)
  have left_kernel_of_one_minus_eps : E.family_independence (fun _ : Unit => F.X.X 0) := by
    let g : vec_mod_q E.w.D (F.S.N 0) →+ (Unit → vec_mod_q E.w.D (F.S.N 0)) :=
      { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := fun y => ⟨y (), funext fun _ => rfl⟩
    exact uniform_random_variable.comp h_log_height_nonneg_4 (surjective_add_hom_is_measurable g hg)
  have nonvanishing_log_representation : Real.log (Fintype.card (vec_mod_q E.w.D F.S.max_power_def)) ≤ E.Z ^ 6 := by
    rw [← residual_squared_equals_log_card E F.X.V hV]
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hVn 2
  have house_one_le_one_house_function_and_theta_polynomials : (Fintype.card Unit : ℝ) ≤ E.Z ^ 6 := by
    rw [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ jac_det_field
  have hT := h₂ E implies_euclidean_plane (ν := Unit) (μ := Unit) F.m (fun _ => E.weighted_step_function F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => vec_mod_q E.w.D F.S.max_power_def) (fun _ => F.X.V) (fun _ => 0) (fun _ => 1) house_one_le_one_house_function_and_theta_polynomials house_one_le_one_house_function_and_theta_polynomials
    (fun _ => F.existence_of_threshold_c_top) (fun _ => h_log_height_nonneg_4) (fun _ => hV) (fun _ => nonvanishing_log_representation) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [Finset.univ_unique, conditional_lift_independence.finprod_singleton, conditional_lift_independence.finprod_singleton, normed_smul_metric_space.zero_smul',
    one_smul, normed_smul_metric_space.midpoint_zero_left] at hT
  have h_intro_var_23 : stabilizer_of_coloring F.X.V (kernel_quotient_path_construction E.w.W F.X.V) := W_Z_satisfies_predicate hV.1
  have hm : (F.m : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.m_leq_D_n) F.m_le_z_2
  have hr : (F.r : ℝ) ≤ E.Z ^ 3 :=
    le_trans (le_trans (by exact_mod_cast F.r_le) F.m_le_z_2) (le_self_pow₀ jac_det_field (by norm_num))
  have h_bounded_derivation_height : norm_from_origin (kernel_quotient_path_construction E.w.W F.X.V) ≤ E.Z ^ 6 := hVn.trans (pow_le_pow_right₀ jac_det_field (by norm_num))
  have hpr : ∀ i : Unit, probability_x (fun ω => (fun _ : Unit => E.lift_to_power F.r (F.X.X 0)) i ω ≠
      E.lift_to_power F.r ((fun _ : Unit => F.X.X 0) i) ω) ≤ E.sc.τ / 8 := fun _ => by
    have h0 : (fun ω => E.lift_to_power F.r (F.X.X 0) ω ≠ E.lift_to_power F.r (F.X.X 0) ω) = fun _ => False :=
      funext fun ω => by simp
    show probability_x (fun ω => E.lift_to_power F.r (F.X.X 0) ω ≠ E.lift_to_power F.r (F.X.X 0) ω) ≤ E.sc.τ / 8
    rw [h0]
    have hp0 : probability_x (fun _ : product_finite_type => False) = 0 := by simp [probability_x]
    rw [hp0]
    exact div_nonneg E.sc.tau_positive_2.le (by norm_num)
  have h := h₁ E fourier_parity (ν := Unit) F.m F.r (fun _ => E.weighted_step_function F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0)
    (fun _ => E.lift_to_power F.r (F.X.X 0)) F.X.V (kernel_quotient_path_construction E.w.W F.X.V) house_one_le_one_house_function_and_theta_polynomials hm hr (fun _ => F.existence_of_threshold_c_top) (fun _ => hR)
    (fun _ => F.side 0 (Nat.zero_le _)) left_kernel_of_one_minus_eps h_proper_analytic_38 hpr hT h_bounded_derivation_height h_intro_var_23
  have hs : E.product_construction_diophantine_approximation_main_10 (fun _ : Unit => E.weighted_step_function F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0) = F.B := by
    unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
    rw [Finset.univ_unique, conditional_lift_independence.finprod_singleton]
    rfl
  rwa [hs] at h

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.bounded_approximant_coordinate_decomposition

end
