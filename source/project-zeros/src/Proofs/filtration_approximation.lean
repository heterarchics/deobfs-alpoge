module

public import Proofs.field_element_sum_identity
public import Proofs.zmod_surjection_bounds_2
public import Proofs.zmod_gauss_sum
public import Proofs.independent_family_props
public import Proofs.uniform_random_var_equiv
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities.uniform_exponent_and_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_decomposition_pair {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) :
    uniform_random_variable fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => corrected_difference_map F j ω) := by
  have h := F.X.measurable_split_coordinates F.S.r le_rfl
  let e : ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) ≃
      ((Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N j))) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => ((p.2.2, fun j => p.1 j - modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (p.2.2 j)), p.2.1)
      invFun := fun q => (fun j => q.1.2 j + modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (q.1.1 j), q.2, q.1.1)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨⟨a, b⟩, d⟩ := q
        simp }
  have h2 : uniform_random_variable (shifted_pair (fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => corrected_difference_map F j ω))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    independent_family_measure.indep_equiv_map h e
  exact uniform_random_variable.fst_2 h2

theorem prime_power_divides_norm {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) : E.P ^ F.r ∣ F.S.N j := by
  rw [← F.theta_projection_eigenvalue, ← F.r_eq]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _

theorem evaluation_decomposition_uniform_exponent_and_approximation_bounds {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) (ω : product_finite_type) :
    E.lift_to_power F.r (F.X.X' j) ω = (fun c => (((corrected_difference_map F j ω c).val : ℕ) : ZMod (E.P ^ F.r))) +
      E.lift_to_power F.r (fun ω => F.X.U ω j) ω := by
  have d := prime_power_divides_norm F j
  funext c
  rw [Pi.add_apply, option_independence.is_zmod_reduction, option_independence.is_zmod_reduction, option_independence.zmod_val_cast_divisor d,
    option_independence.zmod_val_cast_divisor d]
  simp only [corrected_difference_map, modular_action_structure.modular_frame_parameters.reduce_mod_q, Pi.sub_apply, map_sub, map_natCast, sub_add_cancel]

theorem exists_good_approximation : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    ∃ Ê : Fin F.S.r → product_finite_type → vec_mod_q E.w.D (E.P ^ F.r),
      uniform_random_variable (fun ω => ((fun j => Ê j ω), fun j : Fin F.S.r => corrected_difference_map F j ω)) ∧
        ∀ j, probability_x (fun ω => Ê j ω ≠ E.lift_to_power F.r (F.X.X' j) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := main_structure_spectral_character_approximation.reduce_family_of_boxes_modulus_with_error (L := L)
  refine ⟨c, fun E hE F => ?_⟩
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.gaussian_sum_one_dim_bound
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.prime_lower_bound_2 P hP
    linarith [(E.sc.scaled_component_has P hP).2]
  have hq : ∀ _ : Fin F.S.r, E.P ^ F.r * E.Υ ^ 2 ≤ F.S.frame_determinant_bounded := by
    intro _
    have h1 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hY
    have h0 : (0 : ℝ) ≤ (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by positivity
    have h2 := F.U_at_least_100
    have h3 : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.frame_determinant_bounded := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨Û, h_cover, hpr⟩ := hc E hE (ι := Fin F.S.r) (Γ := (j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N j)) F.r
    (fun _ => F.S.frame_determinant_bounded) (fun j ω => F.X.U ω j) (fun ω j => corrected_difference_map F j ω) (exists_decomposition_pair F) hq
  let κ : ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N j)) → Fin F.S.r → vec_mod_q E.w.D (E.P ^ F.r) :=
    fun z j c => (((z j c).val : ℕ) : ZMod (E.P ^ F.r))
  refine ⟨fun j ω => Û j ω + κ (fun i => corrected_difference_map F i ω) j, ?_, fun j => ?_⟩
  · exact uniform_random_variable.add_shift h_cover κ
  · refine (modular_update_probability.entropy_monotone_in_event fun ω hω => ?_).trans ((hpr j).trans ?_)
    · intro h
      apply hω
      rw [evaluation_decomposition_uniform_exponent_and_approximation_bounds, ← h]
      exact add_comm _ _
    · linarith [E.sc.tau_positive_2]

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities.uniform_exponent_and_approximation_bounds

end
