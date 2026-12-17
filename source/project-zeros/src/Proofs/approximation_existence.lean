module

public import Proofs.spectral_approximation_main
public import Proofs.zmod_surjection_bounds
public import Proofs.zmod_gauss_lift
public import Proofs.independent_family_props
public import Proofs.field_encoding_injectivity
public import Proofs.sum_distance_bounds_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem val_cast_zmod (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, basis_repr_rounding]

theorem r_le_ceil_Z_pow_5 (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr.trans ((pow_le_pow_right₀ jac_det_field (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem card_D_ratio_bound (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 1) {m r q : ℕ} (hs : E.good_norm_condition m r q) :
    Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) ≤ E.sc.T := by linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hW := E.beta_T_bounds.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) hW.2.2.1
  have term_dkpmwk : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have beta_in_t : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ beta_in_t (by have := hE.1; omega)).trans hW.2.2.2.1
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]; exact E.sc_lo_sq_bound
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast lam_pow_bound
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (E.P : ℝ) - 1 by linarith) (Fintype.card E.w.D)
    have h1 : (1 : ℝ) + ((E.P : ℝ) - 1) = E.P := by ring
    rw [h1] at hb
    have h2 : (Fintype.card E.w.D : ℝ) ≤ 1 + (Fintype.card E.w.D : ℝ) * ((E.P : ℝ) - 1) := by
      nlinarith [(Nat.cast_nonneg (Fintype.card E.w.D) : (0 : ℝ) ≤ _)]
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    exact h2.trans (hb.trans (E.pow_le.trans hZT))
  have h_lo_nonneg_2 : 0 ≤ E.sc.lo := le_trans (by linarith) hlo
  have upsilon_sq_pos : E.g.β * E.sc.T ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.g.β * E.sc.T ^ 4 ≤ (E.g.β * E.sc.T) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
    have a2 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
    have a3 : E.sc.lo ^ 4 = (E.sc.lo ^ 2) ^ 2 := by ring
    have a_le_t_minus_invR_times_J_with_Q : (E.sc.lo ^ 2) ^ 2 ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) lo_sq_bound 2
    linarith
  have beta_ne_zero : 0 < E.g.β := by linarith
  have v_le_bound_expr : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have choice_2_aI1_n1_le_k0_2T : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) = E.sc.T ^ 4 := by field_simp
    have choice_a_n1_bound : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul term_dkpmwk upsilon_sq_pos (by positivity) (le_trans (by positivity) term_dkpmwk)
    have card_le_two_pow_T : 32 * E.sc.T ≤ E.sc.T ^ 4 := by
      have t2 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
        nlinarith [mul_nonneg valuation_subring_integral (by linarith [E.sc.sc_T_lower_bound] : (0 : ℝ) ≤ E.sc.T - 32)]
      exact t2.trans (pow_le_pow_right₀ analytic_approx (by norm_num))
    linarith
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have h_t_2 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < E.P) r
  have zero_character_bounded_denominator : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_t_2 (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) hq
  rw [div_le_iff₀ zero_character_bounded_denominator]
  have g_nonzero_tau : 0 ≤ E.sc.τ := le_trans (by positivity) term_dkpmwk
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) = ((E.P ^ r : ℕ) : ℝ) * (32 * Fintype.card E.w.D) / 32 := by ring
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.τ * (E.Υ : ℝ) ^ 2) / 32 := by gcongr
    _ = E.sc.τ / 32 * (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) := by ring
    _ ≤ E.sc.τ / 32 * q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem lift_top_x : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.good_norm_condition m r (q i)) → E.family_independence X →
      ∃ is_bounded_element_bounded_integer_matrix_constructions : ι → product_finite_type → vec_mod_q E.w.D E.top, E.family_independence is_bounded_element_bounded_integer_matrix_constructions ∧
        ∀ i, probability_x (fun o => E.lift_to_power r (is_bounded_element_bounded_integer_matrix_constructions i) o ≠ E.lift_to_power r (X i) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q _ X hr hs hX => ?_⟩
  have h_log_height_le := r_le_ceil_Z_pow_5 E hr
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (le_mul_of_one_le_right (Nat.zero_le _)
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne E.Υ)))) (hs i).2.1
  have hX' : uniform_random_variable (fun o i => X i o) := hX
  obtain ⟨Ê, h_box_reduction, h_approx_bound_11⟩ := zmod_surjection_bounds.approximate_reduction_exists (E.P ^ r) q X hk hX'
  have encoding_bound_2 : uniform_random_variable (fun ω => ((fun i => Ê i ω), ())) :=
    independent_family_measure.indep_equiv_map h_box_reduction (Equiv.prodPUnit (ι → vec_mod_q E.w.D (E.P ^ r))).symm
  obtain ⟨is_bounded_element_bounded_integer_matrix_constructions, hXs, hres⟩ := zmod_pair_lifting.lift_family_surjective E r h_log_height_le Ê (fun _ => ()) encoding_bound_2
  refine ⟨is_bounded_element_bounded_integer_matrix_constructions, independent_family_measure.indep_fst hXs, fun i => ?_⟩
  rw [hres i]
  have h1 : ∀ o, E.lift_to_power r (X i) o = fun j => (((X i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (val_cast_zmod E r (X i) o)
  simp only [h1]
  exact (h_approx_bound_11 i).trans (card_D_ratio_bound E hE (hs i))

theorem matrix_linear_combination_preserves_structure (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] (G : Matrix (Option μ) (Option μ) ℤ)
    (is_bounded_element_bounded_integer_matrix_constructions : Option μ → product_finite_type → vec_mod_q E.w.D E.top) (hG : G = 1 ∨ G = option_matrix μ) (hX : E.family_independence is_bounded_element_bounded_integer_matrix_constructions) :
    E.family_independence (fun i ω => ∑ j, G i j • is_bounded_element_bounded_integer_matrix_constructions j ω) ∧
      ∀ r : ℕ, (r : ℝ) ≤ E.Z ^ 3 → ∀ i, E.lift_to_power r (fun ω => ∑ j, G i j • is_bounded_element_bounded_integer_matrix_constructions j ω) = E.matrix_transformed_family G r is_bounded_element_bounded_integer_matrix_constructions i := by
  classical
  let F : (Option μ → vec_mod_q E.w.D E.top) →+ (Option μ → vec_mod_q E.w.D E.top) :=
    { toFun := fun x i => ∑ j, G i j • x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [smul_add, Finset.sum_add_distrib] }
  have hF : Function.Surjective F := by
    rcases hG with rfl | rfl
    · intro y
      refine ⟨y, ?_⟩
      funext i
      simp [F, Matrix.one_apply]
    · intro y
      refine ⟨fun j => match j with
        | none => y none
        | some k => y (some k) - y none, ?_⟩
      funext i
      cases i with
      | none => simp [F, main_structure_spectral_character_approximation.option_matrix, Fintype.sum_option]
      | some k => simp [F, main_structure_spectral_character_approximation.option_matrix, Fintype.sum_option, ite_smul]
  have hX' : uniform_random_variable (fun o i => is_bounded_element_bounded_integer_matrix_constructions i o) := hX
  refine ⟨uniform_random_variable.comp hX' (surjective_add_hom_is_measurable F hF), fun r hr i => ?_⟩
  have h_log_height_le := r_le_ceil_Z_pow_5 E hr
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ h_log_height_le
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hres : ∀ (Y : product_finite_type → vec_mod_q E.w.D E.top) (o : product_finite_type) (j : E.w.D), E.lift_to_power r Y o j = g (Y o j) := by
    intro Y o j
    show E.lift_to_power r Y o j = ZMod.cast (Y o j)
    rw [val_cast_zmod, ZMod.cast_eq_val, Int.cast_natCast]
  funext o j
  simp only [hres, main_structure_spectral_character_approximation.matrix_transformed_family, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds

end
