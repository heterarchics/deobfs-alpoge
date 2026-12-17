module
public import Proofs.height_field_extension
public import Proofs.valuation_ramification_sum
public import Proofs.restricted_height_formula
public import Proofs.height_one_prime_finiteness
public import Proofs.valuation_power_of_two
public import Proofs.inertia_galois_action
public import Proofs.valuation_log_index_properties
public import Proofs.height_one_valuation_properties
public import Proofs.valuation_matrix_order
public import Proofs.weierstrass_height_spectrum
public import Proofs.spectral_height_bound
public import Proofs.weierstrass_matrix_nonvanishing
public import Proofs.isogenous_curve_torsion

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section section_block

variable {p : ℕ} [Fact p.Prime]

private lemma weierstrass_curve_torsion_matrix_conjugacy {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (coroot_commutes_with_other_e : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), galois_action_on_torsion_valuation_height_bounds_5 e σ X := by
  have hmem : ∀ v, ∃ u, e u =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) := fun v => by
    refine AddMonoidHom.mem_range.mp (coroot_commutes_with_other_e _ ?_)
    have boolean_component_weight : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, boolean_component_weight, map_zero, map_zero]
  choose f hf using hmem
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) = f a + f b := fun a b => he (by simp only [hf, map_add])
  let g : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' f bound_add_diophantine_approximation_bounds_7
  refine ⟨LinearMap.toMatrix' (g.toZModLinearMap p), fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

private lemma order_p_not_scalar {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma conjugate_preserves_matrix_order {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (k : ℕ) : X₁ ^ k = 1 ↔ X₂ ^ k = 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  have hk : ψ * X₁ ^ k = X₂ ^ k * ψ := (show SemiconjBy ψ X₁ X₂ from h).pow_right k
  constructor
  · intro h1
    apply hu.mul_right_cancel
    rw [← hk, h1, mul_one, one_mul]
  · intro h2
    apply hu.mul_left_cancel
    rw [hk, h2, one_mul, mul_one]

private lemma conjugate_non_scalar_transfer {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (h₂ : ∀ s : ZMod p, X₂ ≠ s • 1) :
    ∀ s : ZMod p, X₁ ≠ s • 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  rintro s rfl
  apply h₂ s
  apply hu.mul_right_cancel
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end section_block

section weight_constraint

private lemma monotone_in_g_valuation_height_bounds_5 {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ j₁ j₂ w g' := by
  unfold height_one_spectrum_bound_condition_valuation_height_bounds_5 at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma fourth_root_lower_bound_1000 {p : ℕ} (hp : 1000 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (1000 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma fourth_root_div_18_leq_floor_bound {p : ℕ} (hp : 1000 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ p_to_the_one_fourth_bound p := by
  unfold p_to_the_one_fourth_bound
  have h3 := fourth_root_lower_bound_1000 hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma fourth_root_over_18_leq_p_to_half_over_10 {p : ℕ} (hp : 1000 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ p_to_the_half_bound p := by
  unfold p_to_the_half_bound
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

end weight_constraint

theorem global_height_bound_from_19_hypotheses (h_approx_update : threshold_weight_reduction_data) (h_param_11 : global_height_bound_statement)
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (beta_divisibility : beta_difference_divisibility_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5)
    (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_lattice_conjecture : lattice_approximation_conjecture) (h_trace_zero_prop : trace_zero_conjugation_property) : implication_to_two_curve_bound := by
  intro h_inj_result F _ _ W₁ W₂ p M hΔ₁ delta_ne_zero h_intro_15 hpp hp hM1 hMp theta_transform_prop
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_w_nonneg, implies_sum_bounds, hζ, hι, -, hbasis, h_det_bound, hcyc, hlift⟩ :=
    h_approx_update F W₁ W₂ σ₀ p hΔ₁ delta_ne_zero hp
  subst h_w_nonneg implies_sum_bounds
  let P : ∀ i, Weierstrass_cyclotomic_data F L (W i) p ι ζ := fun i =>
    { e := e i, e_injective_3 := (hbasis i).1, torsion_in_range := (hbasis i).2, τ := τ i,
      lattice := h_det_bound i, cyclotomic := fun σ X hX => hcyc σ i X hX }
  obtain ⟨ψ, psi_zero_eq, hψ⟩ := exists_intertwining_matrix_isogenous_curves (L := L) theta_transform_prop (e 0) (e 1)
    (hbasis 0).1 (hbasis 1).1 (hbasis 0).2 (hbasis 1).2
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := h_inj_result p ψ.det hp psi_zero_eq
  obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, le_max_left_2, h_tau0_nonneg, -⟩ := h_det_bound 0
  obtain ⟨Λ₁, h_lambda1, hτ₁, -⟩ := h_det_bound 1
  rw [hι] at le_max_left_2 h_lambda1
  have r_nonneg : R ψ (τ 0) (τ 1) ≠ 0 := R_function_nonvanishing hR ψ rfl (τ 0) (τ 1)
    (no_matrix_relation_between_equivalent_curves (W 0) (W 1) σ₀ h_intro_15 Λ₀ Λ₁ le_max_left_2 h_lambda1 (τ 0) (τ 1) h_tau0_nonneg hτ₁)
  have h_delta_bound_3 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact r_nonneg hρ.symm
  have h_matrix_def_2 : ∀ i (σ : L ≃ₐ[F] L), ∃ X, galois_action_on_torsion_valuation_height_bounds_5 (P i).e σ X := fun i σ =>
    weierstrass_curve_torsion_matrix_conjugacy (e i) (hbasis i).1 (hbasis i).2 σ
  have term_cokwpu : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have cl_plus_aj_bound : ∀ (w : HeightOneSpectrum (𝓞 L)), ∀ v ∈ height_one_good_set_two_j M p (j_invariant_variant (W 0)) (j_invariant_variant (W 1)),
      lies_over_height_one w v → height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ (algebraMap F L (j_invariant_variant (W 0)))
        (algebraMap F L (j_invariant_variant (W 1))) w ((p : ℝ) ^ (1 / 4 : ℝ) / 18 * ramification_index_of_height_one (F := F) w) := by
    intro w v boolean_component_weight hwv
    obtain ⟨le_self_pow_six, eval_lt_exp, h_boolean_component, hspec⟩ := boolean_component_weight
    rcases lt_or_ge (valuation_log_at v (j_invariant_variant (W 0))) 0 with h₁ | h₁ <;>
      rcases lt_or_ge (valuation_log_at v (j_invariant_variant (W 1))) 0 with h₂ | h₂
    · obtain ⟨σ, X₁, hσ, hX₁, add_order_eq_n⟩ := existence_of_order_p_galois_element det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14
        h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps beta_divisibility h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ₁ hp hζ (P 0) hwv le_self_pow_six ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_matrix_def_2 1 σ
      refine monotone_in_g_valuation_height_bounds_5 (height_one_spectrum_bound_under_many_hypotheses det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset
        h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ₁ delta_ne_zero hp hζ (P 0) (P 1) hR ψ rfl psi_zero_eq ρ hρ h_delta_bound_3 hwv le_self_pow_six M hMp
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨σ, X₁, X₂, hσ, hX₁, hX₂, order_p_not_scalar add_order_eq_n,
          Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (fourth_root_over_18_leq_p_to_half_over_10 hp) (Nat.cast_nonneg _)
    · obtain ⟨σ, X₁, hσ, hX₁, add_order_eq_n⟩ := existence_of_order_p_galois_element det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14
        h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps beta_divisibility h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ₁ hp hζ (P 0) hwv le_self_pow_six ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_matrix_def_2 1 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (conjugate_preserves_matrix_order psi_zero_eq
        (hψ σ X₁ X₂ hX₁ hX₂))).symm.trans add_order_eq_n) (order_of_matrix_neq_p det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp
        h_gen_membership left_kernel_of_one_minus_eps delta_ne_zero hp hζ (P 1) hwv le_self_pow_six h₂ σ X₂ hσ hX₂)
    · obtain ⟨σ, X₂, hσ, hX₂, add_order_eq_n⟩ := existence_of_order_p_galois_element det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14
        h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps beta_divisibility h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 delta_ne_zero hp hζ (P 1) hwv le_self_pow_six ⟨by omega, by omega⟩
      obtain ⟨X₁, hX₁⟩ := h_matrix_def_2 0 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (conjugate_preserves_matrix_order psi_zero_eq
        (hψ σ X₁ X₂ hX₁ hX₂))).trans add_order_eq_n) (order_of_matrix_neq_p det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp
        h_gen_membership left_kernel_of_one_minus_eps hΔ₁ hp hζ (P 0) hwv le_self_pow_six h₁ σ X₁ hσ hX₁)
    · have h_step : ∃ (σ : L ≃ₐ[F] L) (X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), valuation_fixed_by_galois_valuation_height_bounds_5 w σ ∧
          galois_action_on_torsion_valuation_height_bounds_5 (P 0).e σ X₁ ∧ galois_action_on_torsion_valuation_height_bounds_5 (P 1).e σ X₂ ∧
          (∀ s : ZMod p, X₁ ≠ s • 1) ∧ matrix_intertwining_or_commuting ψ X₁ X₂ := by
        rcases hspec with (hneg | hell) | (hneg | hell)
        · omega
        · obtain ⟨σ, X₁, hσ, hX₁, hns⟩ := main_theorem_existence_of_matrix det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14
            h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ₁ hp hζ (P 0) hwv le_self_pow_six hell
          obtain ⟨X₂, hX₂⟩ := h_matrix_def_2 1 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂, hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
        · omega
        · obtain ⟨σ, X₂, hσ, hX₂, hns⟩ := main_theorem_existence_of_matrix det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14
            h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps delta_ne_zero hp hζ (P 1) hwv le_self_pow_six hell
          obtain ⟨X₁, hX₁⟩ := h_matrix_def_2 0 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂,
            conjugate_non_scalar_transfer psi_zero_eq (hψ σ X₁ X₂ hX₁ hX₂) hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
      refine monotone_in_g_valuation_height_bounds_5 (weierstrass_height_spectrum_bound det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset
        h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 h_lattice_conjecture h_trace_zero_prop hΔ₁ delta_ne_zero hp hζ (P 0) (P 1) hR ψ rfl psi_zero_eq ρ hρ h_delta_bound_3 hwv le_self_pow_six h₁ h₂ hspec
        h_step (Or.inr fun σ X₁ X₂ hX₁ hX₂ => hψ σ X₁ X₂ hX₁ hX₂)) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (fourth_root_div_18_leq_floor_bound hp) (Nat.cast_nonneg _)
  have hγ : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 18 := by positivity
  have h_intro_var_27 := h_param_11 L ρ (algebraMap F L (j_invariant_variant (W 0))) (algebraMap F L (j_invariant_variant (W 1))) p N A
    (fun w => if (True ∧ ∃ v ∈ height_one_good_set_two_j M p (j_invariant_variant (W 0)) (j_invariant_variant (W 1)), lies_over_height_one w v)
      then (p : ℝ) ^ (1 / 4 : ℝ) / 18 * ramification_index_of_height_one (F := F) w else 0)
    hpp hR.pos.1 hR.pole h_delta_bound_3
    (fun w => by split_ifs <;> positivity)
    (fun w => by
      split_ifs with hw
      · obtain ⟨-, v, boolean_component_weight, hwv⟩ := hw
        exact cl_plus_aj_bound w v boolean_component_weight hwv
      · unfold height_one_spectrum_bound_condition_valuation_height_bounds_5
        rw [mul_zero, add_zero]
        exact hbase w)
    (fun σ => by
      obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, sigma_lt_rho⟩ := hconj σ
      rw [sigma_lt_rho, ← hj₁, ← hj₂]
      exact hR.size ψ' τ₁ τ₂ hψ')
  rw [height_preserved_under_extension, height_preserved_under_extension] at h_intro_var_27
  have hcov := height_one_bound_cover (L := L) (height_one_good_set_two_j M p (j_invariant_variant (W 0)) (j_invariant_variant (W 1)))
    (finite_relevant_places_pair M p _ _) 1 ((p : ℝ) ^ (1 / 4 : ℝ) / 18)
    (2 * 10 ^ 30 * (ht (j_invariant_variant (W 0)) + ht (j_invariant_variant (W 1)) + log p ^ 3)) hγ (fun _ _ => True)
    (fun _ _ _ _ => ⟨0, trivial⟩) (fun _ => by convert h_intro_var_27)
  rw [← height_sum_formula_pair, Nat.cast_one, one_mul] at hcov
  have nonvanishing_log_representation : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hX : 0 ≤ ht (j_invariant_variant (W 0)) + ht (j_invariant_variant (W 1)) + log p ^ 3 := by
    have h₁ : 0 ≤ ht (j_invariant_variant (W 0)) := by unfold ht; positivity
    have h₂ : 0 ≤ ht (j_invariant_variant (W 1)) := by unfold ht; positivity
    have h₃ : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg nonvanishing_log_representation 3
    linarith
  have h_radical_pos : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_radical_pos]
  generalize restricted_height_sum_two_j M p (j_invariant_variant (W 0)) (j_invariant_variant (W 1)) = Q at hcov ⊢
  generalize ht (j_invariant_variant (W 0)) + ht (j_invariant_variant (W 1)) + log p ^ 3 = X at hcov hX ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  nlinarith

end valuation_height_bounds_4
