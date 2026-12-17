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
public import Proofs.weil_period_matrix_nonvanishing
public import Proofs.galois_torsion_image
public import Proofs.gl2_subgroup_dichotomy_3
public import Proofs.gl2_traceless_covering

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

private lemma injective_embedding_matrix_is_unit {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) {σ : L ≃ₐ[F] L} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hX : galois_action_on_torsion_valuation_height_bounds_5 e σ X) : IsUnit X := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply he
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [hX, hX, huv]

private lemma order_p_not_scalar {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma one_two_nonzero_mod_p (hp : 1000 ≤ p) {a : ZMod p} (ha : a = 1 ∨ a = 2) : a ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases ha with rfl | rfl
  · exact one_ne_zero
  · exact h2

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

private lemma valuation_gt_one_iff_neg_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) : 1 < v.valuation F x ↔ valuation_log_at v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  · rw [valuation_log_at, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma j_minus_1728_valuation_bound_valuation_height_bounds_5_2 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {j : F} (h : 0 < valuation_log_at v (j - 1728)) : 0 ≤ valuation_log_at v j := by
  by_contra hneg
  rw [not_le, ← valuation_gt_one_iff_neg_valuation_height_bounds_5] at hneg
  have h_1728_ne_zero : v.valuation F (1728 : F) ≤ 1 := by
    simpa only [map_ofNat] using v.valuation_le_one (K := F) (1728 : 𝓞 F)
  have heq : v.valuation F (j - 1728) = v.valuation F j :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h_1728_ne_zero hneg)
  have hlt : valuation_log_at v (j - 1728) < 0 := by
    rw [← valuation_gt_one_iff_neg_valuation_height_bounds_5, heq]
    exact hneg
  omega

end weight_constraint

theorem main_existential_construction_under_all_hypotheses (h_approx_update : threshold_weight_reduction_data) (h_param_11 : global_height_bound_statement) (dichotomy_gl2 : dichotomy_gl2_subgroup)
    (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (beta_divisibility : beta_difference_divisibility_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5)
    (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_lattice_conjecture : lattice_approximation_conjecture) (h_trace_zero_prop : trace_zero_conjugation_property) : implication_to_height_bound_valuation_height_bounds_5 := by
  intro h_inj_result F _ _ W σ p M hΔ h_main_hypothesis_4 hpp hp hM1 hMp h_3
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨L, _, _, _, _, _, ι, ζ, def_bounded_approximation_arrays_2, e, τ, h_w_nonneg, -, hζ, hι, hdiag, hbasis, h_det_bound, hcyc, hlift⟩ :=
    h_approx_update F W W σ p hΔ hΔ hp
  obtain ⟨tau_in_coset, -⟩ := hdiag rfl
  subst h_w_nonneg
  let P : Weierstrass_cyclotomic_data F L (def_bounded_approximation_arrays_2 0) p ι ζ :=
    { e := e 0, e_injective_3 := (hbasis 0).1, torsion_in_range := (hbasis 0).2, τ := τ 0,
      lattice := h_det_bound 0, cyclotomic := fun g X hX => hcyc g 0 X hX }
  have hG := not_all_sl2_in_galois_torsion_image h_equivariant_perm hΔ (by omega : 3 ≤ p) P.e P.e_injective_3 P.torsion_in_range h_3
  obtain ⟨m, a, J, h_product_lower_bound, h_left_kernel_2, h_degree_cond⟩ := gl2_subgroup_traceless_covering dichotomy_gl2 (by omega) (galois_torsion_image_group P.e) hG
  have h_apply_2 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets X (τ 0) (τ 0) → ∃ k : ℤ, X = k • 1 := by
    obtain ⟨Λ, hΛ, lattice_bound, -⟩ := h_det_bound 0
    rw [hι] at hΛ
    exact integer_matrix_scalar_if_diagonalizable (def_bounded_approximation_arrays_2 0) σ h_main_hypothesis_4 Λ hΛ (τ 0) lattice_bound
  set S := height_one_good_set M p (j_invariant_variant (def_bounded_approximation_arrays_2 0)) with hS
  have h_m_le_p : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have h_lies_over_height_one : ∀ w v, v ∈ S → lies_over_height_one w v →
      ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), valuation_fixed_by_galois_valuation_height_bounds_5 w g ∧
        galois_action_on_torsion_valuation_height_bounds_5 P.e g X ∧ ∀ s : ZMod p, X ≠ s • 1 := by
    rintro w v ⟨le_self_pow_six, degree_bound_eq_2 | hell⟩ hwv
    · obtain ⟨g, X, hg, hX, add_order_eq_n⟩ := existence_of_order_p_galois_element det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14
        h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps beta_divisibility h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ hp hζ P hwv le_self_pow_six ⟨degree_bound_eq_2.1, by omega⟩
      exact ⟨g, X, hg, hX, order_p_not_scalar add_order_eq_n⟩
    · exact main_theorem_existence_of_matrix det_bound h_w_le_lift noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv
        le_self_pow_six hell
  let good : Fin m → HeightOneSpectrum (𝓞 L) → Prop := fun k w =>
    ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), valuation_fixed_by_galois_valuation_height_bounds_5 w g ∧
      galois_action_on_torsion_valuation_height_bounds_5 P.e g X ∧ (∀ s : ZMod p, X ≠ s • 1) ∧ X * J k = c • (J k * X)
  have hcover : ∀ w v, v ∈ S → lies_over_height_one w v → ∃ k, good k w := by
    intro w v boolean_component_weight hwv
    obtain ⟨g, X, hg, hX, hns⟩ := h_lies_over_height_one w v boolean_component_weight hwv
    have hu := injective_embedding_matrix_is_unit P.e P.e_injective_3 hX
    have hmem : hu.unit ∈ galois_torsion_image_group P.e :=
      Subgroup.subset_closure ⟨g, by rw [hu.unit_spec]; exact hX⟩
    obtain ⟨k, c, hc⟩ := h_degree_cond hu.unit hmem (by rw [hu.unit_spec]; exact hns)
    rw [hu.unit_spec] at hc
    exact ⟨k, g, X, c, hg, hX, hns, hc⟩
  set γ : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 18 with h_gcd_def
  have hγ : 0 ≤ γ := by positivity
  have h_defect_zero : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, lies_over_height_one w v
      then γ * ramification_index_of_height_one (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      2 * 10 ^ 30 * (ht (j_invariant_variant (def_bounded_approximation_arrays_2 0)) + ht (j_invariant_variant (def_bounded_approximation_arrays_2 0)) + log p ^ 3) := by
    intro k
    obtain ⟨j_squared_eq_neg_one, h_witness_46, ha, hdet'⟩ := h_left_kernel_2 k
    obtain ⟨ψ, h_cod_restrict⟩ : ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ = a k • 1 + J k := ⟨_, rfl⟩
    have det_bound_divisibility : ψ.det ≠ 0 := h_cod_restrict ▸ hdet'
    have ha0 := one_two_nonzero_mod_p hp ha
    have h2 := one_two_nonzero_mod_p (p := p) hp (Or.inr rfl)
    have h_trace_eq_2 : ψ.trace = a k * 2 := by
      rw [h_cod_restrict, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, h_witness_46]
      simp
    have psi_not_scalar : ∀ s : ZMod p, ψ ≠ s • 1 := by
      intro s hs
      rw [h_cod_restrict] at hs
      have hJs : J k = (s - a k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hs]
        abel
      have s_minus_ak_eq_zero : (s - a k) * 2 = 0 := by
        have := congrArg Matrix.trace hJs
        rw [h_witness_46, Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this.symm
      rcases mul_eq_zero.1 s_minus_ak_eq_zero with h | h
      · exact j_squared_eq_neg_one (by rw [hJs, h, zero_smul])
      · exact h2 h
    have hcomp : ∀ (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), X * J k = c • (J k * X) →
        matrix_intertwining_or_commuting ψ X X := by
      intro X c hc
      refine Or.inr ⟨rfl, c, ?_⟩
      have h_ineq_3 : (2 : ZMod p) • ψ - ψ.trace • 1 = (2 : ZMod p) • J k := by
        rw [h_trace_eq_2, h_cod_restrict]
        module
      rw [h_ineq_3, Matrix.mul_smul, hc, Matrix.smul_mul, smul_comm]
    obtain ⟨N, A, r, b, β, n, mm, R, hR⟩ := h_inj_result p ψ.det hp det_bound_divisibility
    obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n mm R hR ψ rfl
    rw [← tau_in_coset] at hρ
    have r_nonneg : R ψ (τ 0) (τ 0) ≠ 0 :=
      nonvanishing_of_R_at_psi hR ψ rfl (by rw [h_trace_eq_2]; exact mul_ne_zero ha0 h2) psi_not_scalar (τ 0) h_apply_2
    have h_delta_bound_3 : ρ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ
      exact r_nonneg hρ.symm
    have cl_plus_aj_bound : ∀ w, good k w → ∀ v ∈ S, lies_over_height_one w v →
        height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ (algebraMap F L (j_invariant_variant (def_bounded_approximation_arrays_2 0))) (algebraMap F L (j_invariant_variant (def_bounded_approximation_arrays_2 0))) w
          (γ * ramification_index_of_height_one (F := F) w) := by
      intro w cone_satisfaction v boolean_component_weight hwv
      obtain ⟨g, X, c, hg, hX, hns, hc⟩ := cone_satisfaction
      have h_step : ∃ (g' : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
          valuation_fixed_by_galois_valuation_height_bounds_5 w g' ∧ galois_action_on_torsion_valuation_height_bounds_5 P.e g' M₁ ∧ galois_action_on_torsion_valuation_height_bounds_5 P.e g' M₂ ∧
          (∀ s : ZMod p, M₁ ≠ s • 1) ∧ matrix_intertwining_or_commuting ψ M₁ M₂ :=
        ⟨g, X, X, hg, hX, hX, hns, hcomp X c hc⟩
      obtain ⟨le_self_pow_six, degree_bound_eq_2 | hell⟩ := boolean_component_weight
      · refine monotone_in_g_valuation_height_bounds_5 (height_one_spectrum_bound_under_many_hypotheses det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset
          h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ hΔ hp hζ P P hR ψ rfl det_bound_divisibility ρ hρ h_delta_bound_3 hwv le_self_pow_six M hMp degree_bound_eq_2 degree_bound_eq_2 h_step) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (fourth_root_over_18_leq_p_to_half_over_10 hp) (Nat.cast_nonneg _)
      · have h₁ : 0 ≤ valuation_log_at v (j_invariant_variant (def_bounded_approximation_arrays_2 0)) := by
          rcases hell with h | h
          · exact h.1.le
          · exact j_minus_1728_valuation_bound_valuation_height_bounds_5_2 h.1
        have hspec : good_reduction_or_nondivisibility v (j_invariant_variant (def_bounded_approximation_arrays_2 0)) := Or.inr hell
        refine monotone_in_g_valuation_height_bounds_5 (weierstrass_height_spectrum_bound det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset
          h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 h_lattice_conjecture h_trace_zero_prop hΔ hΔ hp hζ P P hR ψ rfl det_bound_divisibility ρ hρ h_delta_bound_3 hwv le_self_pow_six h₁ h₁
          (Or.inl hspec) h_step (Or.inl rfl)) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (fourth_root_div_18_leq_floor_bound hp) (Nat.cast_nonneg _)
    have h_intro_var_27 := h_param_11 L ρ (algebraMap F L (j_invariant_variant (def_bounded_approximation_arrays_2 0))) (algebraMap F L (j_invariant_variant (def_bounded_approximation_arrays_2 0))) p N A
      (fun w => if good k w ∧ ∃ v ∈ S, lies_over_height_one w v
        then γ * ramification_index_of_height_one (F := F) w else 0)
      hpp hR.pos.1 hR.pole h_delta_bound_3
      (fun w => by split_ifs <;> positivity)
      (fun w => by
        split_ifs with hw
        · obtain ⟨cone_satisfaction, v, boolean_component_weight, hwv⟩ := hw
          exact cl_plus_aj_bound w cone_satisfaction v boolean_component_weight hwv
        · unfold height_one_spectrum_bound_condition_valuation_height_bounds_5
          rw [mul_zero, add_zero]
          exact hbase w)
      (fun σ' => by
        obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, sigma_lt_rho⟩ := hconj σ'
        have hsize := hR.size ψ' τ₁ τ₂ hψ'
        rw [hj₁, hj₂] at hsize
        rw [sigma_lt_rho]
        exact hsize)
    rw [height_preserved_under_extension] at h_intro_var_27
    exact h_intro_var_27
  have hcov := height_one_bound_cover (L := L) S (finite_relevant_places_single M p _) m γ
    (2 * 10 ^ 30 * (ht (j_invariant_variant (def_bounded_approximation_arrays_2 0)) + ht (j_invariant_variant (def_bounded_approximation_arrays_2 0)) + log p ^ 3)) hγ good hcover (fun k => by convert h_defect_zero k)
  rw [← height_sum_formula_single] at hcov
  have nonvanishing_log_representation : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hl : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg nonvanishing_log_representation 3
  have hh : 0 ≤ ht (j_invariant_variant (def_bounded_approximation_arrays_2 0)) := by unfold ht; positivity
  have hm : (m : ℝ) ≤ 60 := by exact_mod_cast h_product_lower_bound
  have h_radical_pos : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_radical_pos]
  rw [h_gcd_def] at hcov
  generalize restricted_height_sum_single_j M p (j_invariant_variant (def_bounded_approximation_arrays_2 0)) = Q at hcov ⊢
  generalize ht (j_invariant_variant (def_bounded_approximation_arrays_2 0)) = h at hcov hh ⊢
  generalize log (p : ℝ) ^ 3 = l at hcov hl ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * (h + h + l) := mul_nonneg hK.le (by linarith)
  have minpoly_nat_degree_ne_zero : (m : ℝ) * (2 * K * (h + h + l)) ≤ 60 * (2 * K * (h + h + l)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have k_log_pos : 0 ≤ K * l := mul_nonneg hK.le hl
  have h_product_nonneg_3 : 0 ≤ K * h := mul_nonneg hK.le hh
  nlinarith

end valuation_height_bounds_4
