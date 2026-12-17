module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
public import Proofs.lattice_approximation
public import Proofs.valuation_ramification_sum
public import Proofs.modular_valuation_height
public import Proofs.valuation_elliptic_curve
public import Proofs.perm_polynomial_valuation
public import Proofs.sl2z_mod_p_reduction
public import Proofs.sl2z_stabilizer_trace
public import Proofs.sl2z_mobius_conjugacy
public import Proofs.valuation_height_bounds_3
public import Proofs.modular_theta_integrality

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma valuation_le_one_from_height {K : Type} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {x : K} (h : 0 ≤ valuation_log_at v x) : v.valuation K x ≤ 1 := by
  have h' : WithZero.log (v.valuation K x) ≤ 0 := by
    unfold valuation_log_at at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

lemma conjugation_preserves_trace_mod_p (g U : SL(2, ℤ)) :
    ((g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)).trace = (U.1.trace : ZMod p) := by
  have h : (g * U * g⁻¹).1.trace = U.1.trace := by
    have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, Matrix.trace_mul_cycle, hg,
      Matrix.one_mul]
  rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

lemma non_scalar_mod_p_implies_non_scalar_int {g U : SL(2, ℤ)}
    (h : ∀ s : ZMod p, (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1) : ∀ s : ℤ, U.1 ≠ s • 1 := by
  intro s hs
  apply h s
  have e : (g * U * g⁻¹).1 = s • 1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, hs, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hg]
  ext i j
  rw [Matrix.map_apply, e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

lemma j_invariant_valuation_bound_valuation_height_bounds_5_3
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations) (h_tau_2 : distinct_j_invariants_and_beta_pair)
    (h_intro_var_13 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (hj : v.valuation F (j_invariant_variant W) ≤ 1) {σ : L ≃ₐ[F] L} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) (hM : galois_action_on_torsion_valuation_height_bounds_5 P.e σ M) (hns : ∀ s : ZMod p, M ≠ s • 1) :
    ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ v.valuation F (j_invariant_variant W - c) < 1 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have h0 := kernel_nonzero 0 (Or.inl rfl)
  have h_1728_ne_zero := kernel_nonzero 1728 (Or.inr rfl)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h0 h_1728_ne_zero
  obtain ⟨s, hs⟩ := scalar_matrix_from_galois det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow hΔ hp hζ
    P hwv le_self_pow_six hj (not_lt.2 h0) (not_lt.2 h_1728_ne_zero) hσ hM
  exact hns s hs

lemma exists_subfield_with_valuation_property (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5)
    (h_tau_2 : distinct_j_invariants_and_beta_pair) (h_intro_var_13 : sl2_action_polynomial_identity) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), valuation_from_height_spectrum ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → modular_values_in_subfield K p c := by
  obtain ⟨S₀, h_regulator_bound, h_special_j, h_finite_alg⟩ :=
    finite_algebraic_set_for_special_j_values det_bound h_w_le_lift h_tau_2 h_intro_var_13 h_q_lt_two_pow left_kernel_of_one_minus_eps p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, special_j_set, special_j_finite_set⟩ :=
    finite_algebraic_set_for_special_j_values det_bound h_w_le_lift h_tau_2 h_intro_var_13 h_q_lt_two_pow left_kernel_of_one_minus_eps p (c := 1728) (Or.inr rfl)
  have h_pair : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_special_j s hs, special_j_set s hs]
  obtain ⟨K, hK, v', hSK, group_morphism_eq_of_hom_eq⟩ := height_one_spectrum_valuation_existence ι w (S₀ ∪ S₁) (h_regulator_bound.union hS₁) h_pair
  refine ⟨K, hK, v', group_morphism_eq_of_hom_eq, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_finite_alg γ k a b).1), hSK (Set.mem_union_left _ (h_finite_alg γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (special_j_finite_set γ k a b).1),
      hSK (Set.mem_union_right _ (special_j_finite_set γ k a b).2)⟩

theorem main_automorphic_form_bound
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations)
    (h_tau_2 : distinct_j_invariants_and_beta_pair) (h_intro_var_13 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_lattice_conjecture : lattice_approximation_conjecture) (h_trace_zero_prop : trace_zero_conjugation_property)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hypothesis_x : 100 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : Weierstrass_cyclotomic_data F L W₁ p ι ζ)
    (P₂ : Weierstrass_cyclotomic_data F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → teichmuller_ring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → teichmuller_ring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_delta_bound_4 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (h₁ : 0 ≤ valuation_log_at v (j_invariant_variant W₁)) (h₂ : 0 ≤ valuation_log_at v (j_invariant_variant W₂))
    (h_intro_46 : good_reduction_or_nondivisibility v (j_invariant_variant W₁) ∨ good_reduction_or_nondivisibility v (j_invariant_variant W₂))
    (h_step : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), valuation_fixed_by_galois_valuation_height_bounds_5 w σ ∧
      galois_action_on_torsion_valuation_height_bounds_5 P₁.e σ M₁ ∧ galois_action_on_torsion_valuation_height_bounds_5 P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      matrix_intertwining_or_commuting ψ M₁ M₂)
    (hτ : P₁.τ = P₂.τ ∨ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      galois_action_on_torsion_valuation_height_bounds_5 P₁.e σ M₁ → galois_action_on_torsion_valuation_height_bounds_5 P₂.e σ M₂ → ψ * M₁ = M₂ * ψ) :
    height_sum_det_lower_bound p A N ρ (algebraMap F L (j_invariant_variant W₁)) (algebraMap F L (j_invariant_variant W₂)) w
      (ramification_index_of_height_one (F := F) w * p_to_the_one_fourth_bound p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hcomp⟩ := h_step
  have hv₁ := valuation_le_one_from_height h₁
  have hv₂ := valuation_le_one_from_height h₂
  have psi_zero_eq : ψ.det ≠ 0 := hψ ▸ ht
  have det_bound_divisibility : IsUnit ψ.det := isUnit_iff_ne_zero.2 psi_zero_eq
  have h_period_pair_eq : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).2 det_bound_divisibility
  have h_ne_int_mul : ∀ s : ZMod p, M₂ ≠ s • 1 := by
    intro s hs
    rcases hcomp with h | ⟨h, -⟩
    · apply hns s
      refine h_period_pair_eq.mul_left_cancel ?_
      rw [h, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · exact hns s (h.trans hs)
  have pred_trace : M₁.trace = M₂.trace := by
    rcases hcomp with h | ⟨h, -⟩
    · have e : M₂ = ψ * M₁ * ψ⁻¹ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ det_bound_divisibility, Matrix.mul_one]
      rw [e, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ det_bound_divisibility, Matrix.one_mul]
    · rw [h]
  have hp : 37 ≤ p := by omega
  obtain ⟨c₁, hc₁, h_valuation_bound_11⟩ := j_invariant_valuation_bound_valuation_height_bounds_5_3 det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow hΔ₁ hp hζ
    P₁ hwv le_self_pow_six hv₁ hσ hM₁ hns
  obtain ⟨c₂, hc₂, h_valuation⟩ := j_invariant_valuation_bound_valuation_height_bounds_5_3 det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow delta_ne_zero hp hζ
    P₂ hwv le_self_pow_six hv₂ hσ hM₂ h_ne_int_mul
  obtain ⟨K, hK, v', group_morphism_eq_of_hom_eq, h_apply⟩ :=
    exists_subfield_with_valuation_property det_bound h_w_le_lift h_tau_2 h_intro_var_13 h_q_lt_two_pow left_kernel_of_one_minus_eps ι w p
  obtain ⟨g₁, hm₁⟩ := main_existence_sl2z det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_gen_membership left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow hΔ₁ hp hζ P₁ hwv le_self_pow_six
    hc₁ h_valuation_bound_11 K hK v' group_morphism_eq_of_hom_eq (h_apply c₁ hc₁)
  obtain ⟨g₂', valuation_scale_witness⟩ := main_existence_sl2z det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_gen_membership left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow delta_ne_zero hp hζ P₂ hwv le_self_pow_six
    hc₂ h_valuation K hK v' group_morphism_eq_of_hom_eq (h_apply c₂ hc₂)
  obtain ⟨U₁, hU₁, h_factorization_5⟩ := conjugate_matrix_in_sl2z_image det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau_2 h_jacobian_comp left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow
    hΔ₁ hp hζ P₁ hwv le_self_pow_six hv₁ hc₁ K hK v' group_morphism_eq_of_hom_eq (h_apply c₁ hc₁) hm₁ hσ hM₁
  obtain ⟨h_factorization_8, h_factor_3, conj_factor⟩ := conjugate_matrix_in_sl2z_image det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau_2 h_jacobian_comp left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow
    delta_ne_zero hp hζ P₂ hwv le_self_pow_six hv₂ hc₂ K hK v' group_morphism_eq_of_hom_eq (h_apply c₂ hc₂) valuation_scale_witness hσ hM₂
  have hc : c₁ = c₂ := by
    have e : ((U₁.1.trace : ℤ) : ZMod p) = ((h_factorization_8.1.trace : ℤ) : ZMod p) := by
      rw [← conjugation_preserves_trace_mod_p g₁ U₁, ← conjugation_preserves_trace_mod_p g₂' h_factorization_8, ← h_factorization_5, ← conj_factor, pred_trace]
    have t₁ := trace_of_stabilizer_in_sl2z c₁ U₁ hU₁ (non_scalar_mod_p_implies_non_scalar_int (h_factorization_5 ▸ hns))
    have t₂ := trace_of_stabilizer_in_sl2z c₂ h_factorization_8 h_factor_3 (non_scalar_mod_p_implies_non_scalar_int (conj_factor ▸ h_ne_int_mul))
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · rcases t₁.1 rfl with h | h <;> rw [h, t₂.2 (by norm_num)] at e <;> simp at e
    · rcases t₂.1 rfl with h | h <;> rw [h, t₁.2 (by norm_num)] at e <;> simp at e
    · rfl
  subst hc
  obtain ⟨g₂, hm₂, hg⟩ : ∃ g₂ : SL(2, ℤ),
      valuation_closeness_condition ι w p (index_select_by_c c₁) P₂.τ (special_point_in_upper_half_plane c₁) g₂ K v' ∧
        (ψ * M₁ = M₂ * ψ ∨ g₁ = g₂) := by
    rcases hτ with h | h
    · exact ⟨g₁, h ▸ hm₁, Or.inr rfl⟩
    · exact ⟨g₂', valuation_scale_witness, Or.inl (h σ M₁ M₂ hM₁ hM₂)⟩
  obtain ⟨U₂, hU₂, h_factorization⟩ := conjugate_matrix_in_sl2z_image det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau_2 h_jacobian_comp left_kernel_of_one_minus_eps h_q_plus_one_bound h_q_lt_two_pow
    delta_ne_zero hp hζ P₂ hwv le_self_pow_six hv₂ hc₁ K hK v' group_morphism_eq_of_hom_eq (h_apply c₁ hc₁) hm₂ hσ hM₂
  obtain ⟨s, hcard, hs⟩ := conjugacy_matrix_finset_existence h_lattice_conjecture h_trace_zero_prop hypothesis_x c₁ hU₁ hU₂ psi_zero_eq
    (by rw [← h_factorization_5]; exact hns) (by rw [← h_factorization_5, ← h_factorization]; exact hcomp)
    (by rw [← h_factorization_5, ← h_factorization]; exact hg)
  have cl_plus_aj_bound := valuation_lower_bound_rho det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2
    hΔ₁ delta_ne_zero hp hζ P₁ P₂ hR ψ hψ ρ hρ h_delta_bound_4 hwv le_self_pow_six hc₁ h_valuation_bound_11 h_valuation K hK v' group_morphism_eq_of_hom_eq (h_apply c₁ hc₁) hm₁ hm₂
    (hR.order ψ _ _ s hψ hs)
  replace cl_plus_aj_bound := (div_le_div_of_nonneg_left (b := 3) (by positivity) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)).trans cl_plus_aj_bound
  push_cast at cl_plus_aj_bound
  have hb : ∀ j : F, 0 ≤ valuation_log_at v j → min 0 (valuation_log_at w (algebraMap F L j) : ℝ) = 0 := by
    intro j hj
    rw [valuation_compatibility_algebra_map hwv]
    have : (0 : ℤ) ≤ ramification_index_of_height_one (F := F) w * valuation_log_at v j := mul_nonneg (by positivity) hj
    exact min_eq_left (by exact_mod_cast this)
  unfold height_sum_det_lower_bound height_one_weighted_sum p_to_the_one_fourth_bound
  rw [hb _ h₁, hb _ h₂, ← hcard]
  have e : (N : ℝ) * (ramification_index_of_height_one (F := F) w * ((s.card : ℝ) / 3)) =
      (N * s.card * ramification_index_of_height_one (F := F) w : ℝ) / 3 := by ring
  linarith

end valuation_height_bounds_3
