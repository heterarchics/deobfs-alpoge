module
public import Proofs.modular_valuation_height
public import Proofs.q_expansion_conjecture_2
public import Proofs.valuation_ramification_sum
public import Proofs.sl2_action_mod_p
public import Proofs.modular_form_product
public import Proofs.valuation_coefficient_bounds
import Proofs.lattice_equiv_j_invariant

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma valuation_of_naturals_bounded {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private lemma valuation_lt_one_implies_positive_valuation_height_bounds_5_2 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < valuation_log_at v x := by
  have kernel_nonzero : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valuation_log_at
  rw [neg_pos, WithZero.log_lt_iff_lt_exp kernel_nonzero, WithZero.exp_zero]
  exact h

private lemma pow_two_le_iff_le {a b : ℝ} (h : (2 : ℝ≥0) ^ a ≤ (2 : ℝ≥0) ^ b) : a ≤ b := by
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat] at h'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h'

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [NumberField F] [NumberField L] [FiniteDimensional F L] [IsGalois F L] in
private lemma tau_eq_image_of_c4 (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : Weierstrass_cyclotomic_data F L W p ι ζ) :
    modular_j_invariant_ratio P.τ = ι (algebraMap F L (j_invariant_variant W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have delta_ne_zero_4 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [j_invariant_equality_for_weierstrass_curve left_kernel_of_one_minus_eps _ delta_ne_zero_4 Λ hΛ P.τ hτ]
  simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_bound_via_height_one {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hwv : lies_over_height_one w v) {ι : L →+* ℂ} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K)
    (v' : Valuation K ℝ≥0) (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') {j : F} {c : ℕ}
    (hj : v.valuation F (j - c) < 1) :
    v' ⟨ι (algebraMap F L (j - c)), hK _⟩ ≤ (2 : ℝ≥0) ^ (-(ramification_index_of_height_one (F := F) w : ℤ)) := by
  by_cases h0 : j - c = 0
  · have : (⟨ι (algebraMap F L (j - c)), hK _⟩ : K) = 0 := by
      ext
      simp [h0]
    rw [this, map_zero]
    positivity
  rw [group_morphism_eq_of_hom_eq _ ((map_ne_zero _).2 h0), valuation_compatibility_algebra_map hwv]
  have h1 : 1 ≤ valuation_log_at v (j - c) := valuation_lt_one_implies_positive_valuation_height_bounds_5_2 h0 hj
  apply zpow_le_zpow_right₀ one_le_two
  have : (0 : ℤ) ≤ ramification_index_of_height_one (F := F) w := by positivity
  nlinarith

theorem main_lower_bound_on_rho
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : Weierstrass_cyclotomic_data F L W₁ p ι ζ)
    (P₂ : Weierstrass_cyclotomic_data F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    (h_delta_bound_3 : ρ ≠ 0) {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hc₁ : v.valuation F (j_invariant_variant W₁ - c) < 1) (hc₂ : v.valuation F (j_invariant_variant W₂ - c) < 1)
    {g₁ g₂ : SL(2, ℤ)} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') (h_apply : modular_values_in_subfield K p c)
    (hm₁ : valuation_closeness_condition ι w p (index_select_by_c c) P₁.τ (special_point_in_upper_half_plane c) g₁ K v')
    (hm₂ : valuation_closeness_condition ι w p (index_select_by_c c) P₂.τ (special_point_in_upper_half_plane c) g₂ K v')
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧ perm_preserves_agreement_sets X (g₁ • special_point_in_upper_half_plane c) (g₂ • special_point_in_upper_half_plane c) ∧ -X ∉ s) :
    (N * s.card * ramification_index_of_height_one (F := F) w : ℝ) / 3 ≤ valuation_log_at w ρ := by
  classical
  set μ₀ := N * s.card with hμ₀
  set e' : ℕ := if c = 0 then 3 else 2 with coroot_commutes_with_other_e
  have e_prime_pos_2 : 0 < e' := by rw [coroot_commutes_with_other_e]; split_ifs <;> norm_num
  have h_approx_10 : (e' : ℝ) ≤ 3 := by rw [coroot_commutes_with_other_e]; split_ifs <;> norm_num
  obtain ⟨T₁, hl₁, he₁, hv₁, hv_bound, hu₁⟩ := modular_form_growth det_bound h_w_le_lift h_tau h_jacobian_comp
    left_kernel_of_one_minus_eps h_q_lt_two_pow hp hζ hwv le_self_pow_six hc K hK v' group_morphism_eq_of_hom_eq h_apply hm₁ μ₀
  obtain ⟨T₂, hl₂, he₂, hv₂, aux_bound, hu₂⟩ := modular_form_growth det_bound h_w_le_lift h_tau h_jacobian_comp
    left_kernel_of_one_minus_eps h_q_lt_two_pow hp hζ hwv le_self_pow_six hc K hK v' group_morphism_eq_of_hom_eq h_apply hm₂ μ₀
  obtain ⟨Q, h_witness_exists, hQi, ideal_le_lies_over, h_one_le_gr⟩ := existence_of_vanishing_multivariate_polynomial_valuation_height_bounds_5 card_lower_bound_2 hζ hR ψ hψ K hK v' group_morphism_eq_of_hom_eq s hs hl₁ hl₂
    he₁ he₂ hv₁ hv₂
  have hj₁ : modular_j_invariant_ratio P₁.τ ∈ K := (tau_eq_image_of_c4 left_kernel_of_one_minus_eps hΔ₁ P₁) ▸ hK _
  have hj₂ : modular_j_invariant_ratio P₂.τ ∈ K := (tau_eq_image_of_c4 left_kernel_of_one_minus_eps delta_ne_zero P₂) ▸ hK _
  have hy : R ψ P₁.τ P₂.τ * T₁ P₁.τ * T₂ P₂.τ ∈ K :=
    mul_mem (mul_mem (hρ ▸ hK ρ) hv_bound) aux_bound
  set x : Fin 2 → K := ![⟨_, hj₁⟩, ⟨_, hj₂⟩] with hx
  set y : K := ⟨_, hy⟩ with h_y_def_2
  have bounded_integral_power_and_root := h_one_le_gr P₁.τ P₂.τ hj₁ hj₂ hy
  have h_approx_bound_6 : ∀ k, v' (x k - (c : K)) ≤ (2 : ℝ≥0) ^ (-(ramification_index_of_height_one (F := F) w : ℤ)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : x 0 - (c : K) = ⟨ι (algebraMap F L (j_invariant_variant W₁ - c)), hK _⟩ := by
        ext
        simp [x, tau_eq_image_of_c4 left_kernel_of_one_minus_eps hΔ₁ P₁]
      rw [e]
      exact valuation_bound_via_height_one hwv K hK v' group_morphism_eq_of_hom_eq hc₁
    · have e : x 1 - (c : K) = ⟨ι (algebraMap F L (j_invariant_variant W₂ - c)), hK _⟩ := by
        ext
        simp [x, tau_eq_image_of_c4 left_kernel_of_one_minus_eps delta_ne_zero P₂]
      rw [e]
      exact valuation_bound_via_height_one hwv K hK v' group_morphism_eq_of_hom_eq hc₂
  have h2_applied : (2 : ℝ≥0) ^ (-(ramification_index_of_height_one (F := F) w : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by simp)
  have hint : ∀ k, v' ((fun _ => (c : K)) k) ≤ 1 ∧ v' (x k) ≤ 1 := by
    intro k
    refine ⟨valuation_of_naturals_bounded v' c, ?_⟩
    have e : x k = (x k - (c : K)) + (c : K) := by ring
    rw [e]
    exact (v'.map_add _ _).trans
      (max_le ((h_approx_bound_6 k).trans h2_applied) (valuation_of_naturals_bounded v' c))
  have cl_plus_aj_bound := h_vars_subset K v' μ₀ (fun _ => e') (fun _ => (c : K)) x Q y (fun _ => e_prime_pos_2) h_witness_exists hint
    (fun i m => aeval_shift_preserves_coeff_bound v' c _ (hQi i) m)
    (fun i m hm => vanishing_order_bound_at_cm_point h_all_in_o left_kernel_of_one_minus_eps hc _ g₁ g₂ _ (ideal_le_lies_over i) m hm) bounded_integral_power_and_root
  have hyv : v' y = (2 : ℝ≥0) ^ (-valuation_log_at w ρ) := by
    have e : y = ⟨ι ρ, hK ρ⟩ * ⟨_, hv_bound⟩ * ⟨_, aux_bound⟩ := by
      ext
      simp [y, hρ]
    rw [e, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one, group_morphism_eq_of_hom_eq ρ h_delta_bound_3]
  set B : ℝ≥0 := (2 : ℝ≥0) ^ (-(ramification_index_of_height_one (F := F) w : ℝ) / e') with hB
  have hsup : (⨆ k, (v' (x k - (fun _ => (c : K)) k) : ℝ≥0) ^ ((1 : ℝ) / e')) ≤ B := by
    refine ciSup_le fun k => ?_
    have h1 := NNReal.rpow_le_rpow (h_approx_bound_6 k) (by positivity : (0 : ℝ) ≤ 1 / e')
    refine h1.trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hfin := cl_plus_aj_bound.trans (pow_le_pow_left₀ (by positivity) hsup μ₀)
  rw [hyv, hB, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_intCast] at hfin
  have exp_nilpotent_intertiner := pow_two_le_iff_le hfin
  have key : (ramification_index_of_height_one (F := F) w : ℝ) * μ₀ / e' ≤ valuation_log_at w ρ := by
    have : -(ramification_index_of_height_one (F := F) w : ℝ) / e' * μ₀ = -((ramification_index_of_height_one (F := F) w : ℝ) *
      μ₀ / e') := by ring
    rw [Int.cast_neg] at exp_nilpotent_intertiner
    linarith
  have h3 : (ramification_index_of_height_one (F := F) w : ℝ) * μ₀ / 3 ≤ (ramification_index_of_height_one (F := F) w : ℝ) * μ₀ / e' :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast e_prime_pos_2) h_approx_10
  have eval_rename_sum_inr_eq_aeval_map : (N * s.card * ramification_index_of_height_one (F := F) w : ℝ) / 3 =
      (ramification_index_of_height_one (F := F) w : ℝ) * μ₀ / 3 := by
    rw [hμ₀]
    push_cast
    ring
  rw [eval_rename_sum_inr_eq_aeval_map]
  exact h3.trans key

end valuation_height_bounds_4
