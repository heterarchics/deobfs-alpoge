module
public import Proofs.torsion_bound_weierstrass
public import Proofs.height_valuation_bounds_2
public import Proofs.truncated_poly_valuation
public import Proofs.adjugate_trace_sl2z
public import Proofs.pohstein_thue_construction
public import Proofs.j_invariant_analytic_divisibility
public import Proofs.valuation_root_shift_bound
import Proofs.modular_construction_holds

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open diophantine_approximation_height_bounds IsDedekindDomain NumberField Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma sl2z_det_one_mod_p_j_invariant_torsion_3 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

private lemma sl2z_mul_compat_mod_p (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma sl2z_inverse_mod_p (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * g⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← sl2z_mul_compat_mod_p, mul_inv_cancel]
  simp

private lemma sl2z_mulvec_inverse_cancels_mod_p (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, sl2z_inverse_mod_p, Matrix.one_mulVec]

private lemma sl2z_mulvec_nonzero_mod_p (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := fun h => ha (by
  have e := sl2z_mulvec_inverse_cancels_mod_p g⁻¹ a
  rw [inv_inv, h, Matrix.mulVec_zero] at e
  exact e.symm)

private lemma std_add_char_is_primitive_root_j_invariant_torsion_2 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have house_pow_le_pow_house : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma cyclotomic_values_in_subfield {M : Type} [Field M] {κ : M →+* ℂ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ p) (K : Subfield ℂ) (hK : ∀ x : M, κ x ∈ K) :
    ∀ x ∈ cyclotomic_subring p, x ∈ K := by
  have hκ : IsPrimitiveRoot (κ ζ) p := hζ.map_of_injective κ.injective
  obtain ⟨i, -, hi⟩ := hκ.eq_pow_of_pow_eq_one std_add_char_is_primitive_root_j_invariant_torsion_2.pow_eq_one
  have hle : cyclotomic_subring p ≤ K.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← hi, ← map_pow]
    exact hK _
  exact fun x hx => hle hx

private lemma pocklington_reduction_exists {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (g h : SL(2, ℤ)) :
    ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t ∧
      ∀ τ z : ℍ, R ψ (g • τ) (h • z) = R ψ' τ z := by
  have h₁ : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [Matrix.det_mul, sl2z_det_one_mod_p_j_invariant_torsion_3, mul_one, hψ]
  have hd : (h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p))).det = t := by
    rw [Matrix.det_mul, sl2z_det_one_mod_p_j_invariant_torsion_3, one_mul, h₁]
  refine ⟨_, hd, fun τ z => ?_⟩
  rw [(hR.isometry_equivariance_of_bilinear_form ψ g h τ (h • z) hψ).2]
  have e := (hR.isometry_equivariance_of_bilinear_form _ g h τ z hd).1
  rwa [← Matrix.mul_assoc, sl2z_inverse_mod_p, Matrix.one_mul] at e

end Helpers

theorem pocklington_valuation_bound {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M] {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (P : Weierstrass_cyclotomic_data L M W p κ ζ) {w'' : HeightOneSpectrum (𝓞 M)}
    {w : HeightOneSpectrum (𝓞 L)} (hwv : lies_over_height_one w'' w) (h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (j_invariant_variant W - c) < 1) (K : Subfield ℂ)
    (hK : ∀ x : M, κ x ∈ K) (v' : Valuation K ℝ≥0) (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum κ w'' K hK v')
    (h_apply : modular_values_in_subfield K p c) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (pred_trace : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (γ₀ : SL(2, ℤ)) (h_tau0_nonneg : P.τ = γ₀ • τ₀) (sieve_bound : modular_j_invariant_ratio τ₀ ∈ K) (hj₁ : modular_j_invariant_ratio τ₁ ∈ K)
    (h0 : modular_j_invariant_ratio τ₁ ≠ 0) (h_1728_ne_zero : modular_j_invariant_ratio τ₁ ≠ 1728)
    (h_aeval_eq_4 : ∀ k a, scaled_weierstrass_triple k p a τ₀ ∈ K) (h_sober_point_2 : ∀ k a, scaled_weierstrass_triple k p a τ₁ ∈ K)
    (h_indexed_bound_4 : ∀ k a, a ≠ 0 → v' (⟨_, h_sober_point_2 k (S.mulVec a)⟩ - ⟨_, h_aeval_eq_4 k a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (h_v_le_eps : v' (⟨_, sieve_bound⟩ - (c : K)) ≤ ε)
    (v_prime_bound : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_poly_identity : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  classical
  obtain ⟨-, det_bound, h_w_le_lift, -, noetherian_implies_local_constancy, h_tau, -⟩ := seven_theta_modular_properties_conjunction
  obtain ⟨h_gen_membership, h_all_in_o, -, left_kernel_of_one_minus_eps, -, -⟩ := j_invariant_six_properties_conjunction
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hcyc := cyclotomic_values_in_subfield hζ K hK
  obtain ⟨g, hg⟩ := modular_existence_sl2z det_bound h_w_le_lift noetherian_implies_local_constancy h_tau symmetric_function_factorization_holds h_gen_membership left_kernel_of_one_minus_eps
    single_function_q_expansion_conjecture_valuation_height_bounds_5_2 vector_q_expansion_conjecture_valuation_height_bounds_5_2 hΔ hp' hζ P hwv h_j_pow_eq_w_pow hc hjc K hK v' group_morphism_eq_of_hom_eq h_apply
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : SL(2, ℤ), γ₀ * g₁ = g := ⟨γ₀⁻¹ * g, mul_inv_cancel_left _ _⟩
  have hm₀ : valuation_closeness_condition κ w'' p (index_select_by_c c) τ₀ (special_point_in_upper_half_plane c) g₁ K v' := by
    intro a ha
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hg _ (sl2z_mulvec_nonzero_mod_p γ₀ ha)
    have e₁ : scaled_weierstrass_triple (index_select_by_c c) p a τ₀ =
        scaled_weierstrass_triple (index_select_by_c c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) P.τ := by
      rw [h_tau0_nonneg, det_bound]
    have e₂ : scaled_weierstrass_triple (index_select_by_c c) p a (g₁ • special_point_in_upper_half_plane c) =
        scaled_weierstrass_triple (index_select_by_c c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) (g • special_point_in_upper_half_plane c) := by
      rw [← det_bound (index_select_by_c c) p γ₀ a, smul_smul, hg₁]
    have hk₁ : scaled_weierstrass_triple (index_select_by_c c) p a τ₀ ∈ K := by rw [e₁]; exact h₁
    have hk₂ : scaled_weierstrass_triple (index_select_by_c c) p a (g₁ • special_point_in_upper_half_plane c) ∈ K := by rw [e₂]; exact h₂
    have q₁ : (⟨_, hk₁⟩ : K) = ⟨_, h₁⟩ := Subtype.ext e₁
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    exact ⟨hk₁, hk₂, by rw [q₂]; exact hle₂, by rw [q₁, q₂]; exact hlt⟩
  obtain ⟨γ, h_gamma_exists_2, s, hscard, hs⟩ := sl2z_approximation_mod_p hp' ψ S hS pred_trace
  have hm₁ : valuation_closeness_condition κ w'' p (index_select_by_c c) τ₁ (special_point_in_upper_half_plane c) (γ * g₁) K v' := by
    intro b' hb'
    obtain ⟨a, rfl⟩ : ∃ a, S.mulVec a = b' :=
      ⟨(γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b', by rw [← h_gamma_exists_2]; exact sl2z_mulvec_inverse_cancels_mod_p γ b'⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hb' (Matrix.mulVec_zero S)
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hm₀ a ha
    have e₂ : scaled_weierstrass_triple (index_select_by_c c) p (S.mulVec a) ((γ * g₁) • special_point_in_upper_half_plane c) =
        scaled_weierstrass_triple (index_select_by_c c) p a (g₁ • special_point_in_upper_half_plane c) := by
      rw [← h_gamma_exists_2, mul_smul, det_bound]
    have hk₂ : scaled_weierstrass_triple (index_select_by_c c) p (S.mulVec a) ((γ * g₁) • special_point_in_upper_half_plane c) ∈ K := by
      rw [e₂]; exact h₂
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    refine ⟨h_sober_point_2 _ _, hk₂, by rw [q₂]; exact hle₂, ?_⟩
    rw [q₂, ← sub_add_sub_cancel _ (⟨_, h_aeval_eq_4 (index_select_by_c c) a⟩ : K)]
    exact Valuation.map_add_lt _ (h_indexed_bound_4 _ a ha) hlt
  obtain ⟨T₁, hl₁, he₁, hv₁, hv_bound, hu₁⟩ := main_existence_theorem_valuation_height_bounds_5_2 det_bound h_w_le_lift h_tau
    matrix_factorization_finite_set_holds left_kernel_of_one_minus_eps vector_q_expansion_conjecture_valuation_height_bounds_5_2 hp' hζ hwv h_j_pow_eq_w_pow hc K hK v' group_morphism_eq_of_hom_eq h_apply hm₀
    (N * s.card)
  obtain ⟨T₂, hl₂, he₂, hv₂, aux_bound, hu₂⟩ := main_existence_theorem_valuation_height_bounds_5_2 det_bound h_w_le_lift h_tau
    matrix_factorization_finite_set_holds left_kernel_of_one_minus_eps vector_q_expansion_conjecture_valuation_height_bounds_5_2 hp' hζ hwv h_j_pow_eq_w_pow hc K hK v' group_morphism_eq_of_hom_eq h_apply hm₁
    (N * s.card)
  have hs' : ∀ X ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧
      perm_preserves_agreement_sets X (g₁ • special_point_in_upper_half_plane c) ((γ * g₁) • special_point_in_upper_half_plane c) ∧ -X ∉ s := by
    intro X hX
    obtain ⟨hh, hneg, h_apply_3⟩ := hs X hX
    exact ⟨hh, by rw [mul_smul]; exact h_apply_3 _, hneg⟩
  obtain ⟨Q, ιF, _, F, h_witness_exists, hQi, ideal_le_lies_over, h_one_le_gr, ⟨k₀, hk₀⟩, h_diophantine_result⟩ :=
    poh_stein_thue_main_construction hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hF : ∀ i, AnalyticAt ℂ (fun z => F i τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F i τ₀ (ofComplex z)) τ₁ := by
    intro i
    obtain ⟨g', h', hgh⟩ := h_diophantine_result i
    obtain ⟨ψ', hψ', h_range_iff⟩ := pocklington_reduction_exists hR hψ g' h'
    obtain ⟨B, φ, exp_nilpotent_intertiner, -⟩ := he₂ h'
    have hT : AnalyticAt ℂ (fun z => T₂ (h' • ofComplex z)) τ₁ :=
      (UpperHalfPlane.mdifferentiable_iff.1 exp_nilpotent_intertiner.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    have hB : AnalyticAt ℂ (fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z)) τ₁ :=
      analyticAt_const.mul hT
    have hA := hle ψ' hψ'
    have q : (fun z => F i τ₀ (ofComplex z)) =
        (fun z => R ψ' τ₀ (ofComplex z)) * fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, h_range_iff, mul_assoc]
    rw [q]
    refine ⟨hA.1.mul hB, ?_⟩
    rw [analyticOrderAt_mul hA.1 hB]
    exact le_add_right hA.2
  obtain ⟨log_height_division_bound, bounded_integral_power_and_root⟩ :=
    divisibility_and_root_of_transformed_polynomial Q h_witness_exists F h_one_le_gr τ₀ τ₁ ⟨_, sieve_bound⟩ ⟨_, hj₁⟩ rfl rfl h0 h_1728_ne_zero e hF
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_apply_9
  obtain ⟨B, φ, exp_nilpotent_intertiner, -⟩ := he₂ 1
  have hT₂ : ContinuousAt (fun z => T₂ (ofComplex z)) τ₁ := by
    have h := (UpperHalfPlane.mdifferentiable_iff.1 exp_nilpotent_intertiner.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    simpa only [Function.comp_def, one_smul] using h.continuousAt
  have coeff_vanishes : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hT₂
  have scalar_relation : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H' z := by
    filter_upwards [h_poly_identity] with z hz
    rw [hk₀, hz, h_apply_9]
    ring
  have h_tau_in_k : H' τ₁ ∈ K := by
    simp only [h_apply_9, ofComplex_apply]
    exact mul_mem (mul_mem hHK hv_bound) aux_bound
  set w' : ℕ := if c = 0 then 3 else 2 with hw'
  have h_w_prime_pos : 0 < w' := by rw [hw']; split_ifs <;> norm_num
  have h_w_le_three : (w' : ℝ) ≤ 3 := by rw [hw']; split_ifs <;> norm_num
  have cl_plus_aj_bound := valuation_bound_root_of_shifted_poly v' Q h_witness_exists (c : K) ⟨_, sieve_bound⟩ ⟨_, hj₁⟩ w' e
    (N * s.card) h_w_prime_pos ε hε epsilon_minus_one_mem h_v_le_eps v_prime_bound
    (fun i d => aeval_shift_preserves_coeff_bound v' c (Q.coeff i) (hQi i) d)
    (fun i d hd => vanishing_order_bound_at_cm_point h_all_in_o left_kernel_of_one_minus_eps hc (Q.coeff i) g₁ (γ * g₁) _ (ideal_le_lies_over i) d hd)
    log_height_division_bound _ (bounded_integral_power_and_root k₀ H' coeff_vanishes scalar_relation h_tau_in_k)
  have complex_sign_to_zmod2 : v' ⟨H' τ₁, h_tau_in_k⟩ = v' ⟨H τ₁, hHK⟩ := by
    have q : (⟨H' τ₁, h_tau_in_k⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨T₁ τ₀, hv_bound⟩ * ⟨T₂ τ₁, aux_bound⟩ := by
      ext
      simp [h_apply_9, ofComplex_apply]
    rw [q, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one]
  rw [← complex_sign_to_zmod2]
  refine cl_plus_aj_bound.trans (NNReal.rpow_le_rpow_of_exponent_ge hε epsilon_minus_one_mem ?_)
  rw [hscard]
  have h3 : ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / 3 ≤
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / w' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast h_w_prime_pos) h_w_le_three
  push_cast at h3 ⊢
  linarith

end valuation_height_bounds_4.entropy_structure
