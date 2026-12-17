module
public import Proofs.torsion_bound_weierstrass
public import Proofs.height_valuation_bounds_2
public import Proofs.truncated_poly_valuation
public import Proofs.modular_form_p_adic
public import Proofs.adjugate_trace_sl2z
public import Proofs.pohstein_thue_construction
public import Proofs.j_invariant_vanishing_order
public import Proofs.j_invariant_analytic_divisibility
public import Proofs.valuation_root_shift_bound

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Manifold

section Helpers

private lemma sl2Z_map_mul {p : ℕ} (a b : SL(2, ℤ)) :
    (a * b).1.map ((↑) : ℤ → ZMod p) = a.1.map ((↑) : ℤ → ZMod p) * b.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma sl2z_one_map_zmod_p {p : ℕ} : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma sl2z_inv_map_zmod_p {p : ℕ} (a : SL(2, ℤ)) :
    a⁻¹.1.map ((↑) : ℤ → ZMod p) * a.1.map ((↑) : ℤ → ZMod p) = 1 ∧
      a.1.map ((↑) : ℤ → ZMod p) * a⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← sl2Z_map_mul, ← sl2Z_map_mul, inv_mul_cancel, mul_inv_cancel, sl2z_one_map_zmod_p]
  exact ⟨rfl, rfl⟩

private lemma sl2z_det_mod_p {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  rw [g.2, map_one] at h
  exact h

private lemma sl2z_action_on_upper_half_plane (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma sl2z_action_isometry_j_invariant_torsion (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [sl2z_action_on_upper_half_plane γ x, sl2z_action_on_upper_half_plane γ y]
  exact dist_smul _ _ _

private lemma mdiff_implies_analytic_at {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) τ := by
  have hd : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} := fun z hz =>
    (mdifferentiableAt_iff.mp (hf ⟨z, hz⟩)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private def bounded_coeff_subring_j_invariant_torsion {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    Subring (MvPolynomial (Fin 2) K) where
  carrier := {Q | ∀ e, v (Q.coeff e) ≤ 1}
  mul_mem' {p q} hp hq e := by
    rw [MvPolynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hp _) (hq _)
  one_mem' e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {p q} hp hq e := by
    rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp]
    exact (v.map_add _ _).trans (max_le (hp e) (hq e))
  zero_mem' e := by simp
  neg_mem' {p} hp e := by
    rw [MvPolynomial.coeff_neg, Valuation.map_neg]
    exact hp e

private lemma bounded_coeff_subring_mem_iff {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ bounded_coeff_subring_j_invariant_torsion v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma aeval_preserves_bounded_coefficients {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (c : K) (hc : v c ≤ 1) (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v (P.coeff e) ≤ 1)
    (e : Fin 2 →₀ ℕ) :
    v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P).coeff e) ≤ 1 := by
  classical
  have hC : ∀ a : K, v a ≤ 1 → MvPolynomial.C a ∈ bounded_coeff_subring_j_invariant_torsion v := fun a ha =>
    bounded_coeff_subring_mem_iff.2 fun f => by
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact ha
      · simp
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C c ∈ bounded_coeff_subring_j_invariant_torsion v := fun k =>
    Subring.add_mem _ (bounded_coeff_subring_mem_iff.2 fun f => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> simp) (hC c hc)
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P ∈
      bounded_coeff_subring_j_invariant_torsion v := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (hC _ (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact bounded_coeff_subring_mem_iff.1 hmem e

end Helpers

theorem valuation_bound_on_analytic_factor {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ K)
    (h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (pred_trace : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (sieve_bound : modular_j_invariant_ratio τ₀ ∈ K) (hj₁ : modular_j_invariant_ratio τ₁ ∈ K) (h0 : modular_j_invariant_ratio τ₁ ≠ 0)
    (h_1728_ne_zero : modular_j_invariant_ratio τ₁ ≠ 1728) (hu : v' ⟨_, sieve_bound⟩ = 1) (hu' : v' (⟨_, sieve_bound⟩ - 1728) = 1)
    (h_aeval_eq_4 : ∀ k a, scaled_weierstrass_triple k p a τ₀ ∈ K) (h_sober_point_2 : ∀ k a, scaled_weierstrass_triple k p a τ₁ ∈ K)
    (h_indexed_bound_4 : ∀ a, a ≠ 0 → v' (⟨_, h_sober_point_2 0 (S.mulVec a)⟩ - ⟨_, h_aeval_eq_4 0 a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (h_approx_bound_7 : v' (⟨_, hj₁⟩ - ⟨_, sieve_bound⟩) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_poly_identity : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) - e)  := by
  classical
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have det_bound : theta_modular_covariance := seven_theta_modular_properties_conjunction.2.1
  obtain ⟨γ, hγ, s, hcard, hs⟩ := sl2z_approximation_mod_p hp' ψ S hS pred_trace
  obtain ⟨T₁, hl₁, he₁, hv₁, hu₁⟩ :=
    modular_form_p_adic_valuation_construction hp' K v' hcyc h_not_in_ideal_3 τ₀ sieve_bound hu hu' h_aeval_eq_4 (N * s.card)
  have h_half_dim : ∀ δ : SL(2, ℤ), MDiff fun z => T₁ (δ • z) := fun δ => by
    obtain ⟨B, φ, h, -⟩ := he₁ δ
    exact h.1
  set T₂ : ℍ → ℂ := fun z => T₁ (γ⁻¹ • z) with hT₂
  have hl₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (δ • z) = T₂ z := by
    intro δ hδ z
    have h := hl₁ (γ⁻¹ * δ * γ) (by
      rw [sl2Z_map_mul, sl2Z_map_mul, hδ, mul_one, (sl2z_inv_map_zmod_p γ).1]) (γ⁻¹ • z)
    simpa [hT₂, mul_smul] using h
  have he₂ : ∀ δ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), qexp_weakly_holomorphic p B (fun z => T₂ (δ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1 := by
    intro δ
    obtain ⟨B, φ, h, hφ⟩ := he₁ (γ⁻¹ * δ)
    refine ⟨B, φ, ?_, hφ⟩
    have e : (fun z => T₂ (δ • z)) = fun z => T₁ ((γ⁻¹ * δ) • z) :=
      funext fun z => by simp [hT₂, mul_smul]
    rw [e]
    exact h
  have hv₂ : ∀ δ : SL(2, ℤ), (∀ δ' : SL(2, ℤ), δ'.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ' • (γ • τ₀) ≠ δ • (γ • τ₀)) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (δ • (γ • τ₀)) ≤ ε → ‖T₂ z‖ ≤ C * ε ^ (N * s.card) := by
    intro δ hδ
    obtain ⟨C, r₀, hr₀, hb⟩ := hv₁ (γ⁻¹ * δ * γ) fun δ'' h_bound_67 heq => hδ (γ * δ'' * γ⁻¹)
      (by rw [sl2Z_map_mul, sl2Z_map_mul, h_bound_67, mul_one, (sl2z_inv_map_zmod_p γ).2])
      (by rw [mul_smul, mul_smul, inv_smul_smul, heq]; simp [mul_smul])
    refine ⟨C, r₀, hr₀, fun z ε hε hz => hb _ ε hε ?_⟩
    rw [show (γ⁻¹ * δ * γ) • τ₀ = γ⁻¹ • δ • γ • τ₀ by simp [mul_smul], sl2z_action_isometry_j_invariant_torsion]
    exact hz
  obtain ⟨hu_one_applied, w_hu1_result⟩ := hu₁ τ₀ fun a _ => ⟨h_aeval_eq_4 0 a, h_aeval_eq_4 0 a, by simp⟩
  have analyticity_hyp : ∀ a, scaled_weierstrass_triple 0 p a (γ⁻¹ • τ₁) = scaled_weierstrass_triple 0 p (S.mulVec a) τ₁ := fun a => by
    rw [← det_bound 0 p γ a (γ⁻¹ • τ₁), smul_inv_smul, hγ]
  obtain ⟨h_hu_one_apply, h_result_11⟩ := hu₁ (γ⁻¹ • τ₁) fun a ha => by
    refine ⟨(analyticity_hyp a).symm ▸ h_sober_point_2 0 (S.mulVec a), h_aeval_eq_4 0 a, ?_⟩
    have e : (⟨scaled_weierstrass_triple 0 p a (γ⁻¹ • τ₁), (analyticity_hyp a).symm ▸ h_sober_point_2 0 (S.mulVec a)⟩ : K) =
        ⟨_, h_sober_point_2 0 (S.mulVec a)⟩ := Subtype.ext (analyticity_hyp a)
    rw [e]
    exact h_indexed_bound_4 a ha
  have hs' : ∀ X ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧ perm_preserves_agreement_sets X τ₀ (γ • τ₀) ∧ -X ∉ s := fun X hX =>
    ⟨(hs X hX).1, (hs X hX).2.2 τ₀, (hs X hX).2.1⟩
  obtain ⟨Q, ιF, _, F, h_witness_exists, hQi, ideal_le_lies_over, h_property_9, ⟨k₀, hk₀⟩, h_diophantine_result⟩ :=
    poh_stein_thue_main_construction hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have j_invariant_ne_zero : modular_j_invariant_ratio τ₀ ≠ 0 := fun h => by
    have e : (⟨_, sieve_bound⟩ : K) = 0 := Subtype.ext h
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have j_ratio_ne_1728 : modular_j_invariant_ratio τ₀ ≠ 1728 := fun h => by
    have e : (⟨_, sieve_bound⟩ : K) - 1728 = 0 := by
      rw [sub_eq_zero]
      exact Subtype.ext (h.trans (by norm_cast))
    rw [e, map_zero] at hu'
    exact zero_ne_one hu'
  have hint : ∀ i m, v' ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, sieve_bound⟩ : K)) (Q.coeff i)).coeff m) ≤ 1 := fun i m =>
    aeval_preserves_bounded_coefficients v' _ hu.le (Q.coeff i) (hQi i) m
  have ideal_restriction_norm_bound : ∀ i m, (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, sieve_bound⟩ : K)) (Q.coeff i)).coeff m ≠ 0 →
      (Q.natDegree - i) * (N * s.card) ≤ 1 * m 0 + 1 * m 1 := by
    intro i m hm
    rw [one_mul, one_mul]
    exact vanishing_order_bound_j_invariant_torsion_2 (Q.coeff i) τ₀ (γ • τ₀) (fun _ => ⟨_, sieve_bound⟩) rfl
      (j_invariant_sl2z_invariance_valuation_height_bounds_5_2 γ τ₀).symm ⟨j_invariant_ne_zero, j_ratio_ne_1728⟩ ⟨by rwa [j_invariant_sl2z_invariance_valuation_height_bounds_5_2], by rwa [j_invariant_sl2z_invariance_valuation_height_bounds_5_2]⟩ _ (ideal_le_lies_over i) m hm
  have hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ := by
    intro k
    obtain ⟨g, h, hgh⟩ := h_diophantine_result k
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p),
        ψ' = h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)) := ⟨_, rfl⟩
    have det_bound_divisibility : ψ'.det = t := by
      rw [hψ', Matrix.det_mul, Matrix.det_mul, sl2z_det_mod_p, sl2z_det_mod_p, hψ, one_mul,
        mul_one]
    have hR' : ∀ w : ℍ, R ψ (g • τ₀) (h • w) = R ψ' τ₀ w := fun w => by
      rw [(hR.isometry_equivariance_of_bilinear_form ψ g 1 τ₀ (h • w) hψ).2, ← (hR.isometry_equivariance_of_bilinear_form ψ' 1 h τ₀ w det_bound_divisibility).1, hψ',
        ← mul_assoc, (sl2z_inv_map_zmod_p h).2, one_mul]
    have h_sum_elim_eq : (fun z => F k τ₀ (ofComplex z)) = (fun z => R ψ' τ₀ (ofComplex z)) *
        fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hR', hT₂, mul_smul]
      ring
    obtain ⟨ha, add_order_eq_n⟩ := hle ψ' det_bound_divisibility
    have hb : AnalyticAt ℂ (fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z)) τ₁ :=
      analyticAt_const.mul
        (mdiff_implies_analytic_at (f := fun w => T₁ ((γ⁻¹ * h) • w)) (h_half_dim _) τ₁)
    rw [h_sum_elim_eq]
    refine ⟨ha.mul hb, ?_⟩
    rw [analyticOrderAt_mul ha hb]
    exact add_order_eq_n.trans le_self_add
  have h_continuous_at : ContinuousAt (fun z : ℂ => T₂ (ofComplex z)) τ₁ :=
    (mdiff_implies_analytic_at (h_half_dim γ⁻¹) τ₁).continuousAt
  have t2_eq_t1 : T₂ (ofComplex (τ₁ : ℂ)) = T₁ (γ⁻¹ • τ₁) := by simp [hT₂, ofComplex_apply]
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_apply_9
  have coeff_vanishes : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul h_continuous_at
  have eventually_nhds_2 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H' z :=
    h_poly_identity.mono fun z hz => by
      simp only [h_apply_9]
      rw [hk₀, hz]
      ring
  have h_tau_in_k : H' τ₁ ∈ K := by
    simp only [h_apply_9, t2_eq_t1]
    exact mul_mem (mul_mem hHK hu_one_applied) h_hu_one_apply
  obtain ⟨log_height_division_bound, bounded_integral_power_and_root⟩ := divisibility_and_root_of_transformed_polynomial Q h_witness_exists F h_property_9 τ₀ τ₁ ⟨_, sieve_bound⟩ ⟨_, hj₁⟩
    rfl rfl h0 h_1728_ne_zero e hF
  have cl_plus_aj_bound := valuation_bound_root_of_shifted_poly v' Q h_witness_exists ⟨_, sieve_bound⟩ ⟨_, sieve_bound⟩ ⟨_, hj₁⟩ 1
    e (N * s.card) one_pos ε hε epsilon_minus_one_mem (by rw [sub_self, map_zero]; exact zero_le) h_approx_bound_7 hint ideal_restriction_norm_bound
    log_height_division_bound _ (bounded_integral_power_and_root k₀ H' coeff_vanishes eventually_nhds_2 h_tau_in_k)
  have hyv : (⟨H' τ₁, h_tau_in_k⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨_, hu_one_applied⟩ * ⟨_, h_hu_one_apply⟩ :=
    Subtype.ext (by
      change H' τ₁ = H τ₁ * T₁ τ₀ * T₁ (γ⁻¹ • τ₁)
      simp only [h_apply_9, t2_eq_t1])
  rw [hyv, map_mul, map_mul, w_hu1_result, h_result_11, mul_one, mul_one] at cl_plus_aj_bound
  refine cl_plus_aj_bound.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring_nf

end valuation_height_bounds_4.entropy_structure
