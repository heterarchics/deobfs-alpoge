module
public import Proofs.weierstrass_curve_data
public import Proofs.subgroup_conductor_divisibility
public import Proofs.weierstrass_polynomial_valuation
public import Proofs.weierstrass_valuation_bound_2

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma valuation_gt_one_of_neg {y : L} (hy : valuation_log_at P y < 0) :
    1 < P.valuation L y := by
  by_contra h
  rw [not_lt] at h
  by_cases h0 : P.valuation L y = 0
  · simp [valuation_log_at, h0] at hy
  · have h1 : WithZero.log (P.valuation L y) ≤ 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_le_log h0 one_ne_zero).2 h
    unfold valuation_log_at at hy
    omega

open Classical in
private lemma valuation_smul_preserved (hW : minimal_weierstrass_equation (P.valuation L) W) {S : W.toAffine.Point}
    (hS : integral_point_condition_valuation_height_bounds_5 (P.valuation L) S) (n : ℕ) :
    integral_point_condition_valuation_height_bounds_5 (P.valuation L) (n • S) := by
  have h0 : integral_point_condition_valuation_height_bounds_5 (P.valuation L) (0 : W.toAffine.Point) := Or.inl rfl
  have hneg : integral_point_condition_valuation_height_bounds_5 (P.valuation L) (-S) := by
    simpa using integral_point_condition_valuation_height_bounds_5.sub_2 hW h0 hS
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul]
    simpa using integral_point_condition_valuation_height_bounds_5.sub_2 hW ih hneg

private lemma zmod_smul_nonzero (c : Option (ZMod p)) {m : ZMod p} (hm : m ≠ 0) :
    m • zmod_pair_selector p c ≠ 0 := by
  refine smul_ne_zero hm fun h => ?_
  cases c with
  | none => simpa [zmod_pair_selector] using congrFun h 1
  | some t => simpa [zmod_pair_selector] using congrFun h 0

private lemma nat_cast_nonzero_mod_p_valuation_height_bounds_5 {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hk.2

theorem prime_bound_theorem (hD : height_one_spectrum_weierstrass_data p v P u W e ρ)
    (h : ∀ σ ∈ decomposition_group_at_height_one F P, σ u = u → ∀ a, σ ((e a).xRep 0) = (e a).xRep 0) :
    (p : ℤ) ≤ 24 * valuation_log_at v (p : F) + 1 := by
  classical
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  set H := decomposition_group_at_height_one F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u
  have h_h_pos : 0 < Nat.card H := Nat.card_pos
  have abs_norm_pos : 0 < Nat.card (decomposition_group_at_height_one F P) := Nat.card_pos
  have h_o_pos := hD.valuation_lt_one_pos
  obtain ⟨c0, hc0⟩ : ∃ c, valuation_log_at v (ρ c) < 0 := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_nonneg (s := Finset.univ) fun c _ => hn c
    rw [hD.deficiency_sum] at hs
    omega
  have ideal_restriction_norm_bound : -12 * valuation_log_at v (p : F) ≤ valuation_log_at v (ρ c0) := by
    rw [← hD.deficiency_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have hs : ∑ c ∈ Finset.univ.erase c0, valuation_log_at v (ρ c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hD.root_multiplicity_le_degree_frobenius_polynomial_weights c
    omega
  set g := zmod_pair_selector p c0
  have h_ratio_in_oval : valuation_log_at P (division_polynomial_product W p (e g)) = Nat.card (decomposition_group_at_height_one F P) * valuation_log_at v (ρ c0) := by
    rw [← hD.ratio, hD.local_height_multiplicativity_under_base_change]
  have h_neg_ratio_nonpos : valuation_log_at P (division_polynomial_product W p (e g)) < 0 := by
    rw [h_ratio_in_oval]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast abs_norm_pos) hc0
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ Finset.Ico 1 p, 1 < P.valuation L ((k • e g).xRep 0) := by
    by_contra hn
    push Not at hn
    exact (division_polynomial_valuation_nonneg hD.good hn).not_gt (valuation_gt_one_of_neg h_neg_ratio_nonpos)
  have transition_matrix_existence := nat_cast_nonzero_mod_p_valuation_height_bounds_5 hk
  have cubic_diophantine_bound_for_helper_fn : ∀ m ∈ Finset.Ico 1 p, 1 < P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hm0 := nat_cast_nonzero_mod_p_valuation_height_bounds_5 hm
    have hmul : m • e g = ((m : ZMod p) / k).val • (k • e g) := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ← Nat.cast_smul_eq_nsmul (ZMod p) (_ * _), Nat.cast_mul, ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ transition_matrix_existence]
    rcases valuation_smul_preserved hD.good (Or.inr hkx) ((m : ZMod p) / k).val with h0 | h1
    · rw [← hmul, ← map_nsmul, ← map_zero e] at h0
      exact absurd (hD.injective h0) (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact zmod_smul_nonzero c0 hm0)
    · rwa [hmul]
  have exp_nilpotent_intertiner : ∀ m ∈ Finset.Ico 1 p,
      WithZero.exp (Nat.card H : ℤ) ≤ P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hdvd : (Nat.card H : ℤ) ∣ valuation_log_at P ((m • e g).xRep 0) := by
      refine card_subgroup_divides_conductor P H inf_le_left fun σ hσ => ?_
      have h_sigma_property_2 : σ u = u := MulAction.mem_stabilizer_iff.1 hσ.2
      rw [← map_nsmul]
      exact h σ hσ.1 h_sigma_property_2 _
    have hneg := cubic_diophantine_bound_for_helper_fn m hm
    have h0 : P.valuation L ((m • e g).xRep 0) ≠ 0 := ne_of_gt (zero_lt_one.trans hneg)
    have hlt : 0 < WithZero.log (P.valuation L ((m • e g).xRep 0)) := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log one_ne_zero h0).2 hneg
    rw [← WithZero.le_log_iff_exp_le h0]
    obtain ⟨q, hq⟩ := hdvd
    unfold valuation_log_at at hq
    have zero_character_bounded_denominator : q < 0 := by nlinarith
    nlinarith
  have H_product_rule := Finset.prod_le_prod fun m hm => pow_le_pow_left' (exp_nilpotent_intertiner m hm) 6
  rw [← division_polynomial_valuation_exact_large hD.good cubic_diophantine_bound_for_helper_fn, Finset.prod_const, Nat.card_Ico, ← pow_mul,
    ← WithZero.exp_nsmul] at H_product_rule
  have nonvanishing_log_representation := WithZero.le_log_of_exp_le H_product_rule
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1] at nonvanishing_log_representation
  push_cast at nonvanishing_log_representation
  have add_order_eq_n : valuation_log_at P (division_polynomial_product W p (e g)) ≤ -(6 * ((p : ℤ) - 1) * Nat.card H) := by
    unfold valuation_log_at
    linarith
  rw [h_ratio_in_oval] at add_order_eq_n
  have hcard : (Nat.card (decomposition_group_at_height_one F P) : ℤ) ≤ 12 * Nat.card H := by exact_mod_cast hD.card_le
  have hI0 : (0 : ℤ) ≤ Nat.card (decomposition_group_at_height_one F P) := by positivity
  have h_alg_indep_apply : (0 : ℤ) < Nat.card H := by exact_mod_cast h_h_pos
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg hI0 (show 0 ≤ valuation_log_at v (ρ c0) + 12 * valuation_log_at v (p : F) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 12 * Nat.card H - Nat.card (decomposition_group_at_height_one F P) by linarith) h_o_pos.le,
    mul_pos h_alg_indep_apply (show (0 : ℤ) < p - 1 - 24 * valuation_log_at v (p : F) by linarith)]

end valuation_height_bounds_4
