module
public import Proofs.analytic_torsion_convergence
public import Proofs.weierstrass_lattice_extension
public import Proofs.modular_form_analyticity
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve Filter Topology Complex

def indicator_or_prime (p i : ℕ) : ℤ := if i < p then 1 else p

def truncated_index (p i : ℕ) : ℤ := if i < p then i else 0

def capped_prime (p i : ℕ) : ℤ := if i < p then p else 1

def slope_or_p {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : ℕ :=
  if a 0 = 0 then p else (a 1 / a 0).val

private noncomputable def period_pair_from_upper_half_plane_valuation_height_bounds_5_3 (τ : UpperHalfPlane) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := 2 * (Real.pi : ℂ) / μ * τ
  ω₂ := 2 * (Real.pi : ℂ) / μ
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    have hc : 2 * (Real.pi : ℂ) / μ ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero two_ne_zero this) hμ
    have h0 : (s : ℂ) * τ + t = 0 := by
      have : 2 * (Real.pi : ℂ) / μ * ((s : ℂ) * τ + t) = 0 := by
        rw [← hst]; simp only [Complex.real_smul]; ring
      exact (mul_eq_zero.mp this).resolve_left hc
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
    simp at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    have hs : s = 0 := by
      rcases hasFDeriv_im_of_hasDerivAt with h | h
      · exact h
      · exact absurd h τ.im_pos.ne'
    subst hs
    simp at hasFDeriv_re_of_hasDerivAt
    exact ⟨rfl, hasFDeriv_re_of_hasDerivAt⟩

theorem exists_period_pair_with_given_periods {τ μ : ℂ} (hτ : 0 < τ.im) (hμ : μ ≠ 0) :
    ∃ L : PeriodPair, L.ω₁ = 2 * Real.pi / μ * τ ∧ L.ω₂ = 2 * Real.pi / μ :=
  ⟨period_pair_from_upper_half_plane_valuation_height_bounds_5_3 ⟨τ, hτ⟩ μ hμ, rfl, rfl⟩

private lemma discriminant_via_mu_and_modular_form {W : WeierstrassCurve ℂ} {τ : UpperHalfPlane} {μ : ℂ}
    (hM : is_scaled_eisenstein_pair W.c₄ W.c₆ τ μ) : W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
  have h := W.c_relation
  rw [hM.2.1, hM.2.2] at h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  linear_combination h / 1728

private lemma height_ratio_equals_modular_ratio (hML : eisenstein_g2_g3_formula) {W : WeierstrassCurve ℂ}
    (hb : W.b₂ = 0) {τ τ' : UpperHalfPlane} {μ μ' : ℂ} (hM : is_scaled_eisenstein_pair W.c₄ W.c₆ τ μ)
    (hμ' : μ' ≠ 0) (L L' : PeriodPair) (hL₁ : L.ω₁ = 2 * (Real.pi : ℂ) / μ * τ)
    (hL₂ : L.ω₂ = 2 * (Real.pi : ℂ) / μ) (period_relation : L'.ω₁ = 2 * (Real.pi : ℂ) / μ' * τ')
    (h_period_pair_scaling : L'.ω₂ = 2 * (Real.pi : ℂ) / μ') {p : ℕ} (P : W.toAffine.Point) (X : ℕ → ℂ)
    (hX : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = X k)
    (hg : L'.g₂ = L.g₂ + 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12))
    (hr : division_polynomial_product W p P =
      μ ^ 12 * ModularForm.discriminant τ / (μ' ^ 12 * ModularForm.discriminant τ')) :
    modified_c4_invariant W p P = j_invariant_valuation_height_bounds_5 τ' := by
  have hμ := hM.1
  have hg₂ : L.g₂ = W.c₄ / 12 := by
    rw [(hML τ μ L hμ hL₁ hL₂).1, hM.2.1]
  have lift_up_eq_zeta : L'.g₂ = μ' ^ 4 * ModularForm.E₄ τ' / 12 := (hML τ' μ' L' hμ' period_relation h_period_pair_scaling).1
  have h_4 : W.b₄ = -W.c₄ / 24 := by
    have : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    rw [this, hb]; ring
  have hsum : ∑ k ∈ Finset.Ico 1 p, (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      6 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hX k hk, hb, h_4, hg₂]; ring
  have hc : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      μ' ^ 4 * ModularForm.E₄ τ' := by
    rw [hsum]
    have h_div_le_self : 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) =
        μ' ^ 4 * ModularForm.E₄ τ' / 12 - W.c₄ / 12 := by
      rw [← lift_up_eq_zeta, hg, hg₂]; ring
    linear_combination 12 * h_div_le_self
  have hd := ModularForm.discriminant_ne_zero τ
  have hd' := ModularForm.discriminant_ne_zero τ'
  have ball_weighted_finsupp := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ'
  have hτ' : UpperHalfPlane.ofComplex (τ' : ℂ) = τ' := UpperHalfPlane.ofComplex_apply τ'
  unfold modified_c4_invariant
  rw [hc, hr, discriminant_via_mu_and_modular_form hM, j_invariant_valuation_height_bounds_5, hτ']
  have hE : ModularForm.E₄ τ' ^ 3 - ModularForm.E₆ τ' ^ 2 ≠ 0 := by
    intro h; apply hd'; rw [ball_weighted_finsupp, h]; simp
  rw [ball_weighted_finsupp]
  field_simp

private lemma zmod_eq_zero_implies_dvd {p : ℕ} {x : ℤ} (h : (x : ZMod p) = 0) : (p : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h

private lemma scaled_lattice_membership_valuation_height_bounds_5_4 {L : PeriodPair} {p : ℕ} [NeZero p]
    (a : Fin 2 → ZMod p) (k : ℕ) :
    (k : ℂ) * sum_of_two_lattice_shifts L p a - sum_of_two_lattice_shifts L p (k • a) ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨c₀, hc₀⟩ := zmod_eq_zero_implies_dvd (p := p)
    (x := (k * (a 0).val : ℤ) - ((k • a) 0).val) (by push_cast; simp)
  obtain ⟨c₁, hc₁⟩ := zmod_eq_zero_implies_dvd (p := p)
    (x := (k * (a 1).val : ℤ) - ((k • a) 1).val) (by push_cast; simp)
  refine PeriodPair.mem_lattice.mpr ⟨c₀, c₁, ?_⟩
  have e₀ : ((k : ℂ) * (a 0).val - ((k • a) 0).val) = p * c₀ := by exact_mod_cast hc₀
  have e₁ : ((k : ℂ) * (a 1).val - ((k • a) 1).val) = p * c₁ := by exact_mod_cast hc₁
  simp only [sum_of_two_lattice_shifts]
  field_simp
  linear_combination (-L.ω₁) * e₀ - L.ω₂ * e₁

private lemma torsion_point_not_in_lattice {L : PeriodPair} {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : sum_of_two_lattice_shifts L p a ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [sum_of_two_lattice_shifts] at hmn
  have key : (((a 0).val : ℝ) - p * m) • L.ω₁ + (((a 1).val : ℝ) - p * n) • L.ω₂ = 0 := by
    simp only [Complex.real_smul]
    push_cast
    field_simp at hmn
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := LinearIndependent.pair_iff.mp L.indep _ _ key
  have boolean_component_weight : ∀ (x : ZMod p) (m : ℤ), (x.val : ℝ) - p * m = 0 → x = 0 := by
    intro x m hx
    have hz : (x.val : ℤ) = p * m := by exact_mod_cast sub_eq_zero.mp hx
    have hdvd : p ∣ x.val := Int.natCast_dvd_natCast.mp ⟨_, hz⟩
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))
  refine ha (funext fun i ↦ ?_)
  fin_cases i
  · simpa using boolean_component_weight _ _ h₀
  · simpa using boolean_component_weight _ _ h₁

private lemma lattice_refinement_a0_zero {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 = 0) (ha : a ≠ 0) (h₁ : L'.ω₁ = L.ω₁) (h₂ : L'.ω₂ = L.ω₂ / p)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * sum_of_two_lattice_shifts L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : a 1 ≠ 0 := by
    intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
  obtain ⟨c, hc⟩ := zmod_eq_zero_implies_dvd (p := p)
    (x := (((a 1)⁻¹).val * (a 1).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h1])
  have e_map_i_idempotent : (((a 1)⁻¹).val : ℂ) * (a 1).val - 1 = p * c := by exact_mod_cast hc
  have hz : sum_of_two_lattice_shifts L p a = (a 1).val * L.ω₂ / p := by
    simp [sum_of_two_lattice_shifts, h0]
  rw [hz]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨B * ((a 1)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨A, -B * c, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    linear_combination (norm := skip) (B * L.ω₂ / p) * e_map_i_idempotent
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr ⟨C, k * (a 1).val + D * p, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) hCD
    field_simp
    ring

private lemma lattice_refinement_a0_nonzero {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 ≠ 0)
    (h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p) (h₂ : L'.ω₂ = L.ω₂)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * sum_of_two_lattice_shifts L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨c₁, hc₁⟩ := zmod_eq_zero_implies_dvd (p := p)
    (x := (((a 0)⁻¹).val * (a 0).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h0])
  obtain ⟨c₂, hc₂⟩ := zmod_eq_zero_implies_dvd (p := p)
    (x := ((a 1 / a 0).val * (a 0).val : ℤ) - (a 1).val) (by push_cast; simp [div_mul_cancel₀ _ h0])
  obtain ⟨c₃, hc₃⟩ := zmod_eq_zero_implies_dvd (p := p)
    (x := ((a 1 / a 0).val : ℤ) - (a 1).val * ((a 0)⁻¹).val) (by push_cast; simp [div_eq_mul_inv])
  have e₁ : (((a 0)⁻¹).val : ℂ) * (a 0).val - 1 = p * c₁ := by exact_mod_cast hc₁
  have e₂ : (((a 1 / a 0).val : ℂ)) * (a 0).val - (a 1).val = p * c₂ := by exact_mod_cast hc₂
  have e₃ : (((a 1 / a 0).val : ℂ)) - (a 1).val * ((a 0)⁻¹).val = p * c₃ := by exact_mod_cast hc₃
  simp only [sum_of_two_lattice_shifts]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨A * ((a 0)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨-A * c₁, A * c₃ + B, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) (A * L.ω₁ / p) * e₁ - (A * L.ω₂ / p) * e₃
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr
      ⟨k * (a 0).val + C * p, -k * c₂ - C * (a 1 / a 0).val + D, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linear_combination (norm := skip) hCD + (k * L.ω₂ / p) * e₂
    field_simp
    ring

theorem height_equals_modular_invariant (hML : eisenstein_g2_g3_formula) (factorization_eq : product_formula_modular)
    (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p)
    (hb : W.b₂ = 0) {τ μ : ℂ} (hτ : 0 < τ.im)
    (hM : is_scaled_eisenstein_pair W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) (L : PeriodPair)
    (hL₁ : L.ω₁ = 2 * Real.pi / μ * τ) (hL₂ : L.ω₂ = 2 * Real.pi / μ) (a : Fin 2 → ZMod p)
    (ha : a ≠ 0) (P : W.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (sum_of_two_lattice_shifts L p (k • a)) - W.b₂ / 12) :
    j_invariant_valuation_height_bounds_5 (moebius_transform (indicator_or_prime p (slope_or_p a)) (truncated_index p (slope_or_p a)) 0
      (capped_prime p (slope_or_p a)) τ) = modified_c4_invariant W p P := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_cont_within : (UpperHalfPlane.ofComplex τ : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have h_period_match : L.ω₁ = 2 * (Real.pi : ℂ) / μ * (UpperHalfPlane.ofComplex τ) := by rw [h_cont_within]; exact hL₁
  have hμ := hM.1
  have hz : sum_of_two_lattice_shifts L p a ∉ L.lattice := torsion_point_not_in_lattice ha
  have hpz : (p : ℂ) * sum_of_two_lattice_shifts L p a ∈ L.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨(a 0).val, (a 1).val, ?_⟩
    simp only [sum_of_two_lattice_shifts, Int.cast_natCast]
    field_simp
  have hX : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (k * sum_of_two_lattice_shifts L p a) := by
    intro k hk
    rw [hx k hk, hb, zero_div, sub_zero]
    have h := L.weierstrassP_add_coe (sum_of_two_lattice_shifts L p (k • a))
      ⟨_, scaled_lattice_membership_valuation_height_bounds_5_4 (L := L) a k⟩
    simp only at h
    rw [← h]
    congr 1
    ring
  have hr : division_polynomial_product W p P = discriminant_ratio_valuation_height_bounds_5 (UpperHalfPlane.ofComplex τ) a := by
    rw [← factorization_eq W p (UpperHalfPlane.ofComplex τ) μ L a
      (fun k ↦ L.weierstrassP (sum_of_two_lattice_shifts L p (k • a)) - W.b₂ / 12) (by omega) hM h_period_match hL₂ ha
      (fun k _ ↦ rfl)]
    unfold division_polynomial_product
    congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by rw [hx k hk]
  by_cases h0 : a 0 = 0
  · have hi : slope_or_p a = p := by simp [slope_or_p, h0]
    rw [hi]
    simp only [indicator_or_prime, truncated_index,   capped_prime, lt_irrefl, ite_false]
    have hw : moebius_transform p 0 0 1 τ = p * τ := by simp [moebius_transform]
    have im_ne_zero_2 : 0 < (moebius_transform p 0 0 1 τ).im := by
      rw [hw]; simpa using mul_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) hτ
    have hτ' : (UpperHalfPlane.ofComplex (moebius_transform p 0 0 1 τ) : ℂ) = p * τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos im_ne_zero_2]; exact hw
    have hμ' : (p : ℂ) * μ ≠ 0 := mul_ne_zero hp0 hμ
    set τ' := UpperHalfPlane.ofComplex (moebius_transform p 0 0 1 τ)
    set L' := period_pair_from_upper_half_plane_valuation_height_bounds_5_3 τ' (p * μ)   hμ'
    have h₁ : L'.ω₁ = L.ω₁ := by
      simp only [L', period_pair_from_upper_half_plane_valuation_height_bounds_5_3, hτ', hL₁]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ / p := by
      simp only [L', period_pair_from_upper_half_plane_valuation_height_bounds_5_3, hL₂]; field_simp
    have hg := g2_transformation_under_lattice_extension L L' p hp   _ hz hpz (lattice_refinement_a0_zero h0 ha h₁ h₂)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : prime_as_positive_real p • UpperHalfPlane.ofComplex τ = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, hτ', h_cont_within]
      simp [prime_as_positive_real, Complex.real_smul]
    have key := height_ratio_equals_modular_ratio            hML hb (τ' := τ') hM hμ' L L' h_period_match hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * sum_of_two_lattice_shifts L p a)) hX hg (by
        rw [hr]
        simp only [discriminant_ratio_valuation_height_bounds_5, h0, ite_true, eval2_homogeneous_scaling_compatible_embedding_lifting]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]
  · have hbl : (a 1 / a 0).val < p := ZMod.val_lt _
    have hi : slope_or_p a = (a 1 / a 0).val := by simp [slope_or_p, h0]
    rw [hi]
    simp only [indicator_or_prime, truncated_index, capped_prime, hbl, ite_true]
    have hw : moebius_transform 1 ((a 1 / a 0).val : ℕ) 0 p τ = (τ + (a 1 / a 0).val) / p := by
      simp [moebius_transform]
    have im_ne_zero_2 : 0 < (moebius_transform 1 ((a 1 / a 0).val : ℕ) 0 p τ).im := by
      rw [hw, Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos hτ (by exact_mod_cast hp.pos)
    have hτ' : (UpperHalfPlane.ofComplex (moebius_transform 1 ((a 1 / a 0).val : ℕ) 0 p τ) : ℂ) =
        (τ + (a 1 / a 0).val) / p := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos im_ne_zero_2]; exact hw
    set τ' := UpperHalfPlane.ofComplex (moebius_transform 1 ((a 1 / a 0).val : ℕ) 0 p τ)
    set L' := period_pair_from_upper_half_plane_valuation_height_bounds_5_3 τ' μ hμ
    have h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p := by
      simp only [L', period_pair_from_upper_half_plane_valuation_height_bounds_5_3, hτ', hL₁, hL₂]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ := by simp only [L', period_pair_from_upper_half_plane_valuation_height_bounds_5_3, hL₂]
    have hg := g2_transformation_under_lattice_extension L L' p hp _ hz hpz (lattice_refinement_a0_nonzero h0 h₁ h₂)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : inverse_prime_as_positive_real p • (((a 1 / a 0).val : ℝ) +ᵥ UpperHalfPlane.ofComplex τ) = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, hτ', h_cont_within]
      simp only [inverse_prime_as_positive_real, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      field_simp
      ring
    have key := height_ratio_equals_modular_ratio hML hb (τ' := τ') hM hμ L L' h_period_match hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * sum_of_two_lattice_shifts L p a)) hX hg (by
        rw [hr]
        simp only [discriminant_ratio_valuation_height_bounds_5, h0, ite_false, eval2_homogeneous_scaling_compatible_embedding_lifting]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]

end valuation_height_bounds_4
