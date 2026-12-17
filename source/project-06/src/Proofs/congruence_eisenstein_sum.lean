module
public import Proofs.theta_series_modular_forms
public import Proofs.eisenstein_series_formulas

@[expose] public section

namespace valuation_height_bounds_3.modular_form_sl2z_action.number_field_counting_bounds

open diophantine_approximation_height_bounds UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def congruence_eisenstein_sum (k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  ∑' v : Fin 2 → ℤ, if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0

lemma vecMul_mod_p_compat (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    (fun i => ((v ᵥ* γ.1) i : ZMod p)) =
      (fun i => (v i : ZMod p)) ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 := by
  ext i
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma vecMul_injective_x {R : Type*} [CommRing R] (g : SL(2, R)) :
    Function.Injective fun a : Fin 2 → R => a ᵥ* g.1 := by
  intro a b h
  have := congrArg (fun c => c ᵥ* (g⁻¹).1) h
  simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, g.2] using this

def vecMul_equiv_sl2 (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := v ᵥ* γ.1
  invFun w := w ᵥ* (γ⁻¹).1
  left_inv v := by simp [Matrix.vecMul_vecMul, Matrix.mul_adjugate, γ.2]
  right_inv w := by simp [Matrix.vecMul_vecMul, Matrix.adjugate_mul, γ.2]

lemma congruence_eisenstein_sl2_transform (k : ℕ) (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)) (τ : ℍ) :
    congruence_eisenstein_sum k a (γ • τ) *
        denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ ^ (-(k : ℤ)) =
      congruence_eisenstein_sum k (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
  set d := denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ
  have hd : d ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have h1 : congruence_eisenstein_sum k a (γ • τ) = d ^ (k : ℤ) * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k (v ᵥ* γ.1) τ else 0 := by
    rw [congruence_eisenstein_sum, ← tsum_mul_left]
    congr 1
    ext v
    split_ifs
    · exact EisensteinSeries.eisSummand_SL2_apply _ _ _ _
    · simp
  have h2 : (∑' v : Fin 2 → ℤ, if (fun i => (v i : ZMod p)) = a then
      EisensteinSeries.eisSummand k (v ᵥ* γ.1) τ else 0) =
      congruence_eisenstein_sum k (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
    conv_rhs => rw [congruence_eisenstein_sum, ← (vecMul_equiv_sl2 γ).tsum_eq]
    congr 1
    ext v
    have : (fun i => (v i : ZMod p)) = a ↔ (fun i => (((vecMul_equiv_sl2 γ) v) i : ZMod p)) =
        a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 := by
      change _ ↔ (fun i => ((v ᵥ* γ.1) i : ZMod p)) = _
      rw [vecMul_mod_p_compat]
      exact (vecMul_injective_x _).eq_iff.symm
    exact if_congr this rfl rfl
  rw [h1, ← h2, mul_comm, ← mul_assoc, ← zpow_add₀ hd]
  simp

lemma modular_form_sl2_action_on_congruence_eis (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k)
    (hg : ∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = congruence_eisenstein_sum k a τ) (a : Fin 2 → ZMod p)
    (γ : SL(2, ℤ)) :
    (g a : ℍ → ℂ) ∣[(k : ℤ)] γ = g (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) := by
  funext τ
  have hc : (2 * Real.pi * Complex.I : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
  apply mul_left_cancel₀ hc
  rw [ModularForm.SL_slash_apply, hg, ← mul_assoc, hg, congruence_eisenstein_sl2_transform]

lemma even_weight_sl2_neg_gamma (f : ℍ → ℂ) (k : ℕ) (hk : Even k) (γ : SL(2, ℤ)) :
    f ∣[(k : ℤ)] (-γ) = f ∣[(k : ℤ)] γ := by
  funext τ
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, ModularGroup.SL_neg_smul]
  congr 1
  have : SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-γ)) =
      -SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) := by
    ext i j
    simp
  rw [this, UpperHalfPlane.denom_neg, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast,
    hk.neg_pow]

lemma additive_map_sign_consistency {V P : Type*} [AddCommGroup V] [AddCommGroup P] (f g : V →+ P)
    (hg : Function.Injective g) (h2 : ∀ a : V, a + a = 0 → a = 0) (h : ∀ a, f a = g a ∨ f a = -g a) :
    (∀ a, f a = g a) ∨ ∀ a, f a = -g a := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  have fa : f a = -g a := (h a).resolve_left ha
  have fb : f b = g b := (h b).resolve_right hb
  rcases h (a + b) with hab | hab
  · rw [map_add, map_add, fa, fb] at hab
    have : g (a + a) = g 0 := by rw [map_add, map_zero]; linear_combination (norm := abel_nf) -hab
    have ha0 := h2 a (hg this)
    exact ha (by rw [ha0, map_zero, map_zero])
  · rw [map_add, map_add, fa, fb] at hab
    have : g (b + b) = g 0 := by rw [map_add, map_zero]; linear_combination (norm := abel_nf) hab
    have corollary_Q := h2 b (hg this)
    exact hb (by rw [corollary_Q, map_zero, map_zero, neg_zero])

lemma weierstrassP_deriv_zero_implies_half_lattice (W : WeierstrassCurve ℂ) (L : PeriodPair) (hL : period_pair_matches_invariants W L)
    (φ : ℂ →+ W.toAffine.Point) (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) (z : ℂ) (hz : z ∉ L.lattice)
    (h : L.derivWeierstrassP z = 0) : 2 * z ∈ L.lattice := by
  have hrel := L.derivWeierstrassP_sq z hz
  rw [h, hL.1, hL.2] at hrel
  have hxz := hx z hz
  have kernel_nonzero : φ z ≠ 0 := fun h0 => hz ((existence_of_differentiable_determinant_function z).1 h0)
  have hP : -φ z = φ z := by
    generalize φ z = P at hxz kernel_nonzero
    cases P with
    | zero => exact absurd rfl kernel_nonzero
    | some x y hxy =>
      have hx' : x = L.weierstrassP z - W.b₂ / 12 := hxz
      have heq := (WeierstrassCurve.Affine.equation_iff x y).1 hxy.1
      have hwp : L.weierstrassP z = x + W.b₂ / 12 := by rw [hx']; ring
      rw [hwp] at hrel
      have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆] at hrel
        linear_combination 4 * heq - hrel
      have hy : W.toAffine.negY x y = y := by
        simp only [WeierstrassCurve.Affine.negY]
        linear_combination -(pow_eq_zero_iff two_ne_zero).1 hsq
      have key : ∀ (y' : ℂ) (h' : W.toAffine.Nonsingular x y'), y' = y →
          WeierstrassCurve.Affine.Point.some x y' h' = .some x y hxy := by
        rintro _ _ rfl
        rfl
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact key _ _ hy
  rw [← existence_of_differentiable_determinant_function, two_mul, map_add]
  nth_rewrite 1 [← hP]
  exact neg_add_cancel _

section Points

variable (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)

noncomputable def lattice_point_from_zmod_pair (a : Fin 2 → ZMod p) : ℂ :=
  2 * Real.pi / μ * (((a 0).val : ℂ) * τ + (a 1).val) / p

omit [Fact p.Prime] in
lemma nat_mod_cast_eq_sub_mul_div (x : ℕ) : ((x % p : ℕ) : ℂ) = x - p * ((x / p : ℕ) : ℂ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div x p

lemma lattice_point_additive_mod_p (a b : Fin 2 → ZMod p) :
    lattice_point_from_zmod_pair τ μ (a + b) - lattice_point_from_zmod_pair τ μ a - lattice_point_from_zmod_pair τ μ b ∈
      (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.mem_lattice]
  obtain ⟨q0, zero_character_bounded_denominator⟩ : ∃ q : ℕ, q = ((a 0).val + (b 0).val) / p := ⟨_, rfl⟩
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator⟩ : ∃ q : ℕ, q = ((a 1).val + (b 1).val) / p := ⟨_, rfl⟩
  refine ⟨-(q0 : ℤ), -(q_bracket_bound : ℤ), ?_⟩
  simp only [lattice_point_from_zmod_pair, Pi.add_apply, ZMod.val_add, nat_mod_cast_eq_sub_mul_div, padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas, ← zero_character_bounded_denominator, ← integral_valued_implies_bounded_denominator]
  push_cast
  field_simp
  ring

lemma lattice_point_eq_zero_iff (a : Fin 2 → ZMod p) :
    lattice_point_from_zmod_pair τ μ a ∈ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice ↔ a = 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rw [PeriodPair.mem_lattice]
    rintro ⟨m, n, h⟩
    simp only [lattice_point_from_zmod_pair, padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas] at h
    have h' : ((m * p - (a 0).val : ℤ) : ℂ) * τ + ((n * p - (a 1).val : ℤ) : ℂ) = 0 := by
      push_cast
      field_simp at h
      linear_combination h
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h'
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h'
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    have hτ : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
    have h0 : ((m * p - (a 0).val : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with h | h
      · exact h
      · exact absurd h hτ
    rw [h0, zero_mul, zero_add] at hasFDeriv_re_of_hasDerivAt
    have h_finite_family := ZMod.val_lt (a 0)
    have h_valuation_bound_5 := ZMod.val_lt (a 1)
    have e0 : (m * p - (a 0).val : ℤ) = 0 := by exact_mod_cast h0
    have e1 : (n * p - (a 1).val : ℤ) = 0 := by exact_mod_cast hasFDeriv_re_of_hasDerivAt
    have hpz : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have v0 : (a 0).val = 0 := by
      have : m = 0 := by
        rcases lt_trichotomy m 0 with hm | hm | hm
        · nlinarith
        · exact hm
        · have : (p : ℤ) ≤ m * p := le_mul_of_one_le_left hpz.le hm
          omega
      subst this
      omega
    have v1 : (a 1).val = 0 := by
      have : n = 0 := by
        rcases lt_trichotomy n 0 with hn | hn | hn
        · nlinarith
        · exact hn
        · have : (p : ℤ) ≤ n * p := le_mul_of_one_le_left hpz.le hn
          omega
      subst this
      omega
    funext i
    fin_cases i
    · exact (ZMod.val_eq_zero _).1 v0
    · exact (ZMod.val_eq_zero _).1 v1
  · rintro rfl
    simp [lattice_point_from_zmod_pair]

lemma lattice_cover_by_zmod_points (w : ℂ) (hw : (p : ℂ) * w ∈ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice) :
    ∃ a : Fin 2 → ZMod p, w - lattice_point_from_zmod_pair τ μ a ∈ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.mem_lattice] at hw
  obtain ⟨m, n, h⟩ := hw
  refine ⟨![(m : ZMod p), (n : ZMod p)], ?_⟩
  rw [PeriodPair.mem_lattice]
  refine ⟨m / p, n / p, ?_⟩
  have cm : (((m : ZMod p).val : ℕ) : ℂ) = ((m % p : ℤ) : ℂ) := by exact_mod_cast ZMod.val_intCast m
  have cn : (((n : ZMod p).val : ℕ) : ℂ) = ((n % p : ℤ) : ℂ) := by exact_mod_cast ZMod.val_intCast n
  have half_rank : (m : ℂ) = ((m % p : ℤ) : ℂ) + p * ((m / p : ℤ) : ℂ) := by exact_mod_cast (Int.emod_add_mul_ediv m p).symm
  have eval_composed_with_w_nonzero : (n : ℂ) = ((n % p : ℤ) : ℂ) + p * ((n / p : ℤ) : ℂ) := by exact_mod_cast (Int.emod_add_mul_ediv n p).symm
  simp only [lattice_point_from_zmod_pair, padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas, Matrix.cons_val_zero, Matrix.cons_val_one, cm, cn] at h ⊢
  rw [half_rank, eval_composed_with_w_nonzero] at h
  field_simp at h ⊢
  linear_combination h

noncomputable def induced_add_hom_from_lattice_quotient {P : Type*} [AddCommGroup P] (φ : ℂ →+ P)
    (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice) : (Fin 2 → ZMod p) →+ P where
  toFun a := φ (lattice_point_from_zmod_pair τ μ a)
  map_zero' := by simp [lattice_point_from_zmod_pair]
  map_add' a b := by
    have h := (existence_of_differentiable_determinant_function _).2 (lattice_point_additive_mod_p τ μ hμ a b)
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    rw [← h]
    congr 1
    ring

lemma induced_hom_injective {P : Type*} [AddCommGroup P] (φ : ℂ →+ P)
    (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice) :
    Function.Injective (induced_add_hom_from_lattice_quotient (p := p) τ μ hμ φ existence_of_differentiable_determinant_function) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact (lattice_point_eq_zero_iff τ μ hμ a).1 ((existence_of_differentiable_determinant_function _).1 ha)

lemma p_torsion_in_range_of_surjective {P : Type*} [AddCommGroup P] (φ : ℂ →+ P) (hφ : Function.Surjective φ)
    (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice) (T : P) (hT : p • T = 0) :
    T ∈ (induced_add_hom_from_lattice_quotient (p := p) τ μ hμ φ existence_of_differentiable_determinant_function).range := by
  obtain ⟨w, rfl⟩ := hφ T
  have hw : (p : ℂ) * w ∈ (padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ).lattice := by
    rw [← existence_of_differentiable_determinant_function, ← nsmul_eq_mul, map_nsmul, hT]
  obtain ⟨a, ha⟩ := lattice_cover_by_zmod_points τ μ hμ w hw
  refine ⟨a, ?_⟩
  change φ _ = φ w
  rw [← sub_eq_zero, ← map_sub, existence_of_differentiable_determinant_function, ← neg_mem_iff, neg_sub]
  exact ha

end Points

end valuation_height_bounds_3.modular_form_sl2z_action.number_field_counting_bounds
