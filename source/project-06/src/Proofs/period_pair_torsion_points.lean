module
public import Proofs.elliptic_invariants_lattice
public import Proofs.lattice_scaling_invariants

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def negate_first_period (L : PeriodPair) : PeriodPair where
  ω₁ := -L.ω₁
  ω₂ := L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have := LinearIndependent.pair_iff.1 L.indep (-s) t (by
      simp only [Complex.real_smul] at h ⊢
      push_cast
      linear_combination h)
    exact ⟨neg_eq_zero.mp this.1, this.2⟩

private lemma negate_first_period_preserves_lattice (L : PeriodPair) : (negate_first_period L).lattice = L.lattice := by
  ext z
  simp only [PeriodPair.mem_lattice, negate_first_period]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

private lemma negate_first_period_preserves_weierstrass {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (h : period_pair_matches_invariants W L) : period_pair_matches_invariants W (negate_first_period L) := by
  have hG : ∀ n, (negate_first_period L).G n = L.G n := fun n => by
    unfold PeriodPair.G
    rw [negate_first_period_preserves_lattice]
  obtain ⟨h₂, h₃⟩ := h
  exact ⟨by rw [PeriodPair.g₂, hG, ← PeriodPair.g₂, h₂],
    by rw [PeriodPair.g₃, hG, ← PeriodPair.g₃, h₃]⟩

private lemma period_ratio_nonreal (L : PeriodPair) : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro h
  have hω₂ : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
  have hasFDeriv_re_of_hasDerivAt : (((L.ω₁ / L.ω₂).re : ℝ) : ℂ) = L.ω₁ / L.ω₂ :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h])
  have := LinearIndependent.pair_iff.1 L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
    rw [one_smul, Complex.real_smul, Complex.ofReal_neg, hasFDeriv_re_of_hasDerivAt, neg_mul, div_mul_cancel₀ _ hω₂,
      add_neg_cancel])
  exact one_ne_zero this.1

private lemma exists_period_pair_with_positive_ratio (hU : existence_of_period_pair_valuation_height_bounds_5_2) {W : WeierstrassCurve ℂ}
    (hW : W.Δ ≠ 0) : ∃ Λ : PeriodPair, period_pair_matches_invariants W Λ ∧ 0 < (Λ.ω₁ / Λ.ω₂).im := by
  obtain ⟨L, hL⟩ := hU W hW
  rcases (period_ratio_nonreal L).lt_or_gt with h | h
  · refine ⟨negate_first_period L, negate_first_period_preserves_weierstrass hL, ?_⟩
    change 0 < (-L.ω₁ / L.ω₂).im
    rw [neg_div, Complex.neg_im]
    exact neg_pos.mpr h
  · exact ⟨L, hL, h⟩

private lemma lattice_membership_divisibility (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
    ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep ((p : ℝ) * k + n) ((p : ℝ) * l - m)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    refine ⟨⟨l, ?_⟩, ⟨-k, ?_⟩⟩
    · exact_mod_cast (sub_eq_zero.mp h₂).symm
    · have : (n : ℝ) = p * -k := by linarith
      exact_mod_cast this
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    refine PeriodPair.mem_lattice.mpr ⟨-l, k, ?_⟩
    rw [eq_div_iff hp']
    push_cast
    ring

private lemma torsion_point_lattice_membership_valuation_height_bounds_5 (Λ : PeriodPair) {p : ℕ} [Fact p.Prime]
    (v : Fin 2 → ZMod p) (m n : ℤ) :
    scaled_lattice_point p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔
      v 0 = m ∧ v 1 = n := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have e : scaled_lattice_point p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * Λ.ω₂ - ((((v 1).val : ℤ) - n : ℤ) : ℂ) * Λ.ω₁) / p := by
    simp only [scaled_lattice_point]
    push_cast
    ring
  rw [e, lattice_membership_divisibility Λ hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]

theorem p_torsion_injection_weierstrass (hU : existence_of_period_pair_valuation_height_bounds_5_2) (g_norm_bound : weierstrass_parametrization_surjective) (W : WeierstrassCurve ℂ)
    (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∃ (Λ : PeriodPair) (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), period_pair_matches_invariants W Λ ∧
      0 < (Λ.ω₁ / Λ.ω₂).im ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ v, v ≠ 0 → (e v).xRep 0 = Λ.weierstrassP (scaled_lattice_point p Λ v) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have h_map_algebra : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  obtain ⟨Λ, hΛ, hasFDeriv_im_of_hasDerivAt⟩ := exists_period_pair_with_positive_ratio hU hW
  obtain ⟨φ, phi_comp_i_eq_s, phi_bound, h_phi_eval_eq⟩ := g_norm_bound W Λ hΛ
  have approx_implies_eq : ∀ a b, a - b ∈ Λ.lattice → φ a = φ b := fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (phi_bound _).mpr h
  let e : (Fin 2 → ZMod p) →+ W.toAffine.Point :=
    { toFun := fun v => φ (scaled_lattice_point p Λ v)
      map_zero' := by simp [scaled_lattice_point]
      map_add' := fun v w => by
        rw [← map_add]
        apply approx_implies_eq
        have key := (torsion_point_lattice_membership_valuation_height_bounds_5 Λ (v + w) ((v 0).val + (w 0).val : ℤ)
          ((v 1).val + (w 1).val : ℤ)).mpr ⟨by simp, by simp⟩
        have hsum : scaled_lattice_point p Λ v + scaled_lattice_point p Λ w =
            (((((v 0).val + (w 0).val : ℤ)) : ℂ) * Λ.ω₂ -
              ((((v 1).val + (w 1).val : ℤ)) : ℂ) * Λ.ω₁) / p := by
          simp only [scaled_lattice_point]
          push_cast
          ring
        rw [hsum]
        exact key }
  have existence_of_differentiable_determinant_function : ∀ v, φ (scaled_lattice_point p Λ v) = 0 → v = 0 := fun v h => by
    have boolean_component_weight := (torsion_point_lattice_membership_valuation_height_bounds_5 Λ v 0 0).mp (by simpa using (phi_bound _).mp h)
    funext i
    fin_cases i
    · simpa using boolean_component_weight.1
    · simpa using boolean_component_weight.2
  have hsurj : ∀ T : W.toAffine.Point, p • T = 0 → T ∈ e.range := by
    intro T hT
    obtain ⟨z, rfl⟩ := phi_comp_i_eq_s T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← phi_bound, ← nsmul_eq_mul, map_nsmul]
      exact hT
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
    rw [AddMonoidHom.mem_range]
    refine ⟨![(n : ZMod p), ((-m : ℤ) : ZMod p)], ?_⟩
    change φ _ = φ z
    apply approx_implies_eq
    have hz' : z = ((n : ℂ) * Λ.ω₂ - ((-m : ℤ) : ℂ) * Λ.ω₁) / p := by
      rw [eq_div_iff h_map_algebra]
      push_cast
      linear_combination -hmn
    rw [hz']
    exact (torsion_point_lattice_membership_valuation_height_bounds_5 Λ _ n (-m)).mpr ⟨rfl, rfl⟩
  exact ⟨Λ, e, hΛ, hasFDeriv_im_of_hasDerivAt, (injective_iff_map_eq_zero e).mpr existence_of_differentiable_determinant_function, hsurj,
    fun v boolean_component_weight => h_phi_eval_eq _ fun h => boolean_component_weight (existence_of_differentiable_determinant_function v ((phi_bound _).mpr h))⟩

end valuation_height_bounds_3
