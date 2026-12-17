module
public import Proofs.analytic_torsion_convergence
public import Proofs.weierstrass_p_lattice_symmetry
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Filter Topology Complex
open scoped Classical

theorem lattice_divisibility_by_p (L : PeriodPair) {p : ℕ} (hp : 0 < p) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro h
    obtain ⟨M, N, hMN⟩ := PeriodPair.mem_lattice.1 h
    have h0 : ((M * p - m : ℤ) : ℝ) • L.ω₁ + ((N * p - n : ℤ) : ℝ) • L.ω₂ = 0 := by
      simp only [Complex.real_smul]
      push_cast
      rw [eq_div_iff hp'] at hMN
      linear_combination hMN
    have := LinearIndependent.pair_iff.1 L.indep _ _ h0
    have h1 : M * p - m = 0 := by exact_mod_cast this.1
    have h2 : N * p - n = 0 := by exact_mod_cast this.2
    exact ⟨⟨M, by linarith⟩, ⟨N, by linarith⟩⟩
  · rintro ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
    refine PeriodPair.mem_lattice.2 ⟨m', n', ?_⟩
    push_cast
    field_simp

private lemma zmod_val_diff_eq_zero_iff {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) - y.val) ↔ x = y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, sub_eq_zero]

private lemma zmod_val_sum_eq_neg_iff {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) + y.val) ↔ x = -y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg]

theorem torsion_point_not_in_lattice {p : ℕ} [Fact p.Prime] (L : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : sum_of_two_lattice_shifts L p a ∉ L.lattice := by
  intro h
  have hp := (Fact.out : p.Prime).pos
  have h' : (((a 0).val : ℤ) * L.ω₁ + ((a 1).val : ℤ) * L.ω₂) / p ∈ L.lattice := by
    simpa [sum_of_two_lattice_shifts] using h
  obtain ⟨h0, h1⟩ := (lattice_divisibility_by_p L hp _ _).1 h'
  apply ha
  funext i
  fin_cases i
  · simpa using (zmod_val_diff_eq_zero_iff (a 0) 0).1 (by simpa using h0)
  · simpa using (zmod_val_diff_eq_zero_iff (a 1) 0).1 (by simpa using h1)

theorem weierstrass_p_torsion_injectivity {p : ℕ} [Fact p.Prime] (L : PeriodPair)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : L.weierstrassP (sum_of_two_lattice_shifts L p a) = L.weierstrassP (sum_of_two_lattice_shifts L p b)) :
    a = b ∨ a = -b := by
  have hp := (Fact.out : p.Prime).pos
  rcases (weierstrass_p_main_result L).2 _ (torsion_point_not_in_lattice L ha) _ (torsion_point_not_in_lattice L hb) h
    with h' | h'
  · have e : sum_of_two_lattice_shifts L p a - sum_of_two_lattice_shifts L p b =
        ((((a 0).val : ℤ) - (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) - (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [sum_of_two_lattice_shifts]; push_cast; ring
    rw [e, lattice_divisibility_by_p L hp] at h'
    left
    funext i
    fin_cases i
    · exact (zmod_val_diff_eq_zero_iff _ _).1 h'.1
    · exact (zmod_val_diff_eq_zero_iff _ _).1 h'.2
  · have e : sum_of_two_lattice_shifts L p a + sum_of_two_lattice_shifts L p b =
        ((((a 0).val : ℤ) + (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) + (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [sum_of_two_lattice_shifts]; push_cast; ring
    rw [e, lattice_divisibility_by_p L hp] at h'
    right
    funext i
    fin_cases i
    · exact (zmod_val_sum_eq_neg_iff _ _).1 h'.1
    · exact (zmod_val_sum_eq_neg_iff _ _).1 h'.2

private lemma exists_period_pair_from_tau {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : PeriodPair, L.ω₁ = τ ∧ L.ω₂ = 1 := by
  refine ⟨⟨τ, 1, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_⟩, rfl, rfl⟩
  simp only [Complex.real_smul, mul_one] at hst
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hst
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hst
  simp at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
  rcases hasFDeriv_im_of_hasDerivAt with hs | hs
  · subst hs; simp at hasFDeriv_re_of_hasDerivAt; exact ⟨rfl, hasFDeriv_re_of_hasDerivAt⟩
  · linarith

private lemma weierstrass_p_continuous_at_zero (h_ideal_restrict_eq : weierstrass_p_continuity) {p : ℕ} [Fact p.Prime]
    {τ μ : ℂ → ℂ} (morphism_data_spectral_diophantine_framework : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (hasFDeriv_im_of_hasDerivAt : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (morphism_data_spectral_diophantine_framework t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (morphism_data_spectral_diophantine_framework t).ω₂ = 2 * Real.pi / μ t)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ContinuousAt (fun t ↦ (morphism_data_spectral_diophantine_framework t).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework t) p a)) 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hN : ∀ w : ℂ, ∃ N : PeriodPair, 0 < w.im → N.ω₁ = w ∧ N.ω₂ = 1 := by
    intro w
    by_cases hw : 0 < w.im
    · obtain ⟨N, h1, h2⟩ := exists_period_pair_from_tau hw
      exact ⟨N, fun _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨N, -, -⟩ := exists_period_pair_from_tau (τ := Complex.I) (by simp)
      exact ⟨N, fun h ↦ absurd h hw⟩
  choose N hN using hN
  set b₀ : ℤ := ((a 0).val : ℤ)
  set b₁ : ℤ := ((a 1).val : ℤ)
  have valuation_bound_submodule_2 : ∀ᶠ w in 𝓝 (τ 0), (N w).ω₁ = w ∧ (N w).ω₂ = 1 :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hasFDeriv_im_of_hasDerivAt)).mono fun w hw ↦ hN w hw
  have hnot : ((b₀ : ℂ) * τ 0 + b₁) / p ∉ (N (τ 0)).lattice := by
    have := torsion_point_not_in_lattice (N (τ 0)) ha
    rw [sum_of_two_lattice_shifts, (hN _ hasFDeriv_im_of_hasDerivAt).1, (hN _ hasFDeriv_im_of_hasDerivAt).2, mul_one] at this
    simpa [b₀, b₁] using this
  have hc := h_ideal_restrict_eq b₀ b₁ p (τ 0) N hasFDeriv_im_of_hasDerivAt hp valuation_bound_submodule_2 hnot
  have hcomp : ContinuousAt (fun t ↦ (N (τ t)).weierstrassP ((b₀ * τ t + b₁) / p)) 0 :=
    ContinuousAt.comp (g := fun w ↦ (N w).weierstrassP ((b₀ * w + b₁) / p)) hc hτ
  have hfac : ContinuousAt (fun t ↦ (μ t / (2 * Real.pi)) ^ 2) 0 :=
    (hμ.div_const _).pow 2
  refine (hfac.mul hcomp).congr ?_
  have h_tau_im_pos_2 : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im :=
    (Complex.continuous_im.continuousAt.comp hτ).eventually (lt_mem_nhds hasFDeriv_im_of_hasDerivAt)
  filter_upwards [hL, h_tau_im_pos_2, hμ.eventually_ne hμ0] with t hl ht hμt
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have h_tensor_nonzero : (2 * Real.pi / μ t : ℂ) ≠ 0 := div_ne_zero hpi hμt
  have hrel : ∀ w, w ∈ (morphism_data_spectral_diophantine_framework t).lattice ↔ ∃ v ∈ (N (τ t)).lattice, w = 2 * Real.pi / μ t * v := by
    intro w
    simp only [PeriodPair.mem_lattice, hl.1, hl.2, (hN _ ht).1, (hN _ ht).2]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m * τ t + n * 1, ⟨m, n, rfl⟩, by ring⟩
    · rintro ⟨v, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by ring⟩
  have hd : sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework t) p a = 2 * Real.pi / μ t * ((b₀ * τ t + b₁) / p) := by
    simp only [sum_of_two_lattice_shifts, hl.1, hl.2, b₀, b₁]
    push_cast
    ring
  show (μ t / (2 * Real.pi)) ^ 2 * _ = _
  rw [hd, weierstrassP_lattice_scaling_valuation_height_bounds_5_3 (N (τ t)) (morphism_data_spectral_diophantine_framework t) _ h_tensor_nonzero hrel]
  congr 1
  field_simp

theorem weierstrass_p_torsion_local_uniqueness (h_ideal_restrict_eq : weierstrass_p_continuity) {p : ℕ} [Fact p.Prime]
    {τ μ g : ℂ → ℂ} (morphism_data_spectral_diophantine_framework : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (hasFDeriv_im_of_hasDerivAt : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (morphism_data_spectral_diophantine_framework t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (morphism_data_spectral_diophantine_framework t).ω₂ = 2 * Real.pi / μ t)
    (hg : ContinuousAt g 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h0 : g 0 = (morphism_data_spectral_diophantine_framework 0).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework 0) p a₀)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a : Fin 2 → ZMod p, a ≠ 0 →
      g t = (morphism_data_spectral_diophantine_framework t).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework t) p a) → a = a₀ ∨ a = -a₀ := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ a : Fin 2 → ZMod p, ∀ᶠ t in 𝓝 (0 : ℂ), a ≠ 0 →
      g t = (morphism_data_spectral_diophantine_framework t).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework t) p a) → a = a₀ ∨ a = -a₀ := by
    intro a
    by_cases cone_satisfaction : a = 0 ∨ a = a₀ ∨ a = -a₀
    · refine Eventually.of_forall fun t ha _ ↦ ?_
      rcases cone_satisfaction with h | h | h
      · exact absurd h ha
      · exact Or.inl h
      · exact Or.inr h
    · push_neg at cone_satisfaction
      obtain ⟨ha, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := cone_satisfaction
      have hc : ContinuousAt (fun t ↦ g t - (morphism_data_spectral_diophantine_framework t).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework t) p a)) 0 :=
        hg.sub (weierstrass_p_continuous_at_zero h_ideal_restrict_eq morphism_data_spectral_diophantine_framework hτ hμ hasFDeriv_im_of_hasDerivAt hμ0 hL ha)
      have kernel_nonzero : g 0 - (morphism_data_spectral_diophantine_framework 0).weierstrassP (sum_of_two_lattice_shifts (morphism_data_spectral_diophantine_framework 0) p a) ≠ 0 := by
        rw [h0, sub_ne_zero]
        intro h
        rcases weierstrass_p_torsion_injectivity (morphism_data_spectral_diophantine_framework 0) ha ha₀ h.symm with h' | h'
        · exact imaginary_part_inequality h'
        · exact main_implication_one_holds_number_theoretic_transfer h'
      filter_upwards [hc.eventually_ne kernel_nonzero] with t ht _ hgt
      exact absurd (sub_eq_zero.2 hgt) ht
  filter_upwards [Filter.eventually_all.2 homogeneous_form_eval_diophantine_approximation_main_2] with t ht a ha hga
  exact ht a ha hga

end valuation_height_bounds_4
