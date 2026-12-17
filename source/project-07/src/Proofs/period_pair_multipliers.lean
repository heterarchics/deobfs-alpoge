module
public import Proofs.torsion_embedding_lattice
public import Proofs.weierstrass_lattice_eq

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

private theorem multiplier_mem_iff {L₁ L₂ : PeriodPair} {β : ℂ} :
    β ∈ cocycle_hom_subgroup L₁ L₂ ↔ ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice :=
  Iff.rfl

private theorem multiplier_mul_mem {L : PeriodPair} {β β' : ℂ} (hβ : β ∈ cocycle_hom_subgroup L L)
    (hβ' : β' ∈ cocycle_hom_subgroup L L) : β * β' ∈ cocycle_hom_subgroup L L := fun ω hω => by
  simpa [mul_assoc] using hβ _ (hβ' ω hω)

private theorem period_pair_omega1_nonzero_valuation_height_bounds_5 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem real_multiplier_forces_integer {L : PeriodPair} {β : ℂ} (hβ : β.im = 0) {a k : ℤ}
    (h : β * L.ω₁ = a * L.ω₁ + k * L.ω₂) : k = 0 ∧ β = a := by
  have beta_is_root : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [hβ])
  have h0 : (β.re - a) • L.ω₁ + (-(k : ℝ)) • L.ω₂ = 0 := by
    rw [beta_is_root] at h
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ h0
  refine ⟨by exact_mod_cast neg_eq_zero.mp h2, ?_⟩
  rw [beta_is_root, show β.re = a by linarith]
  simp

private def multiplier_k_add_subgroup (L : PeriodPair) : AddSubgroup ℤ where
  carrier := {k | ∃ β ∈ cocycle_hom_subgroup L L, ∃ a : ℤ, β * L.ω₁ = a * L.ω₁ + k * L.ω₂}
  add_mem' := by
    rintro k k' ⟨β, hβ, a, h⟩ ⟨β', hβ', a', h'⟩
    exact ⟨β + β', add_mem hβ hβ', a + a', by push_cast; linear_combination h + h'⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro k ⟨β, hβ, a, h⟩
    exact ⟨-β, neg_mem hβ, -a, by push_cast; linear_combination -h⟩

theorem quadratic_multiplier_existence {L : PeriodPair} (h : ∃ γ ∈ cocycle_hom_subgroup L L, ∀ m : ℤ, γ ≠ m) :
    ∃ (ω : ℂ) (t n : ℤ), ω ∈ cocycle_hom_subgroup L L ∧ ω ^ 2 = t * ω - n ∧ t ^ 2 < 4 * n ∧
      ∀ γ ∈ cocycle_hom_subgroup L L, ∃ a b : ℤ, γ = a + b * ω := by
  obtain ⟨γ, hγ, h_card_sum_3⟩ := h
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (multiplier_k_add_subgroup L)
  obtain ⟨ω, hω, a₀, ha₀⟩ : d ∈ multiplier_k_add_subgroup L := hd ▸ AddSubgroup.mem_closure_singleton_self d
  have hrep : ∀ β ∈ cocycle_hom_subgroup L L, ∃ a b : ℤ, β = a + b * ω := by
    intro β hβ
    obtain ⟨a, k, hak⟩ := PeriodPair.mem_lattice.mp (hβ _ L.ω₁_mem_lattice)
    have hk : k ∈ multiplier_k_add_subgroup L := ⟨β, hβ, a, hak.symm⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    refine ⟨a - n * a₀, n, ?_⟩
    have h1 : (β - n * ω) * L.ω₁ = ((a - n * a₀ : ℤ) : ℂ) * L.ω₁ := by
      simp only [zsmul_eq_mul] at hak
      push_cast at hak ⊢
      linear_combination (-1 : ℂ) * hak - (n : ℂ) * ha₀
    linear_combination mul_right_cancel₀ (period_pair_omega1_nonzero_valuation_height_bounds_5 L) h1
  have hasFDeriv_im_of_hasDerivAt : ω.im ≠ 0 := by
    intro h0
    obtain ⟨-, analytic_at_point⟩ := real_multiplier_forces_integer h0 ha₀
    obtain ⟨a, b, rfl⟩ := hrep γ hγ
    exact h_card_sum_3 (a + b * a₀) (by rw [analytic_at_point]; push_cast; ring)
  obtain ⟨a, b, hab⟩ := hrep (ω * ω) (multiplier_mul_mem hω hω)
  refine ⟨ω, b, -a, hω, by push_cast; linear_combination hab, ?_, hrep⟩
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hab
  have continuous_dom_restrict_2 := congrArg Complex.im hab
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hasFDeriv_re_of_hasDerivAt continuous_dom_restrict_2
  have hb : (b : ℝ) = 2 * ω.re := by
    apply mul_left_cancel₀ hasFDeriv_im_of_hasDerivAt
    linarith
  have hpos : 0 < ω.im ^ 2 := by positivity
  have : ((b : ℤ) : ℝ) ^ 2 < 4 * ((-a : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem non_cm_implies_noninteger_multiplier {F : Type} [Field F] {W : WeierstrassCurve F} {σ : F →+* ℂ}
    {L : PeriodPair} (hL : period_pair_matches_invariants (W.map σ) L) (h : ¬ has_complex_multiplication W σ) :
    ∃ γ ∈ cocycle_hom_subgroup L L, ∀ m : ℤ, γ ≠ m := by
  simp only [has_complex_multiplication, not_forall, not_exists] at h
  obtain ⟨L', hL', γ, hγ, kernel_nonzero⟩ := h
  have he : L'.lattice = L.lattice :=
    lattice_eq_of_g2_g3 (hL'.1.trans hL.1.symm) (hL'.2.trans hL.2.symm)
  refine ⟨γ, multiplier_mem_iff.mpr fun ω hω => ?_, kernel_nonzero⟩
  rw [← he] at hω ⊢
  exact hγ ω hω

end valuation_height_bounds_4
