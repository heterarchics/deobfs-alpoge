module
public import Proofs.weierstrass_parametrization_2

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

namespace scaled_lattice

theorem scaled_periods_linear_independent (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    LinearIndependent ℝ ![u * L.ω₁, u * L.ω₂] := by
  have hinj : Function.Injective ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) := by
    intro a b h
    simpa [hu] using h
  have h := L.indep.map' ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  ext i
  fin_cases i <;> simp

noncomputable def scale_period_pair (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) : PeriodPair :=
  ⟨u * L.ω₁, u * L.ω₂, scaled_periods_linear_independent L hu⟩

theorem scaled_lattice_membership_iff (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    z ∈ (scale_period_pair L hu).lattice ↔ u⁻¹ * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scale_period_pair]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have : z = u * (u⁻¹ * z) := by field_simp
    rw [this, ← h]; ring

noncomputable def scaled_lattice_equiv (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    L.lattice ≃ (scale_period_pair L hu).lattice where
  toFun l := ⟨u * l, (scaled_lattice_membership_iff L hu _).mpr (by simp [hu])⟩
  invFun l := ⟨u⁻¹ * l, (scaled_lattice_membership_iff L hu _).mp l.2⟩
  left_inv l := by ext; simp [hu]
  right_inv l := by ext; simp [hu]

theorem tsum_scaled_lattice_eq (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (scale_period_pair L hu).lattice, f l = ∑' l : L.lattice, f (u * l) :=
  ((scaled_lattice_equiv L hu).tsum_eq (fun l => f l)).symm

end scaled_lattice

open scaled_lattice in
theorem scaled_lattice_period_pair_scaling : scaled_lattice := by
  intro L u hu
  refine ⟨scale_period_pair L hu, rfl, rfl, scaled_lattice_membership_iff L hu, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [PeriodPair.weierstrassP, tsum_scaled_lattice_eq L hu (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2),
      PeriodPair.weierstrassP, ← tsum_mul_left]
    congr 1; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [one_div, mul_pow, mul_inv, inv_pow]; ring
  · intro z
    rw [PeriodPair.derivWeierstrassP, tsum_scaled_lattice_eq L hu (fun l => 2 / (z - l) ^ 3),
      PeriodPair.derivWeierstrassP, mul_neg, ← tsum_mul_left]
    congr 2; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₂, PeriodPair.g₂, PeriodPair.G, PeriodPair.G,
      tsum_scaled_lattice_eq L hu (fun l => (l ^ 4)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, PeriodPair.G, PeriodPair.G,
      tsum_scaled_lattice_eq L hu (fun l => (l ^ 6)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
