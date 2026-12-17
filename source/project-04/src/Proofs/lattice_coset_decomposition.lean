module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open Complex

namespace lattice_coset_fundamental

lemma period_pair_linear_independence_int (Λ : PeriodPair) {a b : ℤ} (h : (a : ℂ) * Λ.ω₁ + b * Λ.ω₂ = 0) :
    a = 0 ∧ b = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (a : ℝ) (b : ℝ) (by simpa [Complex.real_smul] using h)
  exact_mod_cast this

lemma period_pair_real_linear_independence (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) {w_measure ν₁ α β : ℤ}
    (det_bound_divisibility : w_measure * β - ν₁ * α = 1) :
    LinearIndependent ℝ ![(w_measure * Λ.ω₁ + ν₁ * Λ.ω₂) / p, α * Λ.ω₁ + β * Λ.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h_has_fderiv_3 : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have h_det_eq_one : (w_measure : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast det_bound_divisibility
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep (s / p * w_measure + t * α)
    (s / p * ν₁ + t * β) (by
      simp only [Complex.real_smul] at hst ⊢
      push_cast
      linear_combination hst)
  have hs : s / p = 0 := by linear_combination β * h₁ - α * h₂ - s / p * h_det_eq_one
  refine ⟨by simpa [h_has_fderiv_3] using hs, ?_⟩
  linear_combination w_measure * h₂ - ν₁ * h₁ - t * h_det_eq_one

lemma lattice_coset_decomposition (Λ : PeriodPair) {p : ℕ} (hp : 0 < p) {w_measure ν₁ α β : ℤ}
    (det_bound_divisibility : w_measure * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = w_measure * Λ.ω₁ + ν₁ * Λ.ω₂) (w : ℂ) :
    (∃ m n : ℤ, m * u + n * (α * Λ.ω₁ + β * Λ.ω₂) = w) ↔
      ∃ k < p, w - k * u ∈ Λ.lattice := by
  constructor
  · rintro ⟨m, n, rfl⟩
    have h₀ : 0 ≤ m % p := Int.emod_nonneg m (by omega)
    have h₁ : m % p < p := Int.emod_lt_of_pos m (by omega)
    have hm : m = m % p + p * (m / p) := by rw [Int.emod_def]; ring
    generalize m % p = r at h₀ h₁ hm
    generalize m / p = q at hm
    refine ⟨r.toNat, by omega, PeriodPair.mem_lattice.mpr ⟨q * w_measure + n * α, q * ν₁ + n * β, ?_⟩⟩
    have hr : ((r.toNat : ℕ) : ℂ) = r := by exact_mod_cast Int.toNat_of_nonneg h₀
    have h_pos_expr_2 : (m : ℂ) = r + p * q := by exact_mod_cast hm
    rw [hr]
    push_cast
    linear_combination (-(q : ℂ)) * hu - u * h_pos_expr_2
  · rintro ⟨k, -, hmem⟩
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
    have h_det_map : (w_measure : ℂ) * β - ν₁ * α = 1 := by exact_mod_cast det_bound_divisibility
    refine ⟨k + p * (a * β - b * α), b * w_measure - a * ν₁, ?_⟩
    push_cast
    linear_combination (a * β - b * α : ℂ) * hu + (w_measure * β - ν₁ * α : ℂ) * hab +
      (w - k * u) * h_det_map

lemma residue_uniqueness_mod_p (Λ : PeriodPair) {p : ℕ} {w_measure ν₁ α β : ℤ}
    (det_bound_divisibility : w_measure * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = w_measure * Λ.ω₁ + ν₁ * Λ.ω₂)
    {k k' : ℕ} (hk : k < p) (hk' : k' < p) (hmem : ((k : ℂ) - k') * u ∈ Λ.lattice) : k = k' := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  obtain ⟨ha, hb⟩ := period_pair_linear_independence_int Λ (a := p * a - ((k : ℤ) - k') * w_measure)
    (b := p * b - ((k : ℤ) - k') * ν₁) (by
      push_cast
      linear_combination (p : ℂ) * hab + ((k : ℂ) - k') * hu)
  have hdvd : (p : ℤ) ∣ (k : ℤ) - k' :=
    ⟨a * β - b * α, by linear_combination (-β) * ha + α * hb - ((k : ℤ) - k') * det_bound_divisibility⟩
  have habs : |(k : ℤ) - k'| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma mobius_im_formula (τ : ℂ) {w_measure ν₁ α β : ℤ} (det_bound_divisibility : w_measure * β - ν₁ * α = 1)
    (hD : (w_measure : ℂ) + ν₁ * τ ≠ 0) :
    (((α : ℂ) + β * τ) / (w_measure + ν₁ * τ)).im = τ.im / normSq ((w_measure : ℂ) + ν₁ * τ) := by
  have hN : normSq ((w_measure : ℂ) + ν₁ * τ) ≠ 0 := normSq_eq_zero.not.mpr hD
  have h_det_eq_one : (w_measure : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast det_bound_divisibility
  rw [div_im]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
    add_zero, zero_add]
  field_simp
  linear_combination τ.im * h_det_eq_one

end lattice_coset_fundamental

open lattice_coset_fundamental in
theorem prime_lattice_extension_exists_sigma_four_decomposition_2 : lattice_coset_fundamental := by
  intro Λ p w_measure ν₁ α β hp det_bound_divisibility
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set u : ℂ := (w_measure * Λ.ω₁ + ν₁ * Λ.ω₂) / p with h_u_exists_2
  have hu : (p : ℂ) * u = w_measure * Λ.ω₁ + ν₁ * Λ.ω₂ := by rw [h_u_exists_2]; field_simp
  refine ⟨⟨u, α * Λ.ω₁ + β * Λ.ω₂, period_pair_real_linear_independence Λ hp.ne_zero det_bound_divisibility⟩, rfl, rfl,
    fun w => ?_, fun k hk k' hk' h => residue_uniqueness_mod_p Λ det_bound_divisibility hu hk hk' h, ?_⟩
  · rw [PeriodPair.mem_lattice]
    exact lattice_coset_decomposition Λ hp.pos det_bound_divisibility hu w
  · have hω₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    set τ := Λ.ω₂ / Λ.ω₁ with hτ
    have hD : (w_measure : ℂ) + ν₁ * τ ≠ 0 := by
      intro h0
      have h' : (w_measure : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = 0 := by
        rw [hτ] at h0
        field_simp at h0
        linear_combination h0
      obtain ⟨h₀, h₁⟩ := period_pair_linear_independence_int Λ h'
      simp [h₀, h₁] at det_bound_divisibility
    have h_ratio_in_oval : (α * Λ.ω₁ + β * Λ.ω₂) / u = (p : ℝ) * (((α : ℂ) + β * τ) / (w_measure + ν₁ * τ)) := by
      rw [h_u_exists_2, hτ]
      rw [hτ] at hD
      push_cast
      field_simp
    have hN : 0 < normSq ((w_measure : ℂ) + ν₁ * τ) := normSq_pos.mpr hD
    change |((α * Λ.ω₁ + β * Λ.ω₂) / u).im| * ‖(w_measure : ℂ) + ν₁ * τ‖ ^ 2 = p * |τ.im|
    rw [h_ratio_in_oval, im_ofReal_mul, mobius_im_formula τ det_bound_divisibility hD, Complex.sq_norm, abs_mul, abs_div,
      abs_of_pos hN, Nat.abs_cast]
    field_simp

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
