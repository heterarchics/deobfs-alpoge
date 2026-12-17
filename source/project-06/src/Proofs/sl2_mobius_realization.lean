module

public import Proofs.divisor_triple_upper_half
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

private lemma sl2_integer_factorization (p q r s : ℤ) (hm : 0 < p * s - q * r) :
    ∃ α β γ' δ a b d : ℤ, α * δ - β * γ' = 1 ∧ 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧
      a * d = p * s - q * r ∧ α * a = p ∧ γ' * a = r ∧ α * b + β * d = q ∧
      γ' * b + δ * d = s := by
  set g : ℤ := (Int.gcd p r : ℤ) with g_def
  have hg : 0 < g := by
    rw [g_def, Nat.cast_pos, Int.gcd_pos_iff]
    by_contra h
    push Not at h
    rw [h.1, h.2] at hm
    simp at hm
  obtain ⟨p', hp⟩ : g ∣ p := Int.gcd_dvd_left p r
  obtain ⟨r', hr⟩ : g ∣ r := Int.gcd_dvd_right p r
  set u := Int.gcdA p r
  set v := Int.gcdB p r
  have h_bezout : g = p * u + r * v := Int.gcd_eq_gcd_ab p r
  have h1 : p' * u + r' * v = 1 := by
    refine mul_left_cancel₀ hg.ne' ?_
    linear_combination (-1 : ℤ) * h_bezout - u * hp - v * hr
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = p' * s - r' * q := ⟨_, rfl⟩
  have hgd : g * d = p * s - q * r := by linear_combination g * hd - s * hp + q * hr
  have finrank_pos_3 : 0 < d := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℤ, b₀ = u * q + v * s := ⟨_, rfl⟩
  have log_height_division_bound : d * (b₀ / d) + b₀ % d = b₀ := Int.mul_ediv_add_emod b₀ d
  refine ⟨p', p' * (b₀ / d) - v, r', r' * (b₀ / d) + u, g, b₀ % d, d, ?_, hg, finrank_pos_3,
    Int.emod_nonneg _ finrank_pos_3.ne', Int.emod_lt_of_pos _ finrank_pos_3, hgd, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination (-1 : ℤ) * hp
  · linear_combination (-1 : ℤ) * hr
  · linear_combination p' * log_height_division_bound + p' * hb₀ - v * hd + q * h1
  · linear_combination r' * log_height_division_bound + r' * hb₀ + u * hd + s * h1

theorem sl2_action_realizes_mobius (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) :
    ∃ γ : SL(2, ℤ), ∃ x ∈ divisors_antidiagonal_triple_set A.det.toNat, ∀ τ : ℍ,
      ((γ • triple_to_upper_half_plane x τ : ℍ) : ℂ) = (A 0 0 * τ + A 0 1) / (A 1 0 * τ + A 1 1) := by
  obtain ⟨α, β, γ', δ, a, b, d, det_bound_divisibility, ha, hd, hb, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, block_sign_matrix, hαa, h_card_gamma, h_log_bound_11, h_gamma_le_b⟩ :=
    sl2_integer_factorization (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by rw [← Matrix.det_fin_two]; exact hA)
  have h_det_ne_zero_5 : A.det = a * d := by rw [Matrix.det_fin_two]; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![α, β; γ', δ] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; exact det_bound_divisibility⟩, rfl⟩
  refine ⟨γ,
    (a.toNat, b.toNat, d.toNat), ?_, fun τ ↦ ?_⟩
  · refine Finset.mem_biUnion.2 ⟨(a.toNat, d.toNat), Nat.mem_divisorsAntidiagonal.2 ⟨?_, ?_⟩,
      Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), rfl⟩⟩
    · rw [h_det_ne_zero_5, Int.toNat_mul ha.le hd.le]
    · omega
  have hcast : ∀ n : ℤ, 0 ≤ n → ((n.toNat : ℕ) : ℂ) = (n : ℂ) := fun n hn ↦ by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  have h_bound_27 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hasFDeriv_im_of_hasDerivAt : 0 < (((a.toNat : ℂ) * τ + b.toNat) / d.toNat).im := by
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
    have : (((a : ℂ) * τ + b) / d).im = a * τ.im / d := by
      simp [Complex.div_intCast_im]
    rw [this]
    have : (0 : ℝ) < a := by exact_mod_cast ha
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := τ.im_pos
    positivity
  have hx : (triple_to_upper_half_plane (a.toNat, b.toNat, d.toNat) τ : ℂ) = ((a : ℂ) * τ + b) / d := by
    rw [triple_to_upper_half_plane, ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
    change ((a.toNat : ℂ) * τ + b.toNat) / d.toNat = _
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
  rw [coe_specialLinearGroup_apply, hx]
  simp only [hγ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hnum : (α : ℂ) * (((a : ℂ) * τ + b) / d) + β = ((A 0 0 : ℂ) * τ + A 0 1) / d := by
    rw [← hαa, ← h_log_bound_11]
    push_cast
    field_simp
    ring
  have hden : (γ' : ℂ) * (((a : ℂ) * τ + b) / d) + δ = ((A 1 0 : ℂ) * τ + A 1 1) / d := by
    rw [← h_card_gamma, ← h_gamma_le_b]
    push_cast
    field_simp
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ h_bound_27]

end modular_forms_q_expansion
