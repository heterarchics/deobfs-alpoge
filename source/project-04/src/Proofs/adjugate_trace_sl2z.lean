module
public import Proofs.torsion_bound_weierstrass
import all Proofs.sl2_zmod_lifting

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open UpperHalfPlane
open scoped MatrixGroups

private theorem adjugate_trace_commute {R : Type*} [CommRing R] (S ψ : Matrix (Fin 2) (Fin 2) R) :
    (S * ψ.adjugate).trace = (S.adjugate * ψ).trace := by
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

theorem sl2z_approximation_mod_p {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hS : S.det = 1) (pred_trace : (S.adjugate * ψ).trace = 0) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = S ∧ ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ),
      s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧
        ∀ X ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧ -X ∉ s ∧ ∀ τ : ℍ, perm_preserves_agreement_sets X τ (γ • τ) := by
  obtain ⟨γ, hγ⟩ := surject_sl2Z_to_sl2ZMod (p := p) hS
  refine ⟨γ, hγ, ?_⟩
  set K := ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ with hK
  have residue_ring_hom : K ^ 4 ≤ p := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h1 : (K : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le h0
    have h2 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    have h3 : (K : ℝ) ^ 4 ≤ p := h2 ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
    exact_mod_cast h3
  have det_eq_one_3 : γ.1.det = 1 := γ.2
  have det_bound_divisibility : ∀ k : ℤ, (k • γ.1).det = k ^ 2 := fun k => by
    rw [Matrix.det_smul, det_eq_one_3, Fintype.card_fin, mul_one]
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • γ.1 := by
    intro a b hab
    have h := congrArg Matrix.det hab
    simp only [det_bound_divisibility] at h
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) (by exact_mod_cast h)
  refine ⟨(Finset.Icc 1 K).image fun k : ℕ => (k : ℤ) • γ.1, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]
  intro X hX
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨from_membership, h_log_le_sub_one_2⟩ := Finset.mem_Icc.1 hk
  have tk_plus_one_le : k ^ 4 ≤ p := (Nat.pow_le_pow_left h_log_le_sub_one_2 4).trans residue_ring_hom
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hkp : k < p := by
    by_contra h
    push Not at h
    have h1 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 2 * k ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h_k_lt_z : ((k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have height_invariance_under_field_embedding : ((k : ℤ) • γ.1).map ((↑) : ℤ → ZMod p) = ((k : ℤ) : ZMod p) • S := by
    rw [← hγ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have det_pos_2 : 0 < ((k : ℤ) • γ.1).det := by
    rw [det_bound_divisibility]
    positivity
  refine ⟨⟨?_, det_pos_2, Or.inl ⟨?_, ?_⟩⟩, ?_, fun τ => ⟨det_pos_2, ?_⟩⟩
  · rw [height_invariance_under_field_embedding]
    intro h0
    have h := congrArg Matrix.det h0
    rw [Matrix.det_smul, hS, Matrix.det_zero] at h
    simp at h
    exact h_k_lt_z (by exact_mod_cast h)
  · rw [height_invariance_under_field_embedding, Matrix.smul_mul, Matrix.trace_smul, adjugate_trace_commute S ψ, pred_trace, smul_zero]
  · rw [det_bound_divisibility, ← pow_mul]
    exact_mod_cast tk_plus_one_le
  · intro hneg
    obtain ⟨k', hk', h_k_prime_def⟩ := Finset.mem_image.1 hneg
    have h_k_ge_one := (Finset.mem_Icc.1 hk').1
    have hsum : ((k' : ℤ) + k) • γ.1 = 0 := by
      rw [add_smul, h_k_prime_def, neg_add_cancel]
    have h := congrArg Matrix.det hsum
    rw [det_bound_divisibility, Matrix.det_zero] at h
    have : (0 : ℤ) < (k' : ℤ) + k := by omega
    nlinarith
  · have aeval_scaling_homogeneous_norm_and_integral_dependence := UpperHalfPlane.coe_specialLinearGroup_apply γ τ
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at aeval_scaling_homogeneous_norm_and_integral_dependence
    have hD : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
      intro hD
      have hasFDeriv_im_of_hasDerivAt := (γ • τ).im_pos
      rw [← UpperHalfPlane.coe_im, aeval_scaling_homogeneous_norm_and_integral_dependence, hD, div_zero] at hasFDeriv_im_of_hasDerivAt
      simp at hasFDeriv_im_of_hasDerivAt
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_div_assoc', eq_div_iff hD]
    ring

end valuation_height_bounds_4.entropy_structure
