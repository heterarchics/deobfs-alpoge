import Proofs.schanuel_height_determinant

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial NumberField IsDedekindDomain witt_vector_height_assembly.hensel_lift_transcendence

namespace padic_norm_height_spectrum

theorem evaluation_linear_combination_valuation_properties_2 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    mv_polynomial_log_derivative t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * mv_polynomial_log_derivative t (v b) f := by
  simp only [mv_polynomial_log_derivative, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padic_norm_le_one_of_nonneg_val_valuation_properties_2 {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem padic_norm_coefficient_bound {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : evaluation_data_conditions d s e x₀ v x V) (a : Fin s)
    (hC : padic_valuation_condition q x ((C * V) a)) :
    ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have height_bound_bilinear : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [height_bound_bilinear, evaluation_linear_combination_valuation_properties_2]
  by_cases h0 : MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f = 0
  · simp [mv_polynomial_log_derivative, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padic_norm_le_one_of_nonneg_val_valuation_properties_2 (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padic_norm_le_one_of_nonneg_val_valuation_properties_2 hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem height_one_spectrum_multiplicative_padic_norm_height_spectrum_2 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : number_field_height_closure.valuation_ratio w q (y * z) = number_field_height_closure.valuation_ratio w q y +
        number_field_height_closure.valuation_ratio w q z := by
  unfold number_field_height_closure.valuation_ratio number_field_height_closure.height_one_valuation_log
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem height_one_spectrum_q_nonzero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : number_field_height_closure.prime_in_valuation_ideal w q) :
    number_field_height_closure.height_one_valuation_log w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have kernel_nonzero : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log kernel_nonzero one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold number_field_height_closure.height_one_valuation_log
  omega

theorem height_one_spectrum_q_power {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : number_field_height_closure.prime_in_valuation_ideal w q) (s : ℕ) :
    number_field_height_closure.valuation_ratio w q ((q : L) ^ s) = s := by
  have h : (number_field_height_closure.height_one_valuation_log w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (height_one_spectrum_q_nonzero hw)
  have hp : number_field_height_closure.height_one_valuation_log w ((q : L) ^ s) = s * number_field_height_closure.height_one_valuation_log w (q : L) := by
    unfold number_field_height_closure.height_one_valuation_log
    rw [map_pow, WithZero.log_pow]
    ring
  unfold number_field_height_closure.valuation_ratio
  rw [hp]
  push_cast
  field_simp

end padic_norm_height_spectrum

open padic_norm_height_spectrum in
theorem namespace_assembly_schanuel_height_assembly : padic_norm_height_spectrum := by
  intro _ m_le_m_sq h_weighted_homog_sum closed_under_d F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw omega1_relation hC h_det_bound
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := evaluation_matrix_schanuel_height_assembly x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, h_intro_b, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det ≠ 0 := by
    rw [m_le_m_sq]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) omega1_relation
  have det_bound_divisibility : N.det = (q : L) ^ s * (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det := by
    rw [hN, m_le_m_sq, m_le_m_sq, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ a' x₀) - K - 0 ≤
          number_field_height_closure.valuation_ratio w q (N a a') := by
    intro a a' kernel_nonzero
    have eventually_near_zero_2 : hensel_lift_transcendence.ratio_mod_p x₀ ((C' * v) a) ≠ 0 := fun h0 => kernel_nonzero (by simp [hN, evaluation_matrix_schanuel_height_assembly, h0])
    have height_bound_bilinear : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := h_intro_b (C' a)
    rw [← height_bound_bilinear] at hγ
    have hb := (h_weighted_homog_sum F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ eventually_near_zero_2
      (padic_norm_coefficient_bound hG a (h_det_bound a))).1
    simpa [hN, evaluation_matrix_schanuel_height_assembly] using hb
  have log_bound := closed_under_d L w q s N
      (fun a' => number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [det_bound_divisibility]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [det_bound_divisibility, height_one_spectrum_multiplicative_padic_norm_height_spectrum_2 w q (pow_ne_zero _ hq) hD0, padic_norm_height_spectrum.height_one_spectrum_q_power hw] at log_bound
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at log_bound
  linarith

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
