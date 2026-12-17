module
public import Proofs.weierstrass_linear_independence

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

private theorem period_pair_omega1_ne_zero_weierstrass_norm_bound_main_chain (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem omega1_norm_bound_by_lattice (Λ : PeriodPair) (hΛ : good_basis_structure_valuation_transcendence_main Λ) {ω : ℂ}
    (hω : ω ∈ Λ.lattice) (h0 : ω ≠ 0) : 3 * ‖Λ.ω₁‖ ^ 2 ≤ 4 * ‖ω‖ ^ 2 := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have h1 := period_pair_omega1_ne_zero_weierstrass_norm_bound_main_chain Λ
  have h_inductive_result : 1 ≤ ‖Λ.ω₂ / Λ.ω₁‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr h1)]
    simpa using hΛ.1
  have hasFDeriv_re_of_hasDerivAt : |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2 := hΛ.2
  set τ := Λ.ω₂ / Λ.ω₁ with hτ
  have hω₂ : Λ.ω₂ = Λ.ω₁ * τ := by rw [hτ]; field_simp
  have hsq : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h := Complex.sq_norm τ
    rw [Complex.normSq_apply] at h
    nlinarith
  have has_deriv_re : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_abs τ.re
    nlinarith [abs_nonneg τ.re]
  have key : 3 ≤ 4 * ((m + n * τ.re) ^ 2 + (n * τ.im) ^ 2) := by
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      have hm : m ≠ 0 := by rintro rfl; simp at h0
      have h' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      push_cast
      nlinarith [sq_abs (m : ℝ), mul_le_mul h' h' zero_le_one (abs_nonneg (m : ℝ))]
    · have h' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      nlinarith [sq_nonneg ((m : ℝ) + n * τ.re), sq_nonneg τ.im]
  have exp_nilpotent_intertiner : (m : ℂ) * Λ.ω₁ + n * Λ.ω₂ = Λ.ω₁ * (m + n * τ) := by rw [hω₂]; ring
  have hw : ‖(m : ℂ) + n * τ‖ ^ 2 = (m + n * τ.re) ^ 2 + (n * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [exp_nilpotent_intertiner, norm_mul, mul_pow, hw]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg ‖Λ.ω₁‖)]

private theorem scaled_period_pair_div_prime (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) :
    lattice_point_from_zmod_pair Λ (standard_basis_vector_weierstrass_norm_bound_main_chain p) = Λ.ω₁ / p := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [lattice_point_from_zmod_pair, standard_basis_vector_weierstrass_norm_bound_main_chain, ZMod.val_one]

private theorem lattice_summable_inv_pow_four (Λ : PeriodPair) :
    Summable fun ω : Λ.lattice => ‖(ω : ℂ)‖⁻¹ ^ 4 := by
  have h := ZLattice.summable_norm_zpow Λ.lattice (-4) (by rw [PeriodPair.finrank_lattice]; norm_num)
  refine h.congr fun ω => ?_
  simp [_root_.zpow_neg, inv_pow]

private theorem lattice_sum_inv_pow_four_bound (Λ : PeriodPair) (hΛ : good_basis_structure_valuation_transcendence_main Λ) (hL : lattice_norm_and_truncation_bounds) :
    ∑' ω : Λ.lattice, ‖(ω : ℂ)‖⁻¹ ^ 4 ≤ 30 / ‖Λ.ω₁‖ ^ 4 := by
  have h := (hL Λ hΛ).2 1 le_rfl
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have hf : (fun v : Fin 2 → ℤ =>
      if (1 : ℝ) ≤ ‖v‖ then ‖(v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) =
      fun v => ‖((e v : Λ.lattice) : ℂ)‖⁻¹ ^ 4 := by
    funext v
    have homogeneous_form_eval_diophantine_approximation_main_2 : ((e v : Λ.lattice) : ℂ) = (v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂ := by
      simp [e, PeriodPair.latticeEquiv_symm_apply]
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    split_ifs with boolean_component_weight
    · rfl
    · have cons_le_sum_pairs : v = 0 := by
        by_contra kernel_nonzero
        apply boolean_component_weight
        obtain ⟨i, hi⟩ := Function.ne_iff.mp kernel_nonzero
        calc (1 : ℝ) ≤ ‖v i‖ := by
              rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi
          _ ≤ ‖v‖ := norm_le_pi_norm v i
      subst cons_le_sum_pairs
      simp
  rw [hf, Equiv.tsum_eq e (fun ω : Λ.lattice => ‖(ω : ℂ)‖⁻¹ ^ 4)] at h
  simpa using h

theorem singleton_bound_implication_chain_weierstrass_norm_bound_main_chain_2 : singleton_bound_implication_chain_weierstrass_norm_bound_main_chain_3 := by
  intro hL hD p _ Λ hp hΛ
  have h1 := period_pair_omega1_ne_zero_weierstrass_norm_bound_main_chain Λ
  have ha : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_p_ge_eight : (10 : ℝ) ^ 8 ≤ p := by exact_mod_cast hp
  rw [sum_weierstrass_p_squared, Finset.sum_singleton, scaled_period_pair_div_prime]
  set z : ℂ := Λ.ω₁ / p with hz
  have h_z_eq_neg_sum : ‖z‖ = ‖Λ.ω₁‖ / p := by simp [hz]
  have h_integrable_4 : ∀ ω ∈ Λ.lattice, ω ≠ 0 → 2 * ‖z‖ ≤ ‖ω‖ := by
    intro ω hω h0
    have h3 := omega1_norm_bound_by_lattice Λ hΛ hω h0
    have hab : ‖Λ.ω₁‖ ≤ 2 * ‖ω‖ := by
      by_contra hc'
      have hc := not_le.mp hc'
      nlinarith [norm_nonneg ω, mul_pos (sub_pos.mpr hc) (by linarith [norm_nonneg ω] : (0 : ℝ) < ‖Λ.ω₁‖ + 2 * ‖ω‖)]
    rw [h_z_eq_neg_sum, ← mul_div_assoc, div_le_iff₀ hp0]
    nlinarith [norm_nonneg ω]
  have norm_nonneg_z : z ≠ 0 := div_ne_zero h1 (by exact_mod_cast hp0.ne')
  have z_not_in_lattice : z ∉ Λ.lattice := by
    intro obtain_decomp
    have := h_integrable_4 z obtain_decomp norm_nonneg_z
    have : ‖z‖ ≤ 0 := by linarith
    exact norm_nonneg_z (norm_le_zero_iff.mp this)
  have hS := hD Λ z z_not_in_lattice
  rw [← hS.tsum_eq, hS.summable.tsum_eq_add_tsum_ite 0]
  set R := ∑' ω : Λ.lattice, if ω = 0 then 0 else 6 / (z - ω) ^ 4 with hR
  have existence_special_eigenvector : ∀ ω : Λ.lattice,
      ‖(if ω = 0 then 0 else 6 / (z - ω) ^ 4 : ℂ)‖ ≤ 96 * ‖(ω : ℂ)‖⁻¹ ^ 4 := by
    intro ω
    split_ifs with h0
    · simp only [norm_zero]; positivity
    · have h_orthogonal_nilpotent : (ω : ℂ) ≠ 0 := by simpa using h0
      have hf := h_integrable_4 ω ω.2 h_orthogonal_nilpotent
      have hb : 0 < ‖(ω : ℂ)‖ := norm_pos_iff.mpr h_orthogonal_nilpotent
      have hd : ‖(ω : ℂ)‖ / 2 ≤ ‖z -    ω‖ := by
        have := norm_sub_norm_le (ω     : ℂ) z
        rw [norm_sub_rev] at this
        linarith
      rw [norm_div, norm_pow, inv_pow,  show ‖(6 : ℂ)‖ = 6 by norm_num]
      calc 6 / ‖z - ω‖ ^ 4 ≤ 6 / (‖(ω   : ℂ)‖ / 2) ^ 4 := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact pow_le_pow_left₀ (by  positivity) hd 4
        _ = 96 * (‖(ω : ℂ)‖ ^ 4)⁻¹ :=   by field_simp; norm_num
  have hT := lattice_summable_inv_pow_four Λ
  have hsum : Summable fun ω : Λ.lattice => ‖(if ω = 0 then 0 else 6 / (z - ω) ^ 4 : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) existence_special_eigenvector (hT.mul_left 96)
  have h_eventually_bound : ‖R‖ ≤ 96 * (30 / ‖Λ.ω₁‖ ^ 4) := by
    calc ‖R‖ ≤ ∑' ω : Λ.lattice, ‖(if ω = 0 then 0 else 6 / (z - ω) ^ 4 : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' ω : Λ.lattice, 96 * ‖(ω : ℂ)‖⁻¹ ^ 4 := hsum.tsum_le_tsum existence_special_eigenvector (hT.mul_left 96)
      _ = 96 * ∑' ω : Λ.lattice, ‖(ω : ℂ)‖⁻¹ ^ 4 := tsum_mul_left
      _ ≤ 96 * (30 / ‖Λ.ω₁‖ ^ 4) := by
          gcongr
          exact lattice_sum_inv_pow_four_bound Λ hΛ hL
  have h_norm_eq : ‖(6 / (z - ((0 : Λ.lattice) : ℂ)) ^ 4 : ℂ)‖ = 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
    simp only [ZeroMemClass.coe_zero, sub_zero, norm_div, norm_pow, h_z_eq_neg_sum]
    rw [show ‖(6 : ℂ)‖ = 6 by norm_num]
    field_simp
  have distance_triangle_ineq := norm_sub_le (6 / (z - ((0 : Λ.lattice) : ℂ)) ^ 4 + R) R
  rw [add_sub_cancel_right, h_norm_eq] at distance_triangle_ineq
  have nonneg_eight_m0 : (2880 : ℝ) ≤ (p : ℝ) ^ 4 :=
    le_trans (by norm_num) (le_trans h_p_ge_eight (le_self_pow₀ (by linarith) (by norm_num)))
  have hA : 0 < ‖Λ.ω₁‖ ^ 4 := by positivity
  have hfin : 5 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 + 96 * (30 / ‖Λ.ω₁‖ ^ 4) ≤ 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
    rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hA]
    linarith
  linarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
