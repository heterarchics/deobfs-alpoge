module
public import Proofs.torsion_bound_weierstrass
public import Proofs.truncated_poly_valuation
public import Proofs.hermitian_modular_forms
public import Proofs.monic_root_magnitude_bound
import Proofs.additive_char_cyclotomic
import Proofs.j_invariant_surjectivity

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial UpperHalfPlane Real
open scoped MatrixGroups

private theorem coeff_bound_product_linear_factors_j_invariant_torsion {ι : Type*} (S : Finset ι) (g : ι → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ ψ ∈ S, ‖g ψ‖ ≤ M) (i : ℕ) :
    ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff i‖ ≤ (S.card.choose i : ℝ) * M ^ (S.card - i) := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rcases i with _ | j
    · simp
    · simp [coeff_one]
  | insert a S ha ih =>
    have hS : ∀ ψ ∈ S, ‖g ψ‖ ≤ M := fun ψ h => hg ψ (Finset.mem_insert_of_mem h)
    have ha' : ‖g a‖ ≤ M := hg a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm]
    rcases i with _ | j
    · have h0 := ih hS 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0 ⊢
      rw [mul_coeff_zero]
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0 * (X - C (g a)).coeff 0‖
          = ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0‖ * ‖g a‖ := by simp
        _ ≤ M ^ S.card * M := mul_le_mul h0 ha' (norm_nonneg _) (pow_nonneg hM _)
        _ = M ^ (S.card + 1) := (pow_succ M _).symm
    · rw [coeff_mul_X_sub_C, Nat.choose_succ_succ, Nat.add_sub_add_right]
      have h1 := ih hS j
      have h2 := ih hS (j + 1)
      have h3 : (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M ≤
          (S.card.choose (j + 1) : ℝ) * M ^ (S.card - j) := by
        by_cases hj : j + 1 ≤ S.card
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_eq, Nat.sub_add_cancel (by omega)]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j - (∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1) * g a‖
          ≤ ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j‖ +
              ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1)‖ * ‖g a‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (S.card.choose j : ℝ) * M ^ (S.card - j) +
              (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M := by
            gcongr
        _ ≤ ((S.card.choose j + S.card.choose (j + 1) : ℕ) : ℝ) * M ^ (S.card - j) := by
            push_cast
            linarith

theorem logarithmic_height_inequality_j_invariant_torsion {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (cyclotomic_subring p))) (hQ : Q.Monic)
    (hφ : ∀ σ : cyclotomic_subring p ≃+* cyclotomic_subring p,
      ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
        (∀ ψ, ψ.det = t → (φ ψ).det = t) ∧
        ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom ((cyclotomic_subring p).subtype.comp σ.toRingHom)
            ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
            (X - C (R (φ ψ) z₁ z₂)))
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomic_subring p, x ∈ E) (x₀ x₁ y : E) (e : ℕ)
    (log_height_division_bound : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣
      (bivariate_polynomial_substitution (cyclotomic_subfield_inclusion p E hE) Q x₀).coeff i)
    (hy : (truncated_polynomial_transform (bivariate_polynomial_substitution (cyclotomic_subfield_inclusion p E hE) Q x₀) x₁ e).IsRoot y) (s : E →+* ℂ) :
    log ‖s y‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
  classical
  obtain ⟨σ, hσ⟩ := cyclotomic_embedding_extends E hE s
  obtain ⟨φ, h_phi_5, card_le_k⟩ := hφ σ
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with h_s_def_3
  set P := bivariate_polynomial_substitution (cyclotomic_subfield_inclusion p E hE) Q x₀ with h_p_def_3
  have p_eq_maximal_ideal : P.Monic := hQ.map _
  have hPdeg : P.natDegree = Q.natDegree := hQ.natDegree_map _
  set P' := P.map (mapRingHom s) with h_p_def
  have h_preserved_data : P'.Monic := p_eq_maximal_ideal.map _
  have h_n_exists : P'.natDegree = Q.natDegree := by rw [p_eq_maximal_ideal.natDegree_map, hPdeg]
  have hy' : (truncated_polynomial_transform P' (s x₁) e).IsRoot (s y) := by
    have := hy.map (f := s)
    rwa [truncated_transform_commutes_with_ring_map] at this
  have aeval_height_bound_height_valuation_bounds : ∀ u : ℂ, (Polynomial.evalRingHom u).comp ((mapRingHom s).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (cyclotomic_subfield_inclusion p E hE))
        ![Polynomial.C x₀, Polynomial.X])) =
      MvPolynomial.eval₂Hom ((cyclotomic_subring p).subtype.comp σ.toRingHom) ![s x₀, u] := by
    intro u
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [cyclotomic_subfield_inclusion] using hσ a.1 a.2
    · intro i
      fin_cases i <;> simp
  have hcoeff : ∀ i (z₀ z : ℍ), modular_j_invariant_ratio z₀ = s x₀ →
      (P'.coeff i).eval (modular_j_invariant_ratio z) = (∏ ψ ∈ S, (X - C (R (φ ψ) z₀ z))).coeff i := by
    intro i z₀ z h0
    rw [← card_le_k z₀ z, coeff_map, h0, ← aeval_height_bound_height_valuation_bounds (modular_j_invariant_ratio z)]
    rw [coeff_map, h_p_def_3, bivariate_polynomial_substitution, coeff_map]
    rfl
  obtain ⟨z₀, hz₀⟩ := j_invariant_surjectivity.1 (s x₀)
  have h_q_lt_two_pow : Q.natDegree = S.card := by
    have h := congrArg Polynomial.natDegree (card_le_k z₀ z₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at h
  have hSp : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : S.card ≤ p ^ 4 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ]
      change Fintype.card (Fin 2 → Fin 2 → ZMod p) ≤ p ^ 4
      simp [ZMod.card, ← pow_mul]
    exact_mod_cast this
  set L := log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log 2 + log p ^ 3 with hessian_def
  set M := exp (10 ^ 30 * N * L) with matrix_def_proof
  have omega1_relation : 0 ≤ M := (exp_pos _).le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_intro_29 : ∀ z : ℍ, ‖modular_j_invariant_ratio z - s x₁‖ = 1 → ∀ ψ ∈ S, ‖R (φ ψ) z₀ z‖ ≤ M := by
    intro z hz ψ hψ
    have det_bound_divisibility : (φ ψ).det = t := h_phi_5 ψ (Finset.mem_filter.1 hψ).2
    have log_height_upper_bound_height_bounds_and_monotonicity := hR.size (φ ψ) z₀ z det_bound_divisibility
    have hu : log⁺ ‖modular_j_invariant_ratio z‖ ≤ log⁺ ‖s x₁‖ + log 2 := by
      have hle : ‖modular_j_invariant_ratio z‖ ≤ ‖s x₁‖ + 1 := by
        calc ‖modular_j_invariant_ratio z‖ = ‖(modular_j_invariant_ratio z - s x₁) + s x₁‖ := by rw [sub_add_cancel]
          _ ≤ ‖modular_j_invariant_ratio z - s x₁‖ + ‖s x₁‖ := norm_add_le _    _
          _ = ‖s x₁‖ + 1 := by rw [hz, add_comm]
      calc log⁺ ‖modular_j_invariant_ratio z‖ ≤ log⁺ (‖s x₁‖ + 1) :=
            posLog_le_posLog (by linarith [norm_nonneg (modular_j_invariant_ratio z)]) hle
        _ ≤ log 2 + log⁺ ‖s x₁‖ + log⁺ 1 := posLog_add
        _ = log⁺ ‖s x₁‖ + log 2 := by rw [posLog_one]; ring
    by_cases h0 : R (φ ψ) z₀ z = 0
    · rw [h0, norm_zero]
      exact omega1_relation
    · rw [← exp_log (norm_pos_iff.2 h0), matrix_def_proof]
      apply exp_le_exp.2
      rw [hz₀] at log_height_upper_bound_height_bounds_and_monotonicity
      refine log_height_upper_bound_height_bounds_and_monotonicity.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hessian_def]
      linarith
  have matrix_entry_decomp : ∀ i, (X - C (s x₁)) ^ ((P'.natDegree - i) * e) ∣ P'.coeff i := by
    intro i
    rw [h_n_exists, h_p_def, coeff_map, coe_mapRingHom]
    simpa [Polynomial.map_pow, Polynomial.map_sub] using Polynomial.map_dvd s (log_height_division_bound i)
  have h_deriv_bound_8 : ∀ i (u : ℂ), ‖u - s x₁‖ = 1 →
      ‖(P'.coeff i).eval u‖ ≤ (P'.natDegree.choose i : ℝ) * M ^ (P'.natDegree - i) := by
    intro i u hu
    obtain ⟨z, rfl⟩ := j_invariant_surjectivity.1 u
    rw [hcoeff i z₀ z hz₀, h_n_exists, h_q_lt_two_pow]
    exact coeff_bound_product_linear_factors_j_invariant_torsion S _ omega1_relation (h_intro_29 z hu) i
  have hbound := root_magnitude_bound_monic_poly h_preserved_data (s x₁) e M omega1_relation matrix_entry_decomp h_deriv_bound_8 (s y) hy'
  rw [h_n_exists, h_q_lt_two_pow] at hbound
  have h_p_ge_eight : (8 : ℝ) ≤ p := by
    have : 8 ≤ p := le_trans (by norm_num) hp
    exact_mod_cast this
  have h_log_le_pj : 2 ≤ log p := by
    have z_sub_x_ne_zero : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have := log_le_log (by norm_num) h_p_ge_eight
    linarith [log_two_gt_d9]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hR.pos.1
  have hA : 0 ≤ log⁺ ‖s x₀‖ := posLog_nonneg
  have hB : 0 ≤ log⁺ ‖s x₁‖ := posLog_nonneg
  have linear_le_tower : log 2 < 1 := by linarith [log_two_lt_d9]
  have h_log_two_2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have h_algebra_map_eq_2 : 0 ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
    positivity
  by_cases hsy : s y = 0
  · rw [hsy, norm_zero, log_zero]
    exact h_algebra_map_eq_2
  have hpos : 0 < ‖s y‖ := norm_pos_iff.2 hsy
  have hp0 : (0 : ℝ) < p := by linarith
  calc log ‖s y‖ ≤ log (2 * (p : ℝ) ^ 4 * M) := by
        refine log_le_log hpos (hbound.trans ?_)
        gcongr
    _ = log 2 + 4 * log p + 10 ^ 30 * N * L := by
        rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (by positivity),
          log_pow, log_exp]
        push_cast
        ring
    _ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
        rw [hessian_def]
        push_cast
        have hsq : 4 ≤ log p ^ 2 := by nlinarith
        have hp3 : 4 * log p ≤ log p ^ 3 := by
          have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ log p)
          linarith [show log p ^ 3 = log p ^ 2 * log p by ring]
        have h_log_cube_ge : 8 ≤ log p ^ 3 := by linarith
        have hK : (2 : ℝ) ≤ 10 ^ 30 * N := by nlinarith
        have hK0 : (0 : ℝ) ≤ 10 ^ 30 * N := by linarith
        have f1 := mul_le_mul_of_nonneg_left hp3 hK0
        have f2 := mul_le_mul_of_nonneg_left h_log_cube_ge hK0
        have parametric_hypotheses_imply_cardinality_bound := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ log p)
        have pair_four_eq_and := mul_le_mul_of_nonneg_left linear_le_tower.le hK0
        have pair_five_eq_ex : 0 ≤ 10 ^ 30 * (N : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖) := by positivity
        nlinarith

end valuation_height_bounds_4.entropy_structure
