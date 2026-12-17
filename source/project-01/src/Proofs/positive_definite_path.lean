import Proofs.norm_preserving_commuting_map
import Proofs.quadratic_form_bounds_9

namespace quadratic_form_bounds

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem quadratic_form_linearity (a b : ℝ) (x : κ → ℝ) :
    pullback_section_to_ring (a • P + b • Q) x = a * pullback_section_to_ring P x + b * pullback_section_to_ring Q x := by
  simp only [pullback_section_to_ring, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq κ] in
private theorem quadratic_form_nonneg_on_posdef (h : P.PosDef) (x : κ → ℝ) : 0 ≤ pullback_section_to_ring P x := by
  simpa [pullback_section_to_ring] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
theorem pos_def_separated_adjoint_bounded.limit_convex_on (hP : pos_def_separated_adjoint_bounded A adj t P) (hQ : pos_def_separated_adjoint_bounded A adj t Q) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    pos_def_separated_adjoint_bounded A adj t ((1 - ε) • P + ε • Q) where
  posDef := (hP.posDef.smul (sub_pos.2 h₁)).add (hQ.posDef.smul h₀)
  separated m hm := by
    rw [quadratic_form_linearity]
    nlinarith [hP.separated m hm, hQ.separated m hm]
  adjoint a := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      hP.adjoint, hQ.adjoint]
  bounded a x := by
    rw [quadratic_form_linearity, quadratic_form_linearity]
    nlinarith [hP.bounded a x, hQ.bounded a x]

theorem inverse_limit_existence (ht : Fintype.card κ ≤ t) (hρ : t_bound_exponent t ≤ ρ) (hP : pos_def_separated_adjoint_bounded A adj t P)
    (hQ : pos_def_separated_adjoint_bounded A adj t Q) (p : section_data ρ P) (q : section_data ρ Q) : ∃ (n : ℕ) (F : ℕ → Matrix κ κ ℝ), F 0 = P ∧ F n = Q ∧
      (∀ i ≤ n, pos_def_separated_adjoint_bounded A adj t (F i) ∧ section_data ρ (F i)) ∧
        ∀ i < n, equiv_structure (2 + rho_t_bound t (2 * t * ρ)) (F (i + 1)) (F i) := by
  obtain ⟨y, y₀, hy⟩ := id q
  let Φ : Matrix κ κ ℝ → ℝ := fun F => ∑ i, pullback_section_to_ring F ((↑) ∘ y i)
  have single : ∀ F : Matrix κ κ ℝ, F.PosDef → ∀ i, pullback_section_to_ring F ((↑) ∘ y i) ≤ Φ F := fun F h i =>
    Finset.single_le_sum (f := fun i => pullback_section_to_ring F ((↑) ∘ y i)) (fun _ _ => quadratic_form_nonneg_on_posdef h _) (Finset.mem_univ i)
  have ρ₁ : 1 ≤ ρ := (Nat.one_le_pow _ _ (by omega)).trans hρ
  have h_phi_le_t_rho : Φ Q ≤ t * ρ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i).trans (by
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) (Nat.cast_nonneg _))
  have below : ∀ (c : ℕ) F, pos_def_separated_adjoint_bounded A adj t F → (∀ i, pullback_section_to_ring Q ((↑) ∘ y i) ≤ c) → Φ F ≤ c →
      equiv_structure (rho_t_bound t c) Q F := fun c F h k le =>
    main_approximation_result_quadratic_form_bounds_2_2 ht hQ.posDef h.posDef h.separated y₀ k fun i => (single F h.posDef i).trans le
  obtain ⟨c, hc⟩ := exists_nat_ge (max (Φ P) (Φ Q))
  rw [max_le_iff] at hc
  obtain ⟨ε, ε₀, ε₁, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * rho_t_bound t c ≤ 1 := by
    have : (0 : ℝ) ≤ rho_t_bound t c := Nat.cast_nonneg _
    refine ⟨1 / (rho_t_bound t c + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Φ P / ε)
  rw [div_le_iff₀ ε₀] at hk
  replace hc := hc.symm
  obtain ⟨box_theta_transform, mv_polynomial_C_valid⟩ := hc
  induction k generalizing P with
  | zero | succ k ih => ?_
  all_goals
    by_cases of_target : Φ P ≤ (2 * t * ρ : ℕ)
    · refine ⟨1, fun i => i.casesOn P fun _ => Q, rfl, rfl, ?_, ?_⟩
      · rintro (_ | i) -
        exacts [⟨hP, p⟩, ⟨hQ, q⟩]
      · rintro (_ | i) hi
        · refine fun x => (below _ P hP (fun i => ((single Q hQ.posDef i).trans h_phi_le_t_rho).trans ?_) of_target x).trans ?_
          · exact_mod_cast (by nlinarith : t * ρ ≤ 2 * t * ρ)
          · exact mul_le_mul_of_nonneg_right (by simp) (quadratic_form_nonneg_on_posdef hP.posDef x)
        · omega
  · exact absurd (hk.trans (by simp; positivity)) of_target
  obtain ⟨G, hG, g, le⟩ := (hP.limit_convex_on hQ ε₀ ε₁).positive_definite_decomposition ht
  simp only [equiv_structure, one_mul, quadratic_form_linearity] at le
  have h_phi_bound : Φ G ≤ (1 - ε) * Φ P + ε * Φ Q := by
    simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le _
  have one : (1 : ℝ) ≤ t * ρ := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 ht)
      exact absurd (by simp [Φ]) of_target
    · exact_mod_cast Nat.mul_pos pos ρ₁
  push_cast at of_target hk
  rw [not_le] at of_target
  have perturbed_point : section_data ρ G := g.imp fun x k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 hρ)⟩
  obtain ⟨n, F, rfl, last, all, step⟩ := ih hG perturbed_point (by nlinarith) (by nlinarith)
  refine ⟨n + 1, fun i => i.casesOn P F, rfl, last, ?_, ?_⟩
  · rintro (_ | i) hi
    exacts [⟨hP, p⟩, all i (by omega)]
  · rintro (_ | i) hi
    · intro x
      have h₁ := below c P hP (fun i => (single Q hQ.posDef i).trans box_theta_transform) mv_polynomial_C_valid x
      have h₂ := quadratic_form_nonneg_on_posdef hP.posDef x
      have h₃ : (0 : ℝ) ≤ rho_t_bound t (2 * t * ρ) := Nat.cast_nonneg _
      have h₄ : ε * pullback_section_to_ring Q x ≤ pullback_section_to_ring P x := by nlinarith
      change pullback_section_to_ring (F 0) x ≤ _ * pullback_section_to_ring P x
      nlinarith [le x]
    · exact step i (by omega)

end quadratic_form_bounds
