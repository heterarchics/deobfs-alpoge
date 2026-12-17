module

public import Proofs.foldl_distance_bound
public import Proofs.outer_measure_properties

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

def lift_zmod_pair (m q₁ : ℕ) (f : ZMod m) (q : Fin (q₁ / m)) : ZMod q₁ := ((f.val + m * (q : ℕ) : ℕ) : ZMod q₁)

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁]

theorem log_card_fiber_bound {S : ℝ} (X : Fin (r + 1) × ν → product_finite_type → D → ZMod q₁) {T : product_finite_type → Θ}
    (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T)) (hH : H (shifted_pair (fun o x => X x o) T) ≤ S ^ 2) :
    Real.log (Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ)) ≤ S ^ 2 := by
  rw [← hU.H]
  exact hH

theorem log_card_bound_via_isomorphism {S : ℝ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hpq : p ^ n ≤ q₁)
    (X : Fin (r + 1) × ν → product_finite_type → D → ZMod q₁) {T : product_finite_type → Θ}
    (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T)) (hH : H (shifted_pair (fun o x => X x o) T) ≤ S ^ 2)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) :
    Real.log (Fintype.card ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n))) ≤ S ^ 2 := by
  have hX : uniform_random_variable fun o x => X x o := uniform_random_variable.fst_2 hU
  have h_continuous_on_3 : H (fun o x => X x o) ≤ S ^ 2 :=
    (entropy_deterministic_map hU.1 fun ω ω' h => congrArg Prod.fst h).trans hH
  rw [hX.H] at h_continuous_on_3
  refine le_trans (Real.log_le_log (by exact_mod_cast Fintype.card_pos) ?_) h_continuous_on_3
  have hR : Fintype.card (Λ → ZMod (p ^ n)) = Fintype.card (D → ZMod (p ^ n)) := (Fintype.card_congr R).symm
  have e1 : Fintype.card ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) =
      Fintype.card (Λ → ZMod (p ^ n)) ^ Fintype.card (Fin (r + 1) × ν) := by
    simp only [Fintype.card_fun, Fintype.card_prod]
    ring
  have e2 : Fintype.card (Fin (r + 1) × ν → D → ZMod q₁) =
      Fintype.card (D → ZMod q₁) ^ Fintype.card (Fin (r + 1) × ν) := by rw [Fintype.card_fun]
  have hle : Fintype.card (D → ZMod (p ^ n)) ≤ Fintype.card (D → ZMod q₁) := by
    simp only [Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_left hpq _
  rw [e1, e2, hR]
  exact_mod_cast Nat.pow_le_pow_left hle _

theorem approximation_disagreement_bound_cone_approximation_reindexing {S : ℝ} (hS : 100 ≤ S) (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (X : Fin (r + 1) × ν → product_finite_type → D → ZMod q₁) {T : product_finite_type → Θ} (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T))
    (hH : H (shifted_pair (fun o x => X x o) T) ≤ S ^ 2) (F₀ : Fin (r + 1) × ν → product_finite_type → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → product_finite_type → D → Fin (q₁ / p ^ n))
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, probability_x (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁) :
    probability_x (fun o => ∃ x j, X x o j ≠ lift_zmod_pair (p ^ n) q₁ (F₀ x o j) (Q x o j)) ≤ S ^ (-78 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set P : (Fin (r + 1) × ν) × D → product_finite_type → Prop := fun y o => (((X y.1 o y.2).val : ℕ) : ℤ) ≠
    (((F₀ y.1 o y.2).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q y.1 o y.2 : ℕ) : ℤ) with hP
  have zero_character_bounded_denominator : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  set c : ℝ := ((p ^ n : ℕ) : ℝ) / q₁ with hc
  have hunion : ∀ s : Finset ((Fin (r + 1) × ν) × D), probability_x (fun o => ∃ y ∈ s, P y o) ≤ s.card * c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [sieve_projection_bounds.prob_of_false]
    | insert a s ha ih =>
      have h1 := sieve_projection_bounds.density_subadditive_union (hX a.1 a.2) ih
      refine le_trans (sieve_projection_bounds.entropy_monotone_in_event fun o ho => ?_) (h1.trans (le_of_eq ?_))
      · obtain ⟨y, hy, h_deriv_approx⟩ := ho
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact Or.inl h_deriv_approx
        · exact Or.inr ⟨y, hy', h_deriv_approx⟩
      · rw [Finset.card_insert_of_notMem ha]
        push_cast
        ring
  have hsub := sieve_projection_bounds.entropy_monotone_in_event (A := fun o => ∃ x j, X x o j ≠ lift_zmod_pair (p ^ n) q₁ (F₀ x o j) (Q x o j))
    (B := fun o => ∃ y ∈ (Finset.univ : Finset ((Fin (r + 1) × ν) × D)), P y o) fun o ho => by
      obtain ⟨x, j, h⟩ := ho
      refine ⟨(x, j), Finset.mem_univ _, fun he => h ?_⟩
      have hn : (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by exact_mod_cast he
      rw [lift_zmod_pair, ← hn, ZMod.natCast_zmod_val]
  refine (hsub.trans (hunion _)).trans ?_
  have hX' : uniform_random_variable fun o x => X x o := uniform_random_variable.fst_2 hU
  have h_continuous_on_3 : H (fun o x => X x o) ≤ S ^ 2 :=
    (entropy_deterministic_map hU.1 fun ω ω' h => congrArg Prod.fst h).trans hH
  rw [hX'.H] at h_continuous_on_3
  have h_card_bound_51 : (Fintype.card (Fin (r + 1) × ν → D → ZMod q₁) : ℝ) =
      (q₁ : ℝ) ^ (Fintype.card (Fin (r + 1) × ν) * Fintype.card D) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring_nf
  rw [h_card_bound_51, Real.log_pow] at h_continuous_on_3
  have q_pow_bound : S ^ 80 ≤ (q₁ : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have : (0 : ℝ) ≤ S ^ 80 := by positivity
    nlinarith
  have h_log_inverse_eq : (1 : ℝ) ≤ Real.log q₁ := by
    rw [Real.le_log_iff_exp_le zero_character_bounded_denominator]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have : (3 : ℝ) ≤ S ^ 80 := by
      have : S ≤ S ^ 80 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    linarith
  have hK : ((Fintype.card ((Fin (r + 1) × ν) × D) : ℕ) : ℝ) ≤ S ^ 2 := by
    rw [Fintype.card_prod]
    push_cast
    have h0 : (0 : ℝ) ≤ (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by positivity
    push_cast at h_continuous_on_3
    nlinarith
  have imag_lower_bound : c ≤ (S ^ 80)⁻¹ := by
    rw [hc, div_le_iff₀ zero_character_bounded_denominator]
    have h80 : (0 : ℝ) < S ^ 80 := by positivity
    rw [← div_eq_inv_mul, le_div_iff₀ h80]
    push_cast
    nlinarith
  have h_product_one_valuation : S ^ (-78 : ℝ) = S ^ 2 * (S ^ 80)⁻¹ := by
    rw [show (-78 : ℝ) = 2 + (-80) by norm_num, Real.rpow_add hS0, Real.rpow_neg hS0.le]
    norm_num
  rw [Finset.card_univ, h_product_one_valuation]
  have hc0 : 0 ≤ c := by positivity
  exact mul_le_mul hK imag_lower_bound hc0 (by positivity)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing
