import Proofs.diophantine_elimination
import Proofs.evaluation_floor_separation
import Proofs.mv_poly_l1_norm

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.chain_indicator_evaluation
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial Height bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

def option_elim_rational {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def triple_rename_variant {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def normalized_directional_eval {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => edge_point y (v a) P / aeval y P

def modular_index_from_rational (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem additive_chain_indicator_evaluation {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    edge_point e v (p + q) = edge_point e v p + edge_point e v q := by
  simp [edge_point, mul_add, Finset.sum_add_distrib]

theorem subtraction_chain_indicator_evaluation {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    edge_point e (v - w) f = edge_point e v f - edge_point e w f := by
  simp [edge_point, sub_mul, Finset.sum_sub_distrib]

theorem constant_zero_chain_indicator_evaluation {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : edge_point e v (C c) = 0 := by
  simp [edge_point]

theorem variable_chain_indicator_evaluation {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : edge_point e v (X j) = v j := by
  unfold edge_point
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem dot_product_normalized_eval {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ normalized_directional_eval y v P = edge_point y (∑ a, z a • v a) P / aeval y P := by
  rw [minimal_poly_height_bounds.evaluation_floor_separation.bilinear_form_finite_sum, Finset.sum_div]
  simp only [dotProduct, normalized_directional_eval, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem aeval_rename_option_elim_chain_indicator_evaluation (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (option_elim_rational u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem rename_option_elim (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    edge_point (option_elim_rational u y) w (rename some f) = edge_point y (w ∘ some) f :=
  minimal_poly_height_bounds.evaluation_floor_separation.evaluation_rename_injective (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem aeval_embed_none_eq_u (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (option_elim_rational u y) (triple_rename_variant ξ none) = u := by
  simp [triple_rename_variant, option_elim_rational]

omit [Fintype ι] in
theorem aeval_embed_inl_eq_aeval (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (option_elim_rational u y) (triple_rename_variant ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  aeval_rename_option_elim_chain_indicator_evaluation u y (ξ i)

omit [Fintype ι] in
theorem aeval_embed_inr_inl_eq_aeval_plus_u (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (option_elim_rational u y) (triple_rename_variant ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (option_elim_rational u y) (rename some (ξ i) + X none) = _
  rw [map_add, aeval_rename_option_elim_chain_indicator_evaluation, aeval_X]; rfl

omit [Fintype ι] in
theorem aeval_embed_inr_inr_eq_aeval_plus_one (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (option_elim_rational u y) (triple_rename_variant ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (option_elim_rational u y) (rename some (ξ i) + C 1) = _
  rw [map_add, aeval_rename_option_elim_chain_indicator_evaluation, aeval_C, map_one]

theorem eval_embed_none_eq_w_none (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    edge_point (option_elim_rational u y) w (triple_rename_variant ξ none) = w none :=
  variable_chain_indicator_evaluation _ _ _

theorem eval_embed_inl_eq_eval_composed (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    edge_point (option_elim_rational u y) w (triple_rename_variant ξ (some (Sum.inl i))) = edge_point y (w ∘ some) (ξ i) :=
  rename_option_elim u y w (ξ i)

theorem eval_embed_inr_inl_eq_eval_plus_w_none (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    edge_point (option_elim_rational u y) w (triple_rename_variant ξ (some (Sum.inr (Sum.inl i)))) =
        edge_point y (w ∘ some) (ξ i) + w none := by
  show edge_point (option_elim_rational u y) w (rename some (ξ i) + X none) = _
  rw [additive_chain_indicator_evaluation, rename_option_elim, variable_chain_indicator_evaluation]

theorem eval_embed_inr_inr_eq_eval (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    edge_point (option_elim_rational u y) w (triple_rename_variant ξ (some (Sum.inr (Sum.inr i)))) =
        edge_point y (w ∘ some) (ξ i) := by
  show edge_point (option_elim_rational u y) w (rename some (ξ i) + C 1) = _
  rw [additive_chain_indicator_evaluation, rename_option_elim, constant_zero_chain_indicator_evaluation, add_zero]

theorem log_height_one_pow_two (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem padic_bounded_abs_eq_zero {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have moller_column_decomposition : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have moller_character_formula : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one moller_character_formula] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem padic_norm_two_mul_bound {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have blocks_eq : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [blocks_eq]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end chain_indicator_evaluation

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial Height bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

open chain_indicator_evaluation in
theorem main_result_28 : chain_indicator_evaluation := by
  intro _ h_weighted_bound_2 h_intro_var_15 A m k M ρ C ι Φ _ _ y ξ t J coloring_exists hA hk hM hξ hy left_kernel_of_one_minus_eps h_prod_le_j h_factorization_4
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) left_kernel_of_one_minus_eps
  set n : ℕ := ⌈J⌉₊ with hn
  have disjoint_not_mem : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_log_two_nonneg := Real.log_two_gt_d9
  have h_log_two_gt := Real.log_two_lt_d9
  have exp_nilpotent_intertiner : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right disjoint_not_mem (le_of_lt (lt_trans (by norm_num) h_log_two_nonneg))]
  have h_a_plus_two_ge_one : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have exp_cancel : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left h_a_plus_two_ge_one _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, main_estimates_and_descent (2 ^ (3 * A + 2)) (triple_rename_variant ξ o) := by
    have hX : main_estimates_and_descent (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 h_a_plus_two_ge_one (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
    have hC : main_estimates_and_descent (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 Nat.one_le_two_pow
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 exp_cancel
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (hξ i) _)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hAn
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves
              (hξ i) _) hX)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hAn
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves
              (hξ i) _) hC)
  have homogeneous_ideal_mem : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have pow_le_pow_bound : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_approx_bound_7 : ∀ l, logHeight₁ (option_elim_rational (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [log_height_one_pow_two]
      nlinarith [mul_le_mul_of_nonneg_left h_log_two_gt.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right homogeneous_ideal_mem (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right pow_le_pow_bound (by linarith))
  rcases h_intro_var_15 (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (option_elim_rational (2 ^ n) y)
      (triple_rename_variant ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym h_approx_bound_7 left_kernel_of_one_minus_eps with height_and_eval_zero | ⟨s, v, homomorphism_lift_via_surjection, hli, hfr⟩
  · exact Or.inl height_and_eval_zero
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have rho_pos : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) h_factorization_4
  have rho_cont_diff : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at rho_pos
      exact absurd rho_pos (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have h_complexity_bound : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [h_prod_le_j, exp_nilpotent_intertiner]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let f_map : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (coloring_exists (fun l => (∑ a, x a • v a) (some l)),
      modular_index_from_rational (2 * R) (x ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ none)))
  have deg_sum_le : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have k_lt_s : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast rho_cont_diff) homomorphism_lift_via_surjection
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', kernel_nonzero, hcol, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, nonvanishing_log_representation⟩ :=
      h_weighted_bound_2 s {o // aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o) ≠ 0}
      (fun o => aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o.1))
      (fun o => normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ o.1)) (2 * J) M ρ
      (C * N) f_map (fun o => o.2) hM hfr deg_sum_le
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have w_subset_x : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have h_w_nonneg : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact kernel_nonzero (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have h_lift_preserves_pair : coloring_exists (fun l => X₁ (some l)) = coloring_exists (fun l => X₂ (some l)) ∧
      modular_index_from_rational (2 * R) (x ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ none)) =
        modular_index_from_rational (2 * R) (x' ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have total_degree_le_n : ∀ P, (x - x') ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v P =
      edge_point (option_elim_rational (2 ^ n) y) W P / aeval (option_elim_rational (2 ^ n) y) P :=
    fun P => dot_product_normalized_eval _ _ (x - x') P
  have h_rs_bound : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o) ≠ 0 →
      |x ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ o)| ≤ R ∧
      |x' ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ o)| ≤ R := by
    intro o ho
    have h := homogeneous_poly_eval_bound_galois_valuation_analytic_structure ⟨o, ho⟩
    exact ⟨h.1.trans h_rs_bound, h.2.trans h_rs_bound⟩
  have h_aeval_ne_zero_2 : ∀ o, aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o) ≠ 0 →
      |edge_point (option_elim_rational (2 ^ n) y) X₁ (triple_rename_variant ξ o)| ≤
          R * |aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o)| ∧
      |edge_point (option_elim_rational (2 ^ n) y) X₂ (triple_rename_variant ξ o)| ≤
          R * |aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [dot_product_normalized_eval, dot_product_normalized_eval, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have imaginary_part_lower : ∀ o, aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => nonvanishing_log_representation ⟨o, ho⟩ q hq
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ o, aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ o))| < 1 →
      (x - x') ⬝ᵥ normalized_directional_eval (option_elim_rational (2 ^ n) y) v (triple_rename_variant ξ o) = 0 := by
    intro o boolean_component_weight h_j_bound_2
    have ho : aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ o) ≠ 0 := by rw [boolean_component_weight]; positivity
    have := padic_bounded_abs_eq_zero (fun q hq =>
        padic_norm_two_mul_bound hq boolean_component_weight (imaginary_part_lower o ho q hq)) h_j_bound_2
    linarith
  have h_w_none_eq : W none = 0 := by
    have height_bounded_of_strict : aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ none) ≠ 0 := by
      rw [aeval_embed_none_eq_u]; positivity
    have hb := hbd' none height_bounded_of_strict
    have h_approx_bound_4 := minimal_poly_height_bounds.evaluation_floor_separation.floor_separation_bound (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val h_lift_preserves_pair.2)
    have h0 := house_zero_eq_zero_house_function_and_theta_polynomials none (aeval_embed_none_eq_u _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [total_degree_le_n, eval_embed_none_eq_w_none, aeval_embed_none_eq_u] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have h_comp_eq : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [w_subset_x]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → edge_point y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (option_elim_rational (2 ^ n) y)
        (triple_rename_variant ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [aeval_embed_inr_inr_eq_aeval_plus_one, h0, zero_add]
    have hb := h_aeval_ne_zero_2 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, eval_embed_inr_inr_eq_eval, eval_embed_inr_inr_eq_eval, abs_one, mul_one] at hb
    have local_cont_diff_congruence_2 : |edge_point y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [h_comp_eq, subtraction_chain_indicator_evaluation]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (option_elim_rational (2 ^ n) y) (triple_rename_variant ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [aeval_embed_inr_inl_eq_aeval_plus_u, h0, zero_add]
    have hz := house_zero_eq_zero_house_function_and_theta_polynomials _ hvu (by
      rw [total_degree_le_n, hvu, eval_embed_inr_inl_eq_eval_plus_w_none, h_w_none_eq, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|edge_point y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |edge_point y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [total_degree_le_n, hvu, eval_embed_inr_inl_eq_eval_plus_w_none, h_w_none_eq, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [w_subset_x]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, h_lift_preserves_pair.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply h_w_nonneg
    funext o
    rcases o with _ | l
    · exact h_w_none_eq
    · have hl := congrFun h l
      show W (some l) = 0
      rw [w_subset_x, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have boolean_component_weight := aeval_embed_inl_eq_aeval (2 ^ n) y ξ i
      have h := imaginary_part_lower (some (Sum.inl i)) (by rw [boolean_component_weight]; exact h0) q hq
      rw [total_degree_le_n, boolean_component_weight, eval_embed_inl_eq_eval_composed] at h
      rw [show edge_point y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (edge_point y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have boolean_component_weight := aeval_embed_inl_eq_aeval (2 ^ n) y ξ i
    have hb := h_aeval_ne_zero_2 (some (Sum.inl i)) (by rw [boolean_component_weight]; exact hi)
    rw [boolean_component_weight, eval_embed_inl_eq_eval_composed, eval_embed_inl_eq_eval_composed] at hb
    exact hb

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds

end
