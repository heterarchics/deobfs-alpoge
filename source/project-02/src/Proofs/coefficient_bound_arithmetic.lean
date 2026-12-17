import Proofs.flat_solution_system

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module

namespace flat_condition_e

def witt_vector_poly_bound {σ : Type} (P : MvPolynomial σ ℤ) (b : ℕ) : Prop := ∀ m, |P.coeff m| ≤ b

variable {σ τ : Type}

theorem coeff_bounded_by_X (s : σ) : witt_vector_poly_bound (X s : MvPolynomial σ ℤ) 1 := fun m => by
  classical
  rw [coeff_X']; split_ifs <;> simp

theorem witt_vector_poly_bound.mono {P : MvPolynomial σ ℤ} {b c : ℕ} (h : witt_vector_poly_bound P b) (hbc : b ≤ c) : witt_vector_poly_bound P c :=
  fun m => (h m).trans (by exact_mod_cast hbc)

theorem witt_vector_poly_bound.add {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : witt_vector_poly_bound P b) (hQ : witt_vector_poly_bound Q c) :
    witt_vector_poly_bound (P + Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_add]; push_cast; exact (abs_add_le _ _).trans (add_le_add (hP m) (hQ m))

theorem witt_vector_poly_bound.sub_2 {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : witt_vector_poly_bound P b) (hQ : witt_vector_poly_bound Q c) :
    witt_vector_poly_bound (P - Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_sub]; push_cast; exact (abs_sub _ _).trans (add_le_add (hP m) (hQ m))

theorem witt_vector_poly_bound.coeff_bounded_by_mul_X {P : MvPolynomial σ ℤ} {b : ℕ} (s : σ) (hP : witt_vector_poly_bound P b) : witt_vector_poly_bound (X s * P) b := fun m => by
  classical
  rw [coeff_X_mul']; split_ifs
  · exact hP _
  · simp

theorem witt_vector_poly_bound.growth_bound_finset_sum {α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) (b : ℕ) (h : ∀ i, witt_vector_poly_bound (P i) b) :
    witt_vector_poly_bound (∑ i ∈ s, P i) (s.card * b) := fun m => by
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (P i).coeff m| ≤ ∑ i ∈ s, |(P i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (b : ℤ) := Finset.sum_le_sum fun i _ => h i m
    _ = ((s.card * b : ℕ) : ℤ) := by simp

theorem witt_vector_poly_bound.rename {P : MvPolynomial σ ℤ} {b : ℕ} {f : σ → τ} (hf : Function.Injective f) (hP : witt_vector_poly_bound P b) :
    witt_vector_poly_bound (rename f P) b := fun m => by
  by_cases h : ∃ u ∈ P.support, u.mapDomain f = m
  · obtain ⟨u, -, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · push_neg at h
    rw [coeff_rename_eq_zero f P m fun u hu => by
      by_contra hc; exact h u (mem_support_iff.mpr hc) hu]
    simp

theorem coeff_bounded_by_builder {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, witt_vector_poly_bound (ρ i) (2 ^ k))
    (hΛ : ∀ f, witt_vector_poly_bound (Λ f) (2 ^ k)) (hμ : ∀ f, ∀ ψ ∈ use f, witt_vector_poly_bound (μ f ψ) (2 ^ k))
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) :
    witt_vector_poly_bound (flat_system_polynomials ρ Λ μ use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact ((hρ i).rename Sum.inl_injective).mono (Nat.le_mul_of_pos_left _ (by omega))
  · simp only [flat_system_polynomials]
    have hs : ∀ b : Bool, witt_vector_poly_bound (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ) (Finset.univ.card * 2 ^ k) := fun b =>
      witt_vector_poly_bound.growth_bound_finset_sum _ _ _ fun f => ((hΛ f).rename Sum.inl_injective).coeff_bounded_by_mul_X _
    refine ((((hs false).coeff_bounded_by_mul_X _).sub_2 ((coeff_bounded_by_X _).coeff_bounded_by_mul_X _)).sub_2 (hs true)).mono ?_
    rw [Finset.card_univ]; nlinarith
  · cases b
    · simp only [flat_system_polynomials]
      split_ifs with hψ
      · rw [add_mul, one_mul, mul_assoc]
        refine (((coeff_bounded_by_X _).add (((coeff_bounded_by_X _).coeff_bounded_by_mul_X _).coeff_bounded_by_mul_X _)).sub_2
          (((hμ f ψ hψ).rename Sum.inl_injective).coeff_bounded_by_mul_X _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity
    · simp only [flat_system_polynomials]
      split_ifs with hψ
      · refine ((((hμ f ψ hψ).rename Sum.inl_injective).coeff_bounded_by_mul_X _).sub_2 ((coeff_bounded_by_X _).coeff_bounded_by_mul_X _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity

theorem total_degree_mul_X_le {P : MvPolynomial σ ℤ} {d : ℕ} (s : σ) (h : P.totalDegree ≤ d) :
    (X s * P).totalDegree ≤ d + 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)

theorem total_degree_builder_le {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) : (flat_system_polynomials ρ Λ μ use j).totalDegree ≤ k + 3 := by
  have h_aeval_eq_20 : ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ k →
      (rename (Sum.inl : ι → Ext ι Φ Ψ) P).totalDegree ≤ k := fun P hP => (totalDegree_rename_le _ _).trans hP
  have h_idempotent_eq : ∀ s t : Ext ι Φ Ψ, (X s * X t : MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    total_degree_mul_X_le s (by rw [totalDegree_X])
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact (h_aeval_eq_20 _ (hρ i)).trans (by omega)
  · simp only [flat_system_polynomials]
    have hs : ∀ b : Bool, (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ k + 1 := fun b =>
      (totalDegree_finset_sum _ _).trans (Finset.sup_le fun f _ => total_degree_mul_X_le _ (h_aeval_eq_20 _ (hΛ f)))
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (total_degree_mul_X_le _ (hs false)).trans (by omega)
    · exact (h_idempotent_eq _ _).trans (by omega)
    · exact (hs true).trans (by omega)
  · cases b
    · simp only [flat_system_polynomials]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [add_mul, one_mul, mul_assoc]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]; omega
          · exact (total_degree_mul_X_le _ (h_idempotent_eq _ _)).trans (by omega)
        · exact (total_degree_mul_X_le _ (h_aeval_eq_20 _ (hμ f ψ hψ))).trans (by omega)
      · simp
    · simp only [flat_system_polynomials]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (total_degree_mul_X_le _ (h_aeval_eq_20 _ (hμ f ψ hψ))).trans (by omega)
        · exact (h_idempotent_eq _ _).trans (by omega)
      · simp

theorem log_bound_le_log_coefficient_weight_bounds {c : ℤ} {b : ℕ} (hb : 1 ≤ b) (h : |c| ≤ b) : bounded_height_framework.negation_vector c ≤ Real.log b := by
  unfold bounded_height_framework.negation_vector
  apply Real.log_le_log (by positivity)
  refine max_le (by exact_mod_cast hb) ?_
  rw [← Int.cast_abs]; exact_mod_cast h

theorem log_poly_exp_bound (k : ℕ) (hk : 3 ≤ k) : Real.log (((2 * k + 3) * 2 ^ k : ℕ) : ℝ) ≤ 4 * k := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k + 3 by positivity)
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem log_and_weighted_bound (k Q : ℕ) (θ : ℝ) (hk : 3 ≤ k) (hθ : (((100 * bound_k k * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (h_extra_75 : (q : ℝ) ≤ 2 * ((bound_k k : ℝ) * θ) ^ 10) :
    Real.log q ≤ θ ∧ (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ bound_k k * θ := by
  set K : ℝ := ((bound_k k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, bound_k]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have abs_norm_pos_4 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have h_theta_2 : s ^ 2 ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have h_siegel_exists : 0 ≤ θ := le_trans (sq_nonneg _) h_theta_2
  have norm_inv_two_real_le_one : r ^ 2 = θ := Real.sq_sqrt h_siegel_exists
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le h_theta_2
  have hr0 : 0 < r := by linarith
  have h_theta_nonneg : K * θ ≤ r ^ 3 := by rw [← norm_inv_two_real_le_one]; nlinarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have nonvanishing_log_representation : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log zero_character_bounded_denominator h_extra_75
    have k_theta_pos : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left h_theta_2 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log k_theta_pos h_theta_nonneg
    rw [Real.log_pow] at e2
    have eval_one_neg_three_sum_twelve := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  constructor
  · nlinarith
  · have im_lower_bound_relaxation : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have k_at_least_three : (20 : ℝ) * k ^ 3 * 31 ≤ 100 * K * K := by
      nlinarith
    have : (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)) hQ
    have h_one_le_gr : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
    have h_nonneg_qr : (0 : ℝ) ≤ Q * r := by positivity
    calc (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) := this
      _ = (20 * k ^ 3 * 31) * (Q * r) := by ring
      _ ≤ (100 * K * K) * (Q * r) := mul_le_mul_of_nonneg_right k_at_least_three h_nonneg_qr
      _ = K * r * ((Q : ℝ) * (100 * K)) := by ring
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left h_one_le_gr (by positivity)
      _ = K * θ := by rw [← norm_inv_two_real_le_one]; ring

end flat_condition_e
end bounded_height_framework.Flat
