module
public import Proofs.height_linear_recurrence
public import Proofs.place_basis_comap
public import Proofs.schneider_lakserman_estimate
public import Proofs.bounded_subring_height

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open bounded_subring_linear_recurrence_and_polynomial_bounds in
theorem frame_indexing_data.main_approximation_theorem_linear_recurrence_and_polynomial_bounds (m d : ℕ) : ∃ c : ℕ,
    ∀ (Φ : Type) [Finite Φ] (n D B k : ℕ) (Ω : Type) (F K : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)]
      [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] (J : Ω → ℝ) (S : ∀ o, frame_indexing_data (F o) (K o) Φ)
      (E : ∀ o, Submodule (F o) (K o)) (b : ∀ o, Fin m → K o) (C₀ : ℝ), n * D ≤ B →
      (∀ o, finrank ℚ (F o) = d) → (∀ o, Real.log (discr (F o)).natAbs ≤ C₀ * max 1 (J o)) →
      (∀ o, (S o).bounded_degree_condition_schneider_lakserman_estimate (E o) k n D) → (∀ o, LinearIndependent (F o) (b o)) →
      (∀ o, Submodule.span (F o) (Set.range (b o)) = E o) →
      (∀ c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        (fun o => (((S o).frame c₀).trace_polynomial (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ∈
          bounded_subring_linear_recurrence_and_polynomial_bounds F J) →
      ∃ (f : ∀ o, Fin m → K o) (lam : Ω → Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (bounded_subring_linear_recurrence_and_polynomial_bounds F J)) (C : ℝ),
        P' * P = 1 ∧ ∀ o,
          reduced_basis_structure (E o) ((S o).kahler_span (E o) k) ((S o).norm B k)
            (c * ((discr (F o)).natAbs : ℝ) ^ c) (f o) (lam o) ∧
          (∀ a, f o a = ∑ i, gen_element_of_index_schanuel_main_existence o (P a i) • b o i) ∧ ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * max 1 (J o) := by
  obtain ⟨cf, hcf⟩ := existence_lattice_point_bound
  obtain ⟨c, hc⟩ : ∃ c, c = cf m d := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro Φ _ n D B k Ω F K _ _ _ _ J S E b C₀ hB hd hdisc h_good_regime hli h_deformation pred_trace
  classical
  have hL : ∀ o, 1 ≤ max 1 (J o) := fun o => le_max_left _ _
  obtain ⟨C₁, h_c1_nonneg, hC₁⟩ := inverse_bounded (F := F) (H := J)
    (α := {t : Φ × (Fin m → Fin (n + 1)) × Fin (n * D + 1) // ∑ a, (t.2.1 a : ℕ) ≤ n})
    fun t => ⟨_, pred_trace t.1.1 (fun a => t.1.2.1 a) t.2 t.1.2.2⟩
  have h_b_le_e : ∀ o a, b o a ∈ E o := fun o a => h_deformation o ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_trace_eq_rank : ∀ o c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
      ht ((((S o).frame c₀).trace_polynomial (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ≤
        C₁ * max 1 (J o) := by
    intro o c₀ γ hγ i
    by_cases hi : i ≤ n * D
    · have hγ' : ∀ a, γ a < n + 1 := fun a => Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ)
      exact hC₁ ⟨(c₀, fun a => ⟨γ a, hγ' a⟩, ⟨i, Nat.lt_succ_of_le hi⟩), hγ⟩ o
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, height_zero_height_bound_algebraic_independence]
      · exact mul_nonneg h_c1_nonneg (zero_le_one.trans (hL o))
      · have h1 := (Frame.valuation_fintype_prod_pow (fun a => (h_good_regime o).isBounded c₀ _ (h_b_le_e o a)) γ).poly_degree_bound_Frame
        have h2 : (∑ a, γ a) * D ≤ n * D := Nat.mul_le_mul_right D hγ
        omega
  obtain ⟨C, valuation_compat_4, hCs⟩ := frame_indexing_data.exists_log_bounded_natural Φ m n D B d hB
  have key : ∀ o, ∃ (f : Fin m → K o) (lam : Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (F o)),
      reduced_basis_structure (E o) ((S o).kahler_span (E o) k) ((S o).norm B k) (c * ((discr (F o)).natAbs : ℝ) ^ c) f lam ∧
      (∀ a, f a = ∑ i, P a i • b o i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      (∀ a i, ht (P' a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (2 * (C * (C₁ + 1)) + 2 * (Real.log c + c * C₀)) * max 1 (J o) := by
    intro o
    obtain ⟨M, hM, theta_series_eq⟩ := hCs (F o) (K o) (S o) (E o) k (b o) (C₁ * max 1 (J o)) (hd o)
      (mul_nonneg h_c1_nonneg (zero_le_one.trans (hL o))) (h_good_regime o) (hli o) (h_deformation o) (h_trace_eq_rank o)
    obtain ⟨f, lam, hf⟩ := hcf (F o) (K o) m M (E o) _ _ (b o) theta_series_eq (fun v s t => frame_indexing_data.val_norm_add_le_max s t)
      (fun v a s => frame_indexing_data.norm_is_multiplicative_on_scalars a s)
    rw [hd o, ← hc] at hf
    obtain ⟨P, P', hP, hPP', h_nonvanishing_17, h_wronskian_deriv⟩ := theta_series_eq.exists_admissible_extension hf
    obtain ⟨N₀, hN₀, h_n0, -⟩ := hf.index
    have h_q_plus_one_bound : (1 : ℝ) ≤ c * ((discr (F o)).natAbs : ℝ) ^ c := le_trans (by exact_mod_cast hN₀) h_n0
    have hc0 : c ≠ 0 := by
      rintro h
      rw [h] at h_q_plus_one_bound
      norm_num at h_q_plus_one_bound
    have discr_nonzero : ((discr (F o)).natAbs : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero (F o))
    have h_log_eq : Real.log (c * ((discr (F o)).natAbs : ℝ) ^ c) ≤ (Real.log c + c * C₀) * max 1 (J o) := by
      rw [Real.log_mul (by exact_mod_cast hc0) (pow_ne_zero _ discr_nonzero), Real.log_pow]
      have h1 := le_mul_of_one_le_right (Real.log_natCast_nonneg c) (hL o)
      have h2 := mul_le_mul_of_nonneg_left (hdisc o) (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
      linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast theta_series_eq.pos
    have h_log_nonneg_4 : Real.log M ≤ C * (C₁ + 1) * max 1 (J o) :=
      hM.trans (by nlinarith [mul_le_mul_of_nonneg_left (hL o) valuation_compat_4])
    have h_log_height_nonneg_2 := Real.log_nonneg h_q_plus_one_bound
    have omega1_relation := Real.log_nonneg hM1
    refine ⟨f, lam, P, P', hf, hP, hPP', fun a i => (h_nonvanishing_17 a i).trans (by linarith),
      fun a i => (h_wronskian_deriv a i).trans (by linarith), fun a => ?_⟩
    have hlo := theta_series_eq.lam_lower_bound_by_inverse_M_squared hf a
    have hhi := theta_series_eq.cost_and_regularization_bounds hf a
    have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := Real.log_le_log (by positivity) hlo
      rw [Real.log_inv, Real.log_pow] at this
      push_cast at this
      linarith
    · have := Real.log_le_log hpos hhi
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
  choose f lam P P' hf hfP hPP' h_nonvanishing_17 h_wronskian_deriv is_homogeneous_2 using key
  refine ⟨f, lam, Matrix.of fun a i => ⟨fun o => P o a i, mem_R_iff_zero.mpr ⟨_, fun o => h_nonvanishing_17 o a i⟩⟩,
    Matrix.of fun a i => ⟨fun o => P' o a i, mem_R_iff_zero.mpr ⟨_, fun o => h_wronskian_deriv o a i⟩⟩, _, ?_,
    fun o => ⟨hf o, hfP o, is_homogeneous_2 o⟩⟩
  ext a i o
  have h := congrFun (congrFun (hPP' o) a) i
  rw [Matrix.mul_apply] at h
  change gen_element_of_index_schanuel_main_existence o _ = gen_element_of_index_schanuel_main_existence o _
  rw [Matrix.mul_apply, map_sum]
  simpa [Matrix.one_apply, apply_ite (gen_element_of_index_schanuel_main_existence o)] using h

open bounded_subring_linear_recurrence_and_polynomial_bounds in
theorem Frame.frame_coefficient_membership {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ}
    (η : ∀ o, Frame (F o) (K o)) {n : ℕ} (hn : ∀ o, (η o).frame_degree = n) {u : ∀ o, K o}
    (hu : ∀ o, (η o).is_integral_over_adjoin (u o))
    (h : ∀ j, j < n → ∀ i, (fun o => ((η o).trace_polynomial (u o ^ (j + 1))).coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F J) (i j : ℕ) :
    (fun o => (((η o).charpoly_monomial_sum (u o)).coeff j).coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F J := by
  classical
  set S := bounded_subring_linear_recurrence_and_polynomial_bounds F J
  have hr : ∀ r : ℕ, 0 < r → (fun o => -((r : F o))⁻¹) ∈ S := fun r _ =>
    neg_mem (inverse_in_R (nat_log_bounded (fun _ => r) (Real.log r) fun o =>
      le_mul_of_one_le_right (Real.log_natCast_nonneg r) (le_max_left _ _)))
  have key : ∀ r, r ≤ n → ∀ i, (fun o => (((η o).charpoly_monomial_sum (u o)).coeff (n - r)).coeff i) ∈ S := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn i
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : ∀ o, ((η o).charpoly_monomial_sum (u o)).coeff (n - 0) = 1 := fun o => by
        rw [Nat.sub_zero, ← hn o, ← (η o).natDegree_eq_2 (u o)]
        exact ((η o).char_poly_monic_Frame (u o)).leadingCoeff
      simp only [h1, Polynomial.coeff_one]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact S.one_mem
      · simp only [hi, ↓reduceIte]
        exact S.zero_mem
    have hc : ∀ o, ((η o).charpoly_monomial_sum (u o)).coeff (n - r) = Polynomial.C (-((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ((η o).charpoly_monomial_sum (u o)).coeff (n - k) * (η o).trace_polynomial (u o ^ (r - k)) := fun o => by
      have e := (hu o).char_poly_partial_sum_identity (j := r) (by rw [hn o]; exact hrn)
      rw [hn o] at e
      rw [e, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_neg, ← Polynomial.C_mul]
      have : (r : F o) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
      field_simp
      simp
    have : (fun o => (((η o).charpoly_monomial_sum (u o)).coeff (n - r)).coeff i) = (fun o => -((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
          (fun o => (((η o).charpoly_monomial_sum (u o)).coeff (n - k)).coeff x.1) *
            (fun o => ((η o).trace_polynomial (u o ^ (r - k - 1 + 1))).coeff x.2) := by
      funext o
      rw [hc o, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Pi.mul_apply, Finset.sum_apply, Polynomial.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]
    rw [this]
    refine mul_mem (hr r hr0) (sum_mem fun k hk => sum_mem fun x _ => mul_mem ?_ ?_)
    · exact ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega) x.1
    · exact h _ (by have := Finset.mem_range.mp hk; omega) x.2
  by_cases hj : j ≤ n
  · simpa [Nat.sub_sub_self hj] using key (n - j) (Nat.sub_le n j) i
  · have h0 : ∀ o, ((η o).charpoly_monomial_sum (u o)).coeff j = 0 := fun o =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(η o).natDegree_eq_2, hn o]; omega)
    simp only [h0, Polynomial.coeff_zero]
    exact S.zero_mem

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
