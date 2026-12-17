import Proofs.mobius_branch_data
import Mathlib.RingTheory.Polynomial.RationalRoot

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open Polynomial NumberField Height Module

private theorem root_norm_bound_number_field_height_closure {K : Type*} [NormedField K] {n : ℕ}
    (c : Fin n → K) {z : K} (h : z ^ n + ∑ k : Fin n, c k * z ^ (k : ℕ) = 0) :
    ‖z‖ ≤ max 1 (∑ k : Fin n, ‖c k‖) := by
  by_contra! hlt
  have h1 : 1 < ‖z‖ := (le_max_left _ _).trans_lt hlt
  have hS : ∑ k : Fin n, ‖c k‖ < ‖z‖ := (le_max_right _ _).trans_lt hlt
  cases n with
  | zero => simp at h
  | succ m =>
    have hle : ‖z‖ ^ (m + 1) ≤ (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖∑ k : Fin (m + 1), c k * z ^ (k : ℕ)‖ := by
            rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg]
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ (k : ℕ) := by
            simpa only [norm_mul, norm_pow] using
              norm_sum_le Finset.univ fun k : Fin (m + 1) ↦ c k * z ^ (k : ℕ)
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ m := by
            gcongr with k
            exacts [h1.le, Nat.lt_succ_iff.mp k.isLt]
        _ = (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by rw [Finset.sum_mul]
    have := mul_lt_mul_of_pos_right hS (pow_pos (zero_lt_one.trans h1) m)
    rw [← pow_succ'] at this
    linarith

private theorem monic_poly_eval_decomposition {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic)
    {n : ℕ} (hn : p.natDegree = n) (x : R) :
    p.eval x = x ^ n + ∑ k : Fin n, p.coeff k * x ^ (k : ℕ) := by
  subst hn
  conv_lhs => rw [hp.as_sum]
  simp [eval_finsetSum, Finset.sum_range]

private theorem constant_coeff_natAbs_le_height {σ : Type} (P : MvPolynomial σ ℤ) :
    (MvPolynomial.constantCoeff P).natAbs ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  rw [MvPolynomial.constantCoeff_eq, mv_polynomial_l1_norm_polynomial_l1_norm_height]
  by_cases h : P.coeff 0 = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun a ↦ (P.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

private theorem constant_coeff_eq_aeval_empty (f : Fin 0 → ℚ) :
    (algebraMap ℤ ℚ).comp MvPolynomial.constantCoeff = (MvPolynomial.aeval f).toRingHom :=
  MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ i.elim0)

private theorem int_natAbs_le_implies_real_bound {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) :
    |(z : ℝ)| ≤ N := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

private theorem aeval_charpoly_lmul_eq_zero_number_field_height_closure {F : Type} [Field F] [NumberField F] (x : F) :
    aeval x (Algebra.lmul ℚ F x).charpoly = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul ℚ F x)
  rw [aeval_algHom_apply] at h
  simpa using LinearMap.congr_fun h 1

private theorem log_height_bound_by_infinite_places_number_field_height_closure {F : Type} [Field F] [NumberField F] {y : F}
    (hy : IsIntegral ℤ y) {R : ℝ} (hR : 1 ≤ R) (h : ∀ v : InfinitePlace F, v y ≤ R) :
    logHeight₁ y ≤ finrank ℚ F * Real.log R := by
  have hfin : ∀ w : FinitePlace F, max (w y) 1 = 1 := fun w ↦ by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one F w.maximalIdeal ⟨y, hy⟩
  have hm : mulHeight₁ y ≤ R ^ finrank ℚ F := by
    rw [NumberField.mulHeight₁_eq]
    simp only [hfin, finprod_one, mul_one]
    calc ∏ v : InfinitePlace F, max (v y) 1 ^ v.mult ≤ ∏ v : InfinitePlace F, R ^ v.mult := by
          gcongr with v _
          exact max_le (h v) hR
      _ = R ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ y = Real.log (mulHeight₁ y) := rfl
    _ ≤ Real.log (R ^ finrank ℚ F) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ y)) hm
    _ = finrank ℚ F * Real.log R := Real.log_pow _ _

def b_times_b_plus_six_plus_one (b : ℕ) : ℕ := b * (b + 6) + 1

theorem height_log_bound_number_field_height_closure (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (hd : finrank ℚ F = d) (hX : 2 ≤ X) (hb : d ≤ b) (S : galois_descent_data_galois_descent_heights X b 0 d (charpoly_coefficient_map d x₀)) :
    diophantine_approximation_height_bounds.ht x₀ < (b_times_b_plus_six_plus_one b : ℝ) * Real.log X := by
  classical
  set a := charpoly_coefficient_map d x₀ with ha
  set g := S.scale
  set E : ℝ := (X : ℝ) ^ b with h_e_def_2
  have fourier_parity : 1 ≤ E := one_le_pow₀ (by exact_mod_cast (show 1 ≤ X by omega))
  have h_e_eq_zero : 0 ≤ E := zero_le_one.trans fourier_parity
  have hXE : ∀ {z : ℤ}, z.natAbs ≤ X ^ b → |(z : ℝ)| ≤ E := fun h ↦ by
    rw [h_e_def_2]; exact_mod_cast int_natAbs_le_implies_real_bound h
  have h_b_le_e : (b : ℝ) ≤ E := by
    rw [h_e_def_2]; exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have d_le_e : (d : ℝ) ≤ E := (Nat.cast_le.mpr hb).trans h_b_le_e
  have h_pow_le_pow_5 : ∀ n, (d : ℝ) * E ^ n ≤ E ^ (n + 1) := fun n ↦ by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right d_le_e (by positivity)
  have hm : ∀ i : Fin d, ∃ m : ℤ,
      (g : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l = m ∧ |(m : ℝ)| ≤ E ^ 2 := by
    intro i
    obtain ⟨h_nat_degree_bound, ⟨total_coeff_degree, h_j_bound_2⟩, bounded_integral_power_and_root⟩ := S.monic_height_bound i
    rw [← constant_coeff_eq_aeval_empty, ← eval₂_map, ← aeval_def] at bounded_integral_power_and_root
    have hpmon : ((S.eqn i).map MvPolynomial.constantCoeff).Monic := h_nat_degree_bound.map _
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hpmon bounded_integral_power_and_root
    refine ⟨m, by rw [← hm]; simp, ?_⟩
    rw [← hm, aeval_def, ← eval_map,
      monic_poly_eval_decomposition (hpmon.map (algebraMap ℤ ℚ)) rfl] at bounded_integral_power_and_root
    set n := (((S.eqn i).map MvPolynomial.constantCoeff).map (algebraMap ℤ ℚ)).natDegree with hn
    have hnb : n ≤ b := by rw [hn, hpmon.natDegree_map, h_nat_degree_bound.natDegree_map]; exact total_coeff_degree
    have hR : (m : ℝ) ^ n + ∑ k : Fin n,
        ((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ) * (m : ℝ) ^ (k : ℕ) = 0 := by
      simpa [coeff_map] using congrArg (fun r : ℚ ↦ (r : ℝ)) bounded_integral_power_and_root
    refine (root_norm_bound_number_field_height_closure _ hR).trans (max_le (one_le_pow₀ fourier_parity) ?_)
    calc ∑ k : Fin n, ‖((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)‖
        ≤ ∑ _k : Fin n, E := Finset.sum_le_sum fun k _ ↦
          hXE ((constant_coeff_natAbs_le_height _).trans (h_j_bound_2 k).2)
      _ = n * E := by simp
      _ ≤ E ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hnb).trans h_b_le_e) h_e_eq_zero
  choose m integrality_iff_real_cast hmb using hm
  set c : Fin d → ℤ := fun l ↦ ∑ i, S.right l (.inr i) * m i with h_c_def_4
  have hc : ∀ l, (g : ℚ) * a l = c l := by
    intro l
    have e : ∀ l', ((S.right * S.left) l l' : ℚ) = if l = l' then 1 else 0 := by
      intro l'; rw [S.inv.2.1, Matrix.one_apply]; split_ifs <;> simp
    have h1 : a l = ∑ j, (S.right l j : ℚ) * ∑ l', (S.left j l' : ℚ) * a l' := by
      calc a l = ∑ l', (if l = l' then (1 : ℚ) else 0) * a l' := by simp
        _ = ∑ l', ((S.right * S.left) l l' : ℚ) * a l' := by simp only [e]
        _ = _ := by
          simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
            Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    rw [h1, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, h_c_def_4, Int.cast_sum,
      Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integrality_iff_real_cast i]
    ring
  have hcb : ∀ l, |(c l : ℝ)| ≤ E ^ 4 := by
    intro l
    calc |(c l : ℝ)| = |∑ i, (S.right l (.inr i) : ℝ) * (m i : ℝ)| := by simp [h_c_def_4]
      _ ≤ ∑ i, |(S.right l (.inr i) : ℝ) * (m i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, E * E ^ 2 := by
          gcongr with i
          rw [abs_mul]
          exact mul_le_mul (hXE (S.inv.2.2.2 l (.inr i))) (hmb i) (abs_nonneg _) h_e_eq_zero
      _ = d * E ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ E ^ 4 := h_pow_le_pow_5 3
  have hχ : x₀ ^ d + ∑ k : Fin d, algebraMap ℚ F (a k) * x₀ ^ (k : ℕ) = 0 := by
    have h_nat_degree_bound := LinearMap.charpoly_monic (Algebra.lmul ℚ F x₀)
    have h0 := aeval_charpoly_lmul_eq_zero_number_field_height_closure x₀
    rw [aeval_def, ← eval_map, monic_poly_eval_decomposition (h_nat_degree_bound.map (algebraMap ℚ F))
      (by rw [h_nat_degree_bound.natDegree_map, LinearMap.charpoly_natDegree, hd])] at h0
    simpa [coeff_map, ha, charpoly_coefficient_map] using h0
  have hg0 : (g : F) ≠ 0 := Int.cast_ne_zero.mpr S.scale_nonzero_bound.1
  set c' : Fin d → ℤ := fun i ↦ g ^ (d - 1 - (i : ℕ)) * c i with h_def_c
  have hz : ((g : F) * x₀) ^ d + ∑ i : Fin d, (c' i : F) * ((g : F) * x₀) ^ (i : ℕ) = 0 := by
    have key : ∀ i : Fin d, (c' i : F) * ((g : F) * x₀) ^ (i : ℕ) =
        (g : F) ^ d * (algebraMap ℚ F (a i) * x₀ ^ (i : ℕ)) := by
      intro i
      have hcF : (c i : F) = g * algebraMap ℚ F (a i) := by
        rw [← map_intCast (algebraMap ℚ F), ← hc i, map_mul, map_intCast]
      have hi : d - 1 - (i : ℕ) + 1 + (i : ℕ) = d := by have := i.isLt; omega
      calc (c' i : F) * ((g : F) * x₀) ^ (i : ℕ)
          = (g : F) ^ (d - 1 - (i : ℕ) + 1 + (i : ℕ)) *
              (algebraMap ℚ F (a i) * x₀ ^ (i : ℕ)) := by
            simp only [h_def_c, Int.cast_mul, Int.cast_pow, hcF]
            ring
        _ = _ := by rw [hi]
    rw [Finset.sum_congr rfl fun i _ ↦ key i, ← Finset.mul_sum, mul_pow, ← mul_add, hχ,
      mul_zero]
  have hzint : IsIntegral ℤ ((g : F) * x₀) := by
    refine ⟨Polynomial.X ^ d + ∑ i : Fin d, C (c' i) * Polynomial.X ^ (i : ℕ),
      monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    simpa using hz
  have c_norm_bound : ∀ i, ‖((c' i : ℤ) : ℂ)‖ ≤ E ^ (b + 4) := by
    intro i
    rw [Complex.norm_intCast, pow_add]
    simp only [h_def_c, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    refine mul_le_mul ?_ (hcb i) (abs_nonneg _) (pow_nonneg h_e_eq_zero _)
    calc |(g : ℝ)| ^ (d - 1 - (i : ℕ)) ≤ E ^ (d - 1 - (i : ℕ)) :=
          pow_le_pow_left₀ (abs_nonneg _) (hXE S.scale_nonzero_bound.2) _
      _ ≤ E ^ b := pow_le_pow_right₀ fourier_parity (by omega)
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v : InfinitePlace F, v ((g : F) * x₀) ≤ E ^ (b + 5) := by
    intro v
    rw [← v.norm_embedding_eq]
    have bounded_integral_power_and_root : (v.embedding ((g : F) * x₀)) ^ d +
        ∑ i : Fin d, ((c' i : ℤ) : ℂ) * (v.embedding ((g : F) * x₀)) ^ (i : ℕ) = 0 := by
      simpa using congrArg v.embedding hz
    refine (root_norm_bound_number_field_height_closure _ bounded_integral_power_and_root).trans (max_le (one_le_pow₀ fourier_parity) ?_)
    calc ∑ i : Fin d, ‖((c' i : ℤ) : ℂ)‖ ≤ ∑ _i : Fin d, E ^ (b + 4) :=
          Finset.sum_le_sum fun i _ ↦ c_norm_bound i
      _ = d * E ^ (b + 4) := by simp
      _ ≤ E ^ (b + 5) := h_pow_le_pow_5 _
  have coeff_eval_eq : ∀ v : InfinitePlace F, v (g : F) ≤ E := by
    intro v
    rw [← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    exact hXE S.scale_nonzero_bound.2
  have hgint : IsIntegral ℤ (g : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F g))
  have h_diff := log_height_bound_by_infinite_places_number_field_height_closure hzint (one_le_pow₀ fourier_parity) evaluation_degree_bound_weighted_homogeneity_evaluation_integral
  have h_log_height_bound_7 := log_height_bound_by_infinite_places_number_field_height_closure hgint fourier_parity coeff_eval_eq
  rw [hd, Real.log_pow] at h_diff
  rw [hd] at h_log_height_bound_7
  have hhx : logHeight₁ x₀ ≤ d * ((b + 6) * Real.log E) := by
    calc logHeight₁ x₀ = logHeight₁ ((g : F) * x₀ * (g : F)⁻¹) := by
          rw [mul_comm (g : F) x₀, mul_inv_cancel_right₀ hg0]
      _ ≤ logHeight₁ ((g : F) * x₀) + logHeight₁ (g : F) := by
          rw [← logHeight₁_inv (g : F)]; exact logHeight₁_mul_le _ _
      _ ≤ d * ((b + 5 : ℕ) * Real.log E) + d * Real.log E := add_le_add h_diff h_log_height_bound_7
      _ = d * ((b + 6) * Real.log E) := by push_cast; ring
  have finrank_pos_2 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h_log_x_ge_one : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h_approx_bound_7 : diophantine_approximation_height_bounds.ht x₀ ≤ (b + 6) * (b * Real.log X) := by
    rw [← Real.log_pow, ← h_e_def_2]
    unfold diophantine_approximation_height_bounds.ht
    rw [hd, div_le_iff₀ finrank_pos_2]
    linarith
  rw [b_times_b_plus_six_plus_one]
  push_cast
  linarith

theorem minimal_bound_exists : minimal_bound_exists_2 height_bound_trivial_case := by
  refine ⟨b_times_b_plus_six_plus_one, fun G _ hG X b d F _ _ x₀ hd hX hb S ↦ ?_⟩
  refine (height_log_bound_number_field_height_closure X b d F x₀ hd hX hb S).trans_le ?_
  have nonvanishing_log_representation : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) nonvanishing_log_representation

end multivariate_polynomial_homogeneous.number_field_height_closure
