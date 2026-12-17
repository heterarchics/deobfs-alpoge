module
public import Proofs.bounded_poly_mobius_data
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open Polynomial NumberField Height Module

theorem root_norm_bound_algebraic_height_bounds_5 {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K) {z : K}
    (h : z ^ n + ∑ k : Fin n, c k * z ^ (k : ℕ) = 0) : ‖z‖ ≤ max 1 (∑ k : Fin n, ‖c k‖) := by
  by_contra hlt
  push_neg at hlt
  have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hS : ∑ k : Fin n, ‖c k‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  cases n with
  | zero => simp at h
  | succ m =>
    have heq : z ^ (m + 1) = -∑ k : Fin (m + 1), c k * z ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
    have hle : ‖z‖ ^ (m + 1) ≤ (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖∑ k : Fin (m + 1), c k * z ^ (k : ℕ)‖ := by rw [← norm_pow, heq, norm_neg]
        _ ≤ ∑ k : Fin (m + 1), ‖c k * z ^ (k : ℕ)‖ := norm_sum_le _ _
        _ = ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ (k : ℕ) := by simp [norm_mul, norm_pow]
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ m := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp k.isLt))
              (norm_nonneg _)
        _ = (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by rw [Finset.sum_mul]
    have hpos : 0 < ‖z‖ ^ m := pow_pos (lt_trans zero_lt_one h1) _
    have hlt' : (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m < ‖z‖ ^ (m + 1) := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hS hpos
    linarith

theorem monic_poly_eval_expansion_algebraic_height_bounds_5 {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic) {n : ℕ}
    (hn : p.natDegree = n) (x : R) : p.eval x = x ^ n + ∑ k : Fin n, p.coeff k * x ^ (k : ℕ) := by
  subst hn
  conv_lhs => rw [hp.as_sum]
  simp [eval_finset_sum, Finset.sum_range]

theorem constant_coeff_bounded_by_height {σ : Type} (P : MvPolynomial σ ℤ) :
    (MvPolynomial.constantCoeff P).natAbs ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  rw [MvPolynomial.constantCoeff_eq]
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  by_cases h : P.coeff 0 = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

theorem constant_coeff_aeval_empty (f : Fin 0 → ℚ) :
    (algebraMap ℤ ℚ).comp MvPolynomial.constantCoeff = (MvPolynomial.aeval f).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => i.elim0)
  simp

theorem int_abs_le_real_bound {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : |(z : ℝ)| ≤ N := by
  have h' : |z| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast h'

theorem aeval_charpoly_lmul_eq_zero_algebraic_height_bounds_5 {F : Type} [Field F] [NumberField F] (x : F) :
    aeval x (Algebra.lmul ℚ F x).charpoly = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul ℚ F x)
  rw [aeval_algHom_apply] at h
  have h1 := LinearMap.congr_fun h 1
  simpa using h1

theorem logHeight_bound_by_infinite_places {F : Type} [Field F] [NumberField F] {y : F} (hy : IsIntegral ℤ y)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ v : InfinitePlace F, v y ≤ R) :
    logHeight₁ y ≤ finrank ℚ F * Real.log R := by
  have h2 : ∀ w : FinitePlace F, max (w y) 1 = 1 := fun w => by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one F w.maximalIdeal ⟨y, hy⟩
  have hm : mulHeight₁ y ≤ R ^ finrank ℚ F := by
    rw [NumberField.mulHeight₁_eq]
    simp only [h2, finprod_one, mul_one]
    calc ∏ v : InfinitePlace F, max (v y) 1 ^ v.mult ≤ ∏ v : InfinitePlace F, R ^ v.mult := by
          gcongr with v _
          exact max_le (h v) hR
      _ = R ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ y = Real.log (mulHeight₁ y) := rfl
    _ ≤ Real.log (R ^ finrank ℚ F) := Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ y)) hm
    _ = finrank ℚ F * Real.log R := Real.log_pow _ _

def b_times_b_plus_six_plus_one (b : ℕ) : ℕ := b * (b + 6) + 1

theorem height_log_bound_from_set (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (hd : finrank ℚ F = d) (hX : 2 ≤ X) (hb : d ≤ b) (S : galois_descent_data_galois_descent_heights X b 0 d (charpoly_coefficient_map d x₀)) :
    diophantine_approximation_height_bounds.ht x₀ < (b_times_b_plus_six_plus_one b : ℝ) * Real.log X := by
  classical
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  set E : ℝ := (X : ℝ) ^ b with h_e_def_2
  have fourier_parity : 1 ≤ E := one_le_pow₀ hX1
  have h_e_eq_zero : 0 ≤ E := zero_le_one.trans fourier_parity
  have hXE : ∀ {z : ℤ}, z.natAbs ≤ X ^ b → |(z : ℝ)| ≤ E := fun h => by
    rw [h_e_def_2]; exact_mod_cast int_abs_le_real_bound h
  have h_b_le_e : (b : ℝ) ≤ E := by
    rw [h_e_def_2]; exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b))
  have d_le_e : (d : ℝ) ≤ E := (Nat.cast_le.mpr hb).trans h_b_le_e
  have hm : ∀ i : Fin d, ∃ m : ℤ,
      (S.scale : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * charpoly_coefficient_map d x₀ l = m ∧ |(m : ℝ)| ≤ E * E := by
    intro i
    obtain ⟨h_nat_degree_bound_3, ⟨total_coeff_degree, h_j_bound_5⟩, bounded_integral_power_and_root⟩ := S.monic_height_bound i
    rw [← constant_coeff_aeval_empty, ← eval₂_map, ← aeval_def] at bounded_integral_power_and_root
    have hpmon : ((S.eqn i).map MvPolynomial.constantCoeff).Monic := h_nat_degree_bound_3.map _
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hpmon bounded_integral_power_and_root
    refine ⟨m, by rw [← hm]; simp, ?_⟩
    have h_aeval_zero_23 := bounded_integral_power_and_root
    rw [← hm, aeval_def, ← eval_map,
      monic_poly_eval_expansion_algebraic_height_bounds_5 (hpmon.map (algebraMap ℤ ℚ)) rfl] at h_aeval_zero_23
    set n := (((S.eqn i).map MvPolynomial.constantCoeff).map (algebraMap ℤ ℚ)).natDegree with hn
    have hnb : n ≤ b := by
      rw [hn, hpmon.natDegree_map, h_nat_degree_bound_3.natDegree_map]; exact total_coeff_degree
    have hR : (m : ℝ) ^ n + ∑ k : Fin n,
        ((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ) * (m : ℝ) ^ (k : ℕ) = 0 := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) h_aeval_zero_23
      simpa [coeff_map] using h
    have hc := root_norm_bound_algebraic_height_bounds_5 _ hR
    simp only [Real.norm_eq_abs] at hc
    have hsum : ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)| ≤ E * E := by
      calc ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)|
          ≤ ∑ _k : Fin n, E :=
            Finset.sum_le_sum fun k _ => hXE ((constant_coeff_bounded_by_height _).trans (h_j_bound_5 k).2)
        _ = n * E := by simp
        _ ≤ E * E := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hnb).trans h_b_le_e) h_e_eq_zero
    exact hc.trans (max_le (one_le_mul_of_one_le_of_one_le fourier_parity fourier_parity) hsum)
  choose m integrality_iff_real_cast hmb using hm
  have hr_applied := S.inv.2.1
  set c : Fin d → ℤ := fun l => ∑ i, S.right l (.inr i) * m i with h_c_def_4
  have hc : ∀ l, (S.scale : ℚ) * charpoly_coefficient_map d x₀ l = (c l : ℚ) := by
    intro l
    have e : ∀ l', ((S.right * S.left) l l' : ℚ) = if l = l' then 1 else 0 := by
      intro l'; rw [hr_applied, Matrix.one_apply]; split_ifs <;> simp
    have h1 : charpoly_coefficient_map d x₀ l =
        ∑ j, (S.right l j : ℚ) * ∑ l', (S.left j l' : ℚ) * charpoly_coefficient_map d x₀ l' := by
      calc charpoly_coefficient_map d x₀ l = ∑ l', (if l = l' then (1 : ℚ) else 0) * charpoly_coefficient_map d x₀ l' := by simp
        _ = ∑ l', ((S.right * S.left) l l' : ℚ) * charpoly_coefficient_map d x₀ l' := by simp only [e]
        _ = _ := by
          simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum,
            mul_assoc]
          exact Finset.sum_comm
    rw [h1, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, h_c_def_4, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integrality_iff_real_cast i]
    ring
  have hcb : ∀ l, |(c l : ℝ)| ≤ E * (E * (E * E)) := by
    intro l
    calc |(c l : ℝ)| = |∑ i, (S.right l (.inr i) : ℝ) * (m i : ℝ)| := by simp [h_c_def_4]
      _ ≤ ∑ i, |(S.right l (.inr i) : ℝ) * (m i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, E * (E * E) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hXE (S.inv.2.2.2 l (.inr i))) (hmb i) (abs_nonneg _) h_e_eq_zero
      _ = d * (E * (E * E)) := by simp
      _ ≤ E * (E * (E * E)) := mul_le_mul_of_nonneg_right d_le_e (by positivity)
  have charpoly_monic_2 : (Algebra.lmul ℚ F x₀).charpoly.Monic := LinearMap.charpoly_monic _
  have h_witness_152 : x₀ ^ d + ∑ k : Fin d, algebraMap ℚ F (charpoly_coefficient_map d x₀ k) * x₀ ^ (k : ℕ) = 0 := by
    have h0 := aeval_charpoly_lmul_eq_zero_algebraic_height_bounds_5 x₀
    rw [aeval_def, ← eval_map, monic_poly_eval_expansion_algebraic_height_bounds_5 (charpoly_monic_2.map (algebraMap ℚ F))
      (by rw [charpoly_monic_2.natDegree_map, LinearMap.charpoly_natDegree, hd])] at h0
    simpa [coeff_map, charpoly_coefficient_map] using h0
  have hg0 : (S.scale : F) ≠ 0 := Int.cast_ne_zero.mpr S.scale_nonzero_bound.1
  set c' : Fin d → ℤ := fun i => S.scale ^ (d - 1 - (i : ℕ)) * c i with h_def_c
  have hcF : ∀ l, (c l : F) = (S.scale : F) * algebraMap ℚ F (charpoly_coefficient_map d x₀ l) := by
    intro l
    rw [← map_intCast (algebraMap ℚ F), ← hc l, map_mul, map_intCast]
  have hz : ((S.scale : F) * x₀) ^ d + ∑ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) = 0 := by
    have key : ∀ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) =
        (S.scale : F) ^ d * (algebraMap ℚ F (charpoly_coefficient_map d x₀ i) * x₀ ^ (i : ℕ)) := by
      intro i
      have hi : d - 1 - (i : ℕ) + 1 + (i : ℕ) = d := by have := i.isLt; omega
      calc (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ)
          = (S.scale : F) ^ (d - 1 - (i : ℕ) + 1 + (i : ℕ)) *
              (algebraMap ℚ F (charpoly_coefficient_map d x₀ i) * x₀ ^ (i : ℕ)) := by
            simp only [h_def_c, Int.cast_mul, Int.cast_pow, hcF]
            ring
        _ = _ := by rw [hi]
    rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, mul_pow, ← mul_add, h_witness_152, mul_zero]
  have hzint : IsIntegral ℤ ((S.scale : F) * x₀) := by
    refine ⟨Polynomial.X ^ d + ∑ i : Fin d, C (c' i) * Polynomial.X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    simp only [eval₂_add, eval₂_X_pow, eval₂_finset_sum, eval₂_mul, eval₂_C]
    simpa using hz
  set B : ℝ := E * (E ^ b * (E * (E * (E * E)))) with b_def
  have hB1 : 1 ≤ B := by
    rw [b_def]
    exact one_le_mul_of_one_le_of_one_le fourier_parity (one_le_mul_of_one_le_of_one_le (one_le_pow₀ fourier_parity)
      (one_le_mul_of_one_le_of_one_le fourier_parity (one_le_mul_of_one_le_of_one_le fourier_parity
        (one_le_mul_of_one_le_of_one_le fourier_parity fourier_parity))))
  have c_norm_bound : ∀ i, ‖((c' i : ℤ) : ℂ)‖ ≤ E ^ b * (E * (E * (E * E))) := by
    intro i
    rw [Complex.norm_intCast]
    simp only [h_def_c, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    refine mul_le_mul ?_ (hcb i) (abs_nonneg _) (pow_nonneg h_e_eq_zero _)
    calc |(S.scale : ℝ)| ^ (d - 1 - (i : ℕ)) ≤ E ^ (d - 1 - (i : ℕ)) :=
          pow_le_pow_left₀ (abs_nonneg _) (hXE S.scale_nonzero_bound.2) _
      _ ≤ E ^ b := pow_le_pow_right₀ fourier_parity (by omega)
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v : InfinitePlace F, v ((S.scale : F) * x₀) ≤ B := by
    intro v
    rw [← v.norm_embedding_eq]
    have bounded_integral_power_and_root : (v.embedding ((S.scale : F) * x₀)) ^ d +
        ∑ i : Fin d, ((c' i : ℤ) : ℂ) * (v.embedding ((S.scale : F) * x₀)) ^ (i : ℕ) = 0 := by
      have h := congrArg v.embedding hz
      simpa using h
    refine (root_norm_bound_algebraic_height_bounds_5 _ bounded_integral_power_and_root).trans (max_le hB1 ?_)
    calc ∑ i : Fin d, ‖((c' i : ℤ) : ℂ)‖ ≤ ∑ _i : Fin d, E ^ b * (E * (E * (E * E))) :=
          Finset.sum_le_sum fun i _ => c_norm_bound i
      _ = d * (E ^ b * (E * (E * (E * E)))) := by simp
      _ ≤ B := by rw [b_def]; exact mul_le_mul_of_nonneg_right d_le_e (by positivity)
  have coeff_eval_eq : ∀ v : InfinitePlace F, v (S.scale : F) ≤ E := by
    intro v
    rw [← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    exact hXE S.scale_nonzero_bound.2
  have hgint : IsIntegral ℤ (S.scale : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F S.scale))
  have h_diff_3 := logHeight_bound_by_infinite_places hzint hB1 evaluation_degree_bound_weighted_homogeneity_evaluation_integral
  have h_log_height_bound_18 := logHeight_bound_by_infinite_places hgint fourier_parity coeff_eval_eq
  rw [hd] at h_diff_3 h_log_height_bound_18
  have hx : x₀ = ((S.scale : F) * x₀) * (S.scale : F)⁻¹ := by field_simp
  have hhx : logHeight₁ x₀ ≤ d * (Real.log B + Real.log E) := by
    calc logHeight₁ x₀ = logHeight₁ (((S.scale : F) * x₀) * (S.scale : F)⁻¹) := by rw [← hx]
      _ ≤ logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F)⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F) := by rw [logHeight₁_inv]
      _ ≤ d * Real.log B + d * Real.log E := add_le_add h_diff_3 h_log_height_bound_18
      _ = d * (Real.log B + Real.log E) := by ring
  have finrank_pos_3 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h_log_x_ge_one : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have log_e_eq_bx : Real.log E = b * Real.log X := by rw [h_e_def_2, Real.log_pow]
  have log_b_nonneg : Real.log B = (b + 5) * Real.log E := by
    have h_sup_le_sup : B = E ^ (b + 5) := by rw [b_def]; ring
    rw [h_sup_le_sup, Real.log_pow]; push_cast; ring
  have h_approx_bound_16 : diophantine_approximation_height_bounds.ht x₀ ≤ Real.log B + Real.log E := by
    unfold diophantine_approximation_height_bounds.ht
    rw [hd, div_le_iff₀ finrank_pos_3]
    linarith
  have hfin : Real.log B + Real.log E = (b * (b + 6) : ℝ) * Real.log X := by
    rw [log_b_nonneg, log_e_eq_bx]; ring
  unfold b_times_b_plus_six_plus_one
  push_cast
  linarith

theorem minimal_growth_implies_height_bound : minimal_growth_property height_bound_property_algebraic_height_bounds_5_2 := by
  refine ⟨b_times_b_plus_six_plus_one, fun G _ hG X b d F _ _ x₀ hd hX hb S => ?_⟩
  refine (height_log_bound_from_set X b d F x₀ hd hX hb S).trans_le ?_
  have nonvanishing_log_representation : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) nonvanishing_log_representation

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
