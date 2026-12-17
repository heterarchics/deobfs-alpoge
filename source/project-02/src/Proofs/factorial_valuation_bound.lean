import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace nonarchimedean_valuation_bound_type_5

theorem w_condition_polynomial_root {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (c : ℕ → K) (y : K)
    (hc0 : c 0 = 1) (hc : ∀ j ≤ n, c j ∈ V)
    (h : ∑ j ∈ Finset.range (n + 1), c j * y ^ (n - j) = 0) : y ∈ V := by
  by_contra hy
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ V.zero_mem)
  have hinv : y⁻¹ ∈ V := (V.mem_or_inv_mem y).resolve_left hy
  rcases n with _ | n
  · simp [hc0] at h
  rw [Finset.sum_range_succ', hc0] at h
  simp only [Nat.sub_zero, one_mul] at h
  have key : y = -∑ j ∈ Finset.range (n + 1), c (j + 1) * y⁻¹ ^ j := by
    have house_pow_le_pow_house : y ^ n ≠ 0 := pow_ne_zero _ hy0
    apply mul_left_cancel₀ house_pow_le_pow_house
    have e1 : ∀ j ∈ Finset.range (n + 1), y ^ n * (c (j + 1) * y⁻¹ ^ j) =
        c (j + 1) * y ^ (n + 1 - (j + 1)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - (j + 1) = n - j by omega, pow_sub₀ _ hy0 hj', inv_pow]
      ring
    rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl e1, ← pow_succ]
    linear_combination h
  apply hy
  rw [key]
  refine V.neg_mem _ (V.sum_mem fun j hj => V.mul_mem _ _ (hc _ ?_) (V.pow_mem hinv _))
  have := Finset.mem_range.mp hj
  omega

theorem factorial_power_series_in_valuation_ring {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (a : K) (E T : ℕ → K)
    (ha : a ∈ V) (h_e_eq_zero : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) :
    ∀ j ≤ n, a ^ j * (j.factorial : K) * E j ∈ V := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases j with _ | j
  · simp [h_e_eq_zero, V.one_mem]
  have eq : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
      -∑ i ∈ Finset.range (j + 1), ((j.factorial / i.factorial : ℕ) : K) *
        (a ^ i * (i.factorial : K) * E i) * a ^ (j - i) * (a * T (j + 1 - i)) := by
    have h1 : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
        a ^ (j + 1) * (j.factorial : K) * (((j + 1 : ℕ) : K) * E (j + 1)) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, hrec, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hf : (j.factorial : K) = ((j.factorial / i.factorial : ℕ) : K) * (i.factorial : K) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')]
    have hp : a ^ (j + 1) = a ^ i * a ^ (j - i) * a := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hf, hp]; ring
  rw [eq]
  refine V.neg_mem _ (V.sum_mem fun i hi => ?_)
  have hi' : i < j + 1 := Finset.mem_range.mp hi
  refine V.mul_mem _ _ (V.mul_mem _ _ (V.mul_mem _ _ (natCast_mem V _) (ih i hi' (by omega)))
    (V.pow_mem ha _)) (hT _ (by omega) (by omega))

theorem factorial_times_root_in_valuation_ring {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (θ a : K) (E T : ℕ → K)
    (ha : a ∈ V) (h_e_eq_zero : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hsum : ∑ j ∈ Finset.range (n + 1), E j * θ ^ (n - j) = 0)
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) : (n.factorial : K) * a * θ ∈ V := by
  have hs := factorial_power_series_in_valuation_ring V n a E T ha h_e_eq_zero hrec hT
  refine w_condition_polynomial_root V n (fun j => E j * ((n.factorial : K) * a) ^ j) _ (by simp [h_e_eq_zero]) ?_ ?_
  · intro j hj
    have hd : j.factorial ∣ n.factorial ^ j := by
      rcases j with _ | j
      · simp
      · exact dvd_pow (Nat.factorial_dvd_factorial hj) (by omega)
    have : E j * ((n.factorial : K) * a) ^ j =
        (a ^ j * (j.factorial : K) * E j) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
      have hc : ((n.factorial ^ j : ℕ) : K) =
          (j.factorial : K) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      rw [mul_pow, ← Nat.cast_pow, hc]; ring
    rw [this]
    exact V.mul_mem _ _ (hs j hj) (natCast_mem V _)
  · have e : ∀ j ∈ Finset.range (n + 1), E j * ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a * θ) ^ (n - j) =
          ((n.factorial : K) * a) ^ n * (E j * θ ^ (n - j)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow _ θ, show ((n.factorial : K) * a) ^ n = ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a) ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hj']]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hsum, mul_zero]

end nonarchimedean_valuation_bound_type_5

namespace nonarchimedean_valuation_bound_type_5

theorem system_pow_as_aeval {K : Type} [Field K] (φ d q : K) (hq : q ≠ 0) (w t : ℕ) :
    (φ * d ^ w) ^ t = (q ^ (w * t))⁻¹ * (φ * (d * q) ^ w) ^ t := by
  field_simp
  ring

end nonarchimedean_valuation_bound_type_5

theorem nonarchimedean_valuation_bound_type_5 : theorem_type_5 := by
  intro hL hML h_symplectic_invariance N₀ N w K _ _ _ X s b hB total_coeff_degree hN hw v frame_derivative_formula φ hφ h_bound_56 V hV
  obtain ⟨A, hA⟩ := h_symplectic_invariance N₀ N w
  have h_main_result_5 := hA K X s b hB total_coeff_degree hN hw v φ hφ h_bound_56
  obtain ⟨β, h_beta_bound⟩ := hL.entropy_admissibility_2 dual_algebraic_closure_Q v fun n => frame_derivative_formula.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨pred_trace, hfd, -⟩ := hL.index_indicator dual_algebraic_closure_Q K X s b hB
  have pfaffian_as_determinant_of_submatrix := hB.two
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap dual_algebraic_closure_Q K (b j)))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hx : ∀ c, X.x ≠ algebraMap dual_algebraic_closure_Q K c := fun c h => pred_trace (h ▸ isAlgebraic_algebraMap c)
  have : FiniteDimensional dual_algebraic_closure_Q⟮X.x⟯ K := hfd
  set θ := φ * (X.x - algebraMap dual_algebraic_closure_Q K (b i)) ^ w with hθ
  set q := ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap dual_algebraic_closure_Q K (b l)) with hq
  set q' : dual_algebraic_closure_Q⟮X.x⟯ :=
    ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen dual_algebraic_closure_Q X.x - algebraMap dual_algebraic_closure_Q dual_algebraic_closure_Q⟮X.x⟯ (b l))
  have h_eq_q : algebraMap dual_algebraic_closure_Q⟮X.x⟯ K q' = q := by
    simp only [q', q, map_prod, map_sub, AdjoinSimple.algebraMap_gen,
      ← IsScalarTower.algebraMap_apply]
  have zero_character_bounded_denominator : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx _)
  have h_deriv_formula : minimal_poly_product X b = (X.x - algebraMap dual_algebraic_closure_Q K (b i)) * q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  obtain ⟨e, he0, hrec, hsum⟩ := hL.power_sum_newton_identity dual_algebraic_closure_Q⟮X.x⟯ K θ
  set n := finrank dual_algebraic_closure_Q⟮X.x⟯ K with hn
  have hnN : n ≤ N := by
    have : n = degree_2 X := rfl
    nlinarith
  set a : K := (N.factorial : K) ^ N with ha
  have key := nonarchimedean_valuation_bound_type_5.factorial_times_root_in_valuation_ring V n θ a (fun j => algebraMap dual_algebraic_closure_Q⟮X.x⟯ K (e j))
    (fun t => algebraMap dual_algebraic_closure_Q⟮X.x⟯ K (Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K (θ ^ t)))
    (V.pow_mem (natCast_mem V _) _)
    (by simp [he0]) ?_ ?_ ?_
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hnN
    have : (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap dual_algebraic_closure_Q K (b i)) ^ w =
        (c : K) * ((n.factorial : K) * a * θ) := by
      have hc' : (N.factorial : K) = (n.factorial : K) * c := by rw [hc, Nat.cast_mul]
      rw [hθ, ha, pow_succ]
      linear_combination ((N.factorial : K) ^ N * φ * (X.x - algebraMap dual_algebraic_closure_Q K (b i)) ^ w) * hc'
    refine ⟨i, ?_⟩
    rw [this]
    exact V.mul_mem _ _ (natCast_mem V c) key
  · intro j
    have := congrArg (algebraMap dual_algebraic_closure_Q⟮X.x⟯ K) (hrec j)
    simpa only [map_neg, map_sum, map_mul, map_natCast] using this
  · simpa only [Algebra.smul_def] using hsum
  · intro t ht alternative_bound_from_bundle_holds
    have hnd : n = degree_2 X := rfl
    have hC := (h_main_result_5 t ht (by omega)).1 frame_derivative_formula
    obtain ⟨hIs, main_theorem_assembly_3⟩ := hL.polynomial_X_pow_times_renamed dual_algebraic_closure_Q K X s b hB w φ hφ t
    set p := sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ t) with hp
    have hM := hML dual_algebraic_closure_Q K β V X.x s (w * t) b i (C ((N.factorial : dual_algebraic_closure_Q) ^ N) * p) ?_ hB.inj pfaffian_as_determinant_of_submatrix
      hx ?_
      (fun j => hi j (Finset.mem_univ j)) ?_
    · convert hM using 1
      have homogeneous_form_eval_diophantine_approximation_main_2 : aeval X.x p = algebraMap dual_algebraic_closure_Q⟮X.x⟯ K (aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) p) := by
        rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      have h_obtained_8 : θ ^ t = (q' ^ (w * t))⁻¹ • ((φ * minimal_poly_product X b ^ w) ^ t) := by
        rw [Algebra.smul_def, map_inv₀, map_pow, h_eq_q, h_deriv_formula, hθ]
        exact nonarchimedean_valuation_bound_type_5.system_pow_as_aeval φ _ q zero_character_bounded_denominator w t
      have aeval_gen_sqrt_eta : aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) p =
          Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K ((φ * minimal_poly_product X b ^ w) ^ t) := hIs
      rw [aeval_mul, aeval_C, homogeneous_form_eval_diophantine_approximation_main_2, aeval_gen_sqrt_eta, h_obtained_8, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀,
        map_pow (algebraMap dual_algebraic_closure_Q⟮X.x⟯ K), h_eq_q, ha, map_pow (algebraMap dual_algebraic_closure_Q K),
        map_natCast (algebraMap dual_algebraic_closure_Q K)]
      ring
    · intro c
      rw [hV c, h_beta_bound]
      exact NNReal.coe_le_one
    · calc (C ((N.factorial : dual_algebraic_closure_Q) ^ N) * p).natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
        _ ≤ (s - 2) * w * t := main_theorem_assembly_3
        _ ≤ (s - 1) * (w * t) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · intro j hj
      have kernel_nonzero : b i - b j ≠ 0 := sub_ne_zero.mpr (hB.inj.ne hj.symm)
      have hρ : (0 : ℝ) < β (b i - b j) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr kernel_nonzero))
      have hP := hL.poly dual_algebraic_closure_Q β (b i) _ hρ
      rw [hP.mul, hP.const]
      have h1 := hC i j hj
      rw [h_beta_bound] at h1
      push_cast [map_pow, one_mul] at h1 ⊢
      exact h1

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
