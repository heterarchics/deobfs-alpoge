module
public import Proofs.height_bound_finiteness

@[expose] public section

namespace bounded_height_framework_2.V.bounded_height_number_field_conditions

open Height MvPolynomial NumberField Module

section Integer

variable {σ : Type*}

theorem absval_int_le_abs_real {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
    v (n : F) ≤ |(n : ℝ)| := by
  have logHeight_nat_bound : ∀ m : ℕ, v (m : F) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : F) + 1) ≤ v (m : F) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using logHeight_nat_bound m
  · simpa using logHeight_nat_bound m

theorem clear_denominators_mvpolynomial_height_bounds_valuations (p : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) q = (N : MvPolynomial σ ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    refine ⟨c.den, c.den_nz, monomial s c.num, ?_⟩
    rw [map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : MvPolynomial σ ℤ) * q₁ + (N₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, h₁, h₂]
    push_cast
    ring

end Integer


section Homogenize

variable {ι : Type*}

noncomputable def homogenize_mvpolynomial (D : ℕ) (b : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ s ∈ b.support, monomial (Finsupp.single none (D - s.degree)) (b.coeff s) * rename some (monomial s 1)

theorem homogenize_is_homogeneous_height_bounds_valuations {D : ℕ} {b : MvPolynomial ι ℤ}
    (hb : ∀ s ∈ b.support, s.degree ≤ D) : (homogenize_mvpolynomial D b).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs' : s.degree ≤ D := hb s hs
  have h := (isHomogeneous_monomial (b.coeff s) (Finsupp.degree_single none (D - s.degree))).mul
    ((isHomogeneous_monomial (1 : ℤ) (rfl : s.degree = s.degree)).rename_isHomogeneous (f := some))
  rwa [Nat.sub_add_cancel hs'] at h

theorem homogenize_eval_recovers_original {F : Type*} [CommRing F] (f : ℤ →+* F) (D : ℕ) (b : MvPolynomial ι ℤ)
    (r : ι → F) : eval₂ f (fun o : Option ι => o.elim 1 r) (homogenize_mvpolynomial D b) = eval₂ f r b := by
  conv_rhs => rw [b.as_sum]
  simp only [homogenize_mvpolynomial, eval₂_sum, eval₂_mul, eval₂_rename, eval₂_monomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.prod_single_index (by simp)]
  simp

end Homogenize

section valuation_transfer_main

variable {F : Type*} [Field F]

theorem absval_coeff_sum_bound {σ : Type*} (v : AbsoluteValue F ℝ) (q : MvPolynomial σ ℤ) :
    ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c) ≤ ∑ s ∈ q.support, |(q.coeff s : ℝ)| := by
  calc ((map (Int.castRingHom F) q).coeff.sum fun _ c => v c)
      = ∑ s ∈ (map (Int.castRingHom F) q).support, v ((map (Int.castRingHom F) q).coeff s) := rfl
    _ ≤ ∑ s ∈ q.support, v ((map (Int.castRingHom F) q).coeff s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) fun _ _ _ => v.nonneg _
    _ ≤ ∑ s ∈ q.support, |(q.coeff s : ℝ)| := Finset.sum_le_sum fun s _ => by
      simpa [coeff_map] using absval_int_le_abs_real v (q.coeff s)

theorem finprod_le_one_height_bounds_valuations {α : Type*} {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∏ᶠ x, f x ≤ 1 := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_le_one₀ (fun x _ => h0 x) fun x _ => h1 x
  · rw [finprod_of_infinite_mulSupport hf]

variable [NumberField F]

theorem mul_height_bound_by_coeff_sum {κ σ : Type*} (h : κ → MvPolynomial σ ℤ) {A : ℝ} (hA : 1 ≤ A)
    (hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ A) :
    max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1 ≤ A ^ finrank ℚ F := by
  refine max_le ?_ (one_le_pow₀ hA)
  rw [mulHeightBound_eq, prod_archAbsVal_eq]
  have house_nonneg_house_function_and_theta_polynomials : ∀ (v : AbsoluteValue F ℝ) j,
      0 ≤ (map (Int.castRingHom F) (h j)).coeff.sum fun _ c => v c :=
    fun v j => Finsupp.sum_nonneg fun _ _ => v.nonneg _
  refine (mul_le_mul ?_ ?_ (finprod_nonneg fun v => Real.iSup_nonneg fun j => le_max_of_le_right
    zero_le_one) (pow_nonneg (by linarith) _)).trans_eq (mul_one _)
  · rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (Real.iSup_nonneg fun j => house_nonneg_house_function_and_theta_polynomials _ j) _)
      fun v _ => pow_le_pow_left₀ (Real.iSup_nonneg fun j => house_nonneg_house_function_and_theta_polynomials _ j) ?_ _
    exact Real.iSup_le (fun j => (absval_coeff_sum_bound _ _).trans (hsum j)) (by linarith)
  · refine finprod_le_one_height_bounds_valuations (fun v => Real.iSup_nonneg fun j => le_max_of_le_right zero_le_one)
      fun v => Real.iSup_le (fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl) zero_le_one
    rw [coeff_map, eq_intCast]
    exact IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
      (AdmissibleAbsValues.isNonarchimedean _ v.2)

end valuation_transfer_main

theorem height_bound_main_result_height_bounds_valuations : mv_poly_height_bound := by
  classical
  intro ι κ _ _ a D ha
  choose N hN b hb using fun j => clear_denominators_mvpolynomial_height_bounds_valuations (a j)
  set M : ℕ := ∏ j, N j
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hN j
  set b' : κ → MvPolynomial ι ℤ :=
    fun j => ((∏ i ∈ Finset.univ.erase j, N i : ℕ) : MvPolynomial ι ℤ) * b j
  have hb' : ∀ j, map (Int.castRingHom ℚ) (b' j) = C (M : ℚ) * a j := by
    intro j
    simp only [b', map_mul, map_natCast, hb j]
    rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have total_coeff_degree : ∀ j, ∀ s ∈ (b' j).support, s.degree ≤ D := by
    intro j s hs
    have hs' : s ∈ (a j).support := by
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0
      apply hs
      have := congrArg (·.coeff s) (hb' j)
      rw [coeff_map, coeff_C_mul, h0, mul_zero, eq_intCast] at this
      exact_mod_cast this
    exact (le_totalDegree hs').trans (ha j)
  set h : κ → MvPolynomial (Option ι) ℤ := fun j => homogenize_mvpolynomial D (b' j)
  set A : ℝ := max 1 (∑ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)|)
  have hA : 1 ≤ A := le_max_left _ _
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ A := fun j =>
    le_max_of_le_right (Finset.single_le_sum (f := fun j => ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)|)
      (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  refine ⟨Real.log A, fun F _ _ r => ?_⟩
  have hp : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous D :=
    fun j => (homogenize_is_homogeneous_height_bounds_valuations (total_coeff_degree j)).map _
  have key := logHeight_eval_le hp (fun o : Option ι => o.elim 1 r)
  have approx_eigen_valuation : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have complex_sign_to_zmod2 : (fun j => eval (fun o : Option ι => o.elim 1 r) (map (Int.castRingHom F) (h j))) =
      (M : F) • fun j => aeval r (a j) := by
    funext j
    have h1 : aeval r (map (Int.castRingHom ℚ) (b' j)) = eval₂ (Int.castRingHom F) r (b' j) := by
      rw [aeval_def, eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [eval_map, homogenize_eval_recovers_original, ← h1, hb' j, map_mul, aeval_C]
    simp
  rw [complex_sign_to_zmod2, logHeight_smul_eq_logHeight _ approx_eigen_valuation] at key
  have hB := mul_height_bound_by_coeff_sum (F := F) h hA hsum
  have nonvanishing_log_representation : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      Real.log A * finrank ℚ F := by
    calc _ ≤ Real.log (A ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = Real.log A * finrank ℚ F := by rw [Real.log_pow, mul_comm]
  linarith
end bounded_height_framework_2.V.bounded_height_number_field_conditions
