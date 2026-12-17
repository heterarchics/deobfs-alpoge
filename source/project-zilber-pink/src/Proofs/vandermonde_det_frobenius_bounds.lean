import Mathlib
import Proofs.hilbert_irreducibility_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.vandermonde_frobenius_height_bounds

open Polynomial IntermediateField

theorem fin_prod_Ioi_split_castAdd {M : Type*} [CommMonoid M] {a b : ℕ} (f : Fin (a + b) → M) (i : Fin a) :
    ∏ j ∈ Finset.Ioi (Fin.castAdd b i), f j =
      (∏ j ∈ Finset.Ioi i, f (Fin.castAdd b j)) * ∏ j, f (Fin.natAdd a j) := by
  rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_add, ← Finset.filter_lt_eq_Ioi,
    Finset.prod_filter]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) (Finset.prod_congr rfl fun j _ => ?_)
  · exact if_congr Iff.rfl rfl rfl
  · have := i.isLt
    rw [if_pos (by simp [Fin.lt_def]; omega)]

theorem fin_prod_Ioi_natAdd {M : Type*} [CommMonoid M] {a b : ℕ} (f : Fin (a + b) → M) (i : Fin b) :
    ∏ j ∈ Finset.Ioi (Fin.natAdd a i), f j = ∏ j ∈ Finset.Ioi i, f (Fin.natAdd a j) := by
  rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_add, ← Finset.filter_lt_eq_Ioi,
    Finset.prod_filter]
  rw [Finset.prod_eq_one (fun j _ => if_neg (by have := j.isLt; simp [Fin.lt_def]; omega)), one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact if_congr (by rw [Fin.lt_def, Fin.lt_def]; simp) rfl rfl

theorem vandermonde_append_det {R : Type*} [CommRing R] {a b : ℕ} (x : Fin a → R) (y : Fin b → R) :
    (Matrix.vandermonde (Fin.append x y)).det =
      (Matrix.vandermonde x).det * (Matrix.vandermonde y).det * ∏ i, ∏ j, (y j - x i) := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_add]
  simp only [fin_prod_Ioi_split_castAdd, fin_prod_Ioi_natAdd, Fin.append_left, Fin.append_right,
    Finset.prod_mul_distrib]
  ring

theorem vandermonde_det_bound {n : ℕ} (v : Fin n → ℂ) :
    ‖(Matrix.vandermonde v).det‖ ≤ (n.factorial : ℝ) * ∏ k, max 1 ‖v k‖ ^ (n - 1) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ∏ k, max 1 ‖v k‖ ^ (n - 1)) fun σ _ => ?_).trans
    (le_of_eq ?_)
  · rw [norm_mul, norm_prod]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, ← Equiv.prod_comp σ (fun k => max 1 ‖v k‖ ^ (n - 1))]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [Matrix.vandermonde_apply, norm_pow]
    have := i.isLt
    calc ‖v (σ i)‖ ^ (i : ℕ) ≤ (max 1 ‖v (σ i)‖) ^ (i : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ (max 1 ‖v (σ i)‖) ^ (n - 1) := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem factorial_power_bound_vandermonde_frobenius_height_bounds {e q : ℕ} (he : 1 ≤ e) (hq : 8 * e ^ 2 < q) :
    2 ^ e * (2 * e).factorial < q ^ e := by
  calc 2 ^ e * (2 * e).factorial ≤ 2 ^ e * (2 * e) ^ (2 * e) :=
        Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ = 2 ^ e * ((2 * e) ^ 2) ^ e := by rw [← pow_mul]
    _ = (2 * (2 * e) ^ 2) ^ e := (mul_pow 2 ((2 * e) ^ 2) e).symm
    _ = (8 * e ^ 2) ^ e := by congr 1; ring
    _ < q ^ e := Nat.pow_lt_pow_left hq (by omega)

theorem expand_mod_p_frobenius (q : ℕ) [Fact q.Prime] (f : ℤ[X]) :
    ∃ g : ℤ[X], expand ℤ q f = f ^ q + C (q : ℤ) * g := by
  have h : C (q : ℤ) ∣ expand ℤ q f - f ^ q := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : map (Int.castRingHom (ZMod q)) (expand ℤ q f - f ^ q) = 0 := by
      rw [Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self]
    have := congrArg (fun p => p.coeff i) h0
    simp only [coeff_map, coeff_zero] at this
    exact_mod_cast this
  obtain ⟨g, hg⟩ := h
  exact ⟨g, by rw [← hg]; ring⟩

theorem monic_poly_product_roots {e : ℕ} (r : Fin e → ℂ) (f : ℤ[X]) (h_nat_degree_bound_3 : f.Monic) (total_coeff_degree : f.natDegree = e)
    (hinj : Function.Injective r) (bounded_integral_power_and_root : ∀ i, aeval (r i) f = 0) (y : ℂ) :
    aeval y f = ∏ i, (y - r i) := by
  set const_in_poly_filtration : ℂ[X] := f.map (algebraMap ℤ ℂ) with hfC
  have h_monic : const_in_poly_filtration.Monic := h_nat_degree_bound_3.map _
  have nat_degree_bound_2 : const_in_poly_filtration.natDegree = e := by rw [hfC, h_nat_degree_bound_3.natDegree_map]; exact total_coeff_degree
  have kernel_nonzero : const_in_poly_filtration ≠ 0 := h_monic.ne_zero
  set P : ℂ[X] := ∏ i, (X - C (r i)) with hP
  have h_monic_7 : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)
  have hPdeg : P.natDegree = e := by rw [hP, natDegree_finsetProd_X_sub_C_eq_card]; simp
  have hdvd : P ∣ const_in_poly_filtration := by
    have hs : (Finset.univ.val.map r).Nodup := Multiset.Nodup.map hinj Finset.univ.nodup
    have h1 : P = ((Finset.univ.val.map r).map fun a => X - C a).prod := by
      rw [hP, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [h1, Multiset.prod_X_sub_C_dvd_iff_le_roots kernel_nonzero, Multiset.le_iff_subset hs]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
    rw [mem_roots kernel_nonzero, IsRoot, hfC, eval_map_algebraMap]
    exact bounded_integral_power_and_root i
  have heq : const_in_poly_filtration = P := eq_of_monic_of_dvd_of_natDegree_le h_monic_7 h_monic hdvd (by omega)
  rw [← eval_map_algebraMap, ← hfC, heq, hP, eval_prod]
  simp

theorem max_one_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : max 1 (x ^ n) = (max 1 x) ^ n := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ hx h)]
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]

theorem log_height_lower_bound_vandermonde_frobenius_height_bounds {e : ℕ} (he : 1 ≤ e) (r : Fin e → ℂ) (f : ℤ[X]) (h_nat_degree_bound_3 : f.Monic)
    (total_coeff_degree : f.natDegree = e) (hinj : Function.Injective r) (bounded_integral_power_and_root : ∀ i, aeval (r i) f = 0)
    (house_pow_le_pow_house : ∀ m : ℕ, ∃ t : ℤ, ∑ i, r i ^ m = (t : ℂ))
    (hdist : ∀ q : ℕ, q.Prime → 8 * e ^ 2 < q →
      Function.Injective (Fin.append r (fun i => r i ^ q))) :
    1 / (50 * (e : ℝ) ^ 2) ≤ ∑ i, Real.log (max 1 ‖r i‖) := by
  obtain ⟨q, hqp, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * e ^ 2) (by positivity)
  have : Fact q.Prime := ⟨hqp⟩
  set v : Fin (e + e) → ℂ := Fin.append r (fun i => r i ^ q) with boolean_component_weight
  set D := (Matrix.vandermonde v).det with hD
  have hD0 : D ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (hdist q hqp integral_valued_implies_bounded_denominator)
  choose t ht using house_pow_le_pow_house
  set A : Matrix (Fin (e + e)) (Fin (e + e)) ℤ :=
    Matrix.of fun i j => t ((i : ℕ) + j) + t (q * ((i : ℕ) + j)) with hA
  have hM : (Matrix.vandermonde v).transpose * Matrix.vandermonde v =
      (Int.castRingHom ℂ).mapMatrix A := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Fin.sum_univ_add]
    simp only [boolean_component_weight, hA, Fin.append_left, Fin.append_right, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, eq_intCast, Int.cast_add, ← ht, ← pow_mul]
  have hN : D * D = ((A.det : ℤ) : ℂ) := by
    have h := RingHom.map_det (Int.castRingHom ℂ) A
    rw [eq_intCast] at h
    rw [h, ← hM, Matrix.det_mul, Matrix.det_transpose]
  obtain ⟨g, hg⟩ := expand_mod_p_frobenius q f
  have hfac : ∀ y, aeval y f = ∏ i, (y - r i) := monic_poly_product_roots r f h_nat_degree_bound_3 total_coeff_degree hinj bounded_integral_power_and_root
  set γ := (Matrix.vandermonde r).det * (Matrix.vandermonde (fun i => r i ^ q)).det *
    ∏ j, aeval (r j) g with hγ
  have bounded_dependence : D = (q : ℂ) ^ e * γ := by
    have h1 : ∀ j, ∏ i, (r j ^ q - r i) = (q : ℂ) * aeval (r j) g := by
      intro j
      rw [← hfac, ← expand_aeval, hg, map_add, map_pow, bounded_integral_power_and_root j, map_mul, aeval_C]
      simp [hqp.ne_zero]
    rw [hD, boolean_component_weight, vandermonde_append_det, Finset.prod_comm]
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hγ]; ring
  have hS : ∀ i, r i ∈ integralClosure ℤ ℂ := fun i =>
    (show IsIntegral ℤ (r i) from ⟨f, h_nat_degree_bound_3, by rw [← aeval_def]; exact bounded_integral_power_and_root i⟩)
  have h_integral_3 : IsIntegral ℤ γ := by
    show γ ∈ integralClosure ℤ ℂ
    rw [hγ, Matrix.det_vandermonde, Matrix.det_vandermonde]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
    · exact Subalgebra.prod_mem _ fun i _ => Subalgebra.prod_mem _ fun j _ =>
        Subalgebra.sub_mem _ (hS j) (hS i)
    · exact Subalgebra.prod_mem _ fun i _ => Subalgebra.prod_mem _ fun j _ =>
        Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hS j) _) (Subalgebra.pow_mem _ (hS i) _)
    · refine Subalgebra.prod_mem _ fun j _ => ?_
      have h := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val
        (⟨r j, hS j⟩ : integralClosure ℤ ℂ) g
      simp only [Subalgebra.coe_val] at h
      rw [h]
      exact (aeval (⟨r j, hS j⟩ : integralClosure ℤ ℂ) g).2
  have zero_character_bounded_denominator : (q : ℂ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have h_diag_bound_2 : γ ≠ 0 := by
    rintro h; rw [bounded_dependence, h, mul_zero] at hD0; exact hD0 rfl
  have h_gamma_sq : γ * γ = (((A.det : ℚ) / (q : ℚ) ^ (2 * e) : ℚ) : ℂ) := by
    have h1 : D * D = ((q : ℂ) ^ (2 * e)) * (γ * γ) := by rw [bounded_dependence, pow_mul]; ring
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast,
      eq_div_iff (pow_ne_zero _ zero_character_bounded_denominator), ← hN, h1]; ring
  have h_integrable_product : IsIntegral ℤ ((A.det : ℚ) / (q : ℚ) ^ (2 * e)) := by
    have h1 : IsIntegral ℤ (γ * γ) := h_integral_3.mul h_integral_3
    rw [h_gamma_sq, ← eq_ratCast (algebraMap ℚ ℂ)] at h1
    exact isIntegral_algebraMap_iff.mp h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_integrable_product
  have h_card_sum_2 : γ * γ = (m : ℂ) := by rw [h_gamma_sq, ← hm]; simp
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_self_eq_zero] at h_card_sum_2
    exact h_diag_bound_2 h_card_sum_2
  have w_embedding : 1 ≤ ‖γ‖ := by
    have h1 : ‖γ‖ * ‖γ‖ = |(m : ℝ)| := by rw [← norm_mul, h_card_sum_2, Complex.norm_intCast]
    have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    nlinarith [norm_nonneg γ]
  have diag_conjugator_low_eigenvalue : (q : ℝ) ^ e ≤ ‖D‖ := by
    rw [bounded_dependence, norm_mul, norm_pow, Complex.norm_natCast]
    exact le_mul_of_one_le_right (by positivity) w_embedding
  have bound_monotone_exponent := vandermonde_det_bound v
  rw [← hD] at bound_monotone_exponent
  set T := ∏ k, max 1 ‖v k‖ ^ (e + e - 1) with hT
  set L := ∑ i, Real.log (max 1 ‖r i‖) with hL
  have logHeight_nat_bound := factorial_power_bound_vandermonde_frobenius_height_bounds he integral_valued_implies_bounded_denominator
  have finrank_eq_3 : (2 : ℝ) ^ e * ((e + e).factorial : ℝ) < (q : ℝ) ^ e := by
    rw [← two_mul]; exact_mod_cast logHeight_nat_bound
  have hF : (0 : ℝ) < ((e + e).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h_ramsey_bound : (2 : ℝ) ^ e < T := by
    have h3 : (2 : ℝ) ^ e * ((e + e).factorial : ℝ) < T * ((e + e).factorial : ℝ) := by
      linarith
    exact lt_of_mul_lt_mul_right h3 hF.le
  have h_log_abs_norm : Real.log T = ((e + e - 1 : ℕ) : ℝ) * ((1 + (q : ℝ)) * L) := by
    rw [hT, Real.log_prod (fun k _ =>
      (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne')]
    simp_rw [Real.log_pow]
    rw [← Finset.mul_sum, Fin.sum_univ_add]
    simp only [boolean_component_weight, Fin.append_left, Fin.append_right, norm_pow, max_one_pow_eq (norm_nonneg _),
      Real.log_pow]
    rw [← Finset.mul_sum, hL]
    ring
  have hlt : (e : ℝ) * Real.log 2 < ((e + e - 1 : ℕ) : ℝ) * ((1 + (q : ℝ)) * L) := by
    rw [← h_log_abs_norm, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) h_ramsey_bound
  have l_pos : 0 ≤ L := Finset.sum_nonneg fun i _ => Real.log_nonneg (le_max_left _ _)
  have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h_valuation_le_2 : (q : ℝ) ≤ 16 * (e : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ ((2 * (8 * e ^ 2) : ℕ) : ℝ) := by exact_mod_cast norm_inv_two_rat_le_one
    push_cast at this; linarith
  have hcast : ((e + e - 1 : ℕ) : ℝ) = 2 * (e : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h_deg : ((e + e - 1 : ℕ) : ℝ) * (1 + (q : ℝ)) ≤ 32 * (e : ℝ) ^ 3 := by
    rw [hcast]
    have h0 : 0 ≤ 2 * (e : ℝ) - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h_valuation_le_2 h0]
  have h1 : (e : ℝ) * Real.log 2 < (e : ℝ) * (32 * (e : ℝ) ^ 2 * L) := by
    have := mul_le_mul_of_nonneg_right h_deg l_pos
    nlinarith
  have h2 : Real.log 2 < 32 * (e : ℝ) ^ 2 * L := lt_of_mul_lt_mul_left h1 (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.log_two_gt_d9]

theorem no_root_of_unity_power_contradiction {α β : ℂ} (hα0 : α ≠ 0) (hnr : ∀ m : ℕ, 0 < m → α ^ m ≠ 1)
    (hint : IsIntegral ℚ α) (hβ : minpoly ℚ β = minpoly ℚ α) {q : ℕ} (hq : 2 ≤ q)
    (h_beta_exists : aeval (β ^ q) (minpoly ℚ α) = 0) : False := by
  have rational_in_zmultiples_implies_zero : minpoly ℚ α ≠ 0 := minpoly.ne_zero hint
  have hdvd : minpoly ℚ α ∣ expand ℚ q (minpoly ℚ α) := by
    have h := minpoly.dvd ℚ β (p := expand ℚ q (minpoly ℚ α)) (by rw [expand_aeval]; exact h_beta_exists)
    rwa [hβ] at h
  have reduce_polynomial_identity_to_S : ∀ x : ℂ, aeval x (minpoly ℚ α) = 0 → aeval (x ^ q) (minpoly ℚ α) = 0 := by
    intro x hx
    obtain ⟨c, hc⟩ := hdvd
    rw [← expand_aeval, hc, map_mul, hx, zero_mul]
  have cubic_diophantine_bound_for_helper_fn : ∀ m : ℕ, aeval (α ^ (q ^ m)) (minpoly ℚ α) = 0 := by
    intro m
    induction m with
    | zero => simpa using minpoly.aeval ℚ α
    | succ k ih => rw [pow_succ, pow_mul]; exact reduce_polynomial_identity_to_S _ ih
  have := ((minpoly ℚ α).rootSet_finite ℂ).to_subtype
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ => (⟨α ^ (q ^ m), mem_rootSet.mpr ⟨rational_in_zmultiples_implies_zero, cubic_diophantine_bound_for_helper_fn m⟩⟩ : (minpoly ℚ α).rootSet ℂ))
  have heq' : α ^ (q ^ a) = α ^ (q ^ b) := congrArg Subtype.val heq
  have key : ∀ a b : ℕ, a < b → α ^ (q ^ a) = α ^ (q ^ b) → False := by
    intro a b hlt he
    have integral_valued_implies_bounded_denominator : 1 < q ^ (b - a) := Nat.one_lt_pow (by omega) (by omega)
    have hb : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have beta_ne_zero : α ^ (q ^ a) ≠ 0 := pow_ne_zero _ hα0
    have h1 : (α ^ (q ^ a)) ^ (q ^ (b - a) - 1) * α ^ (q ^ a) = 1 * α ^ (q ^ a) := by
      rw [← pow_succ, Nat.sub_add_cancel integral_valued_implies_bounded_denominator.le, one_mul, ← pow_mul, ← hb]; exact he.symm
    have h2 := mul_right_cancel₀ beta_ne_zero h1
    apply hnr (q ^ a * (q ^ (b - a) - 1)) (Nat.mul_pos (by positivity) (by omega))
    rw [pow_mul]; exact h2
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key a b h heq'
  · exact key b a h heq'.symm

theorem qth_power_injective_low_degree {x y : ℂ} {e q : ℕ} (hq : q.Prime) (h_approx_3 : e * e < q - 1)
    (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) (hdx : (minpoly ℚ x).natDegree ≤ e)
    (hdy : (minpoly ℚ y).natDegree ≤ e) (hy0 : y ≠ 0) (hxy : x ^ q = y ^ q) : x = y := by
  by_contra kernel_nonzero
  have : Fact q.Prime := ⟨hq⟩
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : FiniteDimensional ℚ ℚ⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy
  have term_bcucgc : (x / y) ^ q = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy0)]
  have hζ1 : x / y ≠ 1 := fun h => kernel_nonzero ((div_eq_one_iff_eq hy0).mp h)
  have add_order_eq_n_2 : orderOf (x / y) = q := orderOf_eq_prime term_bcucgc hζ1
  have hprim : IsPrimitiveRoot (x / y) q := add_order_eq_n_2 ▸ IsPrimitiveRoot.orderOf (x / y)
  have exists_orthogonal_nilpotent_element : (minpoly ℚ (x / y)).natDegree = q - 1 := by
    rw [← cyclotomic_eq_minpoly_rat hprim hq.pos, natDegree_cyclotomic, Nat.totient_prime hq]
  set E : IntermediateField ℚ ℂ := ℚ⟮x⟯ ⊔ ℚ⟮y⟯ with hE
  have hmem : x / y ∈ E := E.div_mem
    (le_sup_left (a := ℚ⟮x⟯) (IntermediateField.mem_adjoin_simple_self ℚ x))
    (le_sup_right (b := ℚ⟮y⟯) (IntermediateField.mem_adjoin_simple_self ℚ y))
  have h1 : minpoly ℚ (x / y) = minpoly ℚ (⟨x / y, hmem⟩ : E) :=
    minpoly.algHom_eq E.val Subtype.val_injective ⟨x / y, hmem⟩
  have h2 : (minpoly ℚ (⟨x / y, hmem⟩ : E)).natDegree ≤ Module.finrank ℚ E :=
    minpoly.natDegree_le _
  have h3 : Module.finrank ℚ E ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ :=
    IntermediateField.finrank_sup_le _ _
  rw [IntermediateField.adjoin.finrank hx, IntermediateField.adjoin.finrank hy] at h3
  rw [← h1, exists_orthogonal_nilpotent_element] at h2
  have h4 : (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree ≤ e * e := Nat.mul_le_mul hdx hdy
  omega

theorem embeddings_log_sum_le_log_height (K : Type*) [Field K] [NumberField K] (x : K) :
    ∑ σ : K →ₐ[ℚ] ℂ, Real.log (max 1 ‖σ x‖) ≤ Height.logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have hinf : ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) =
      ∑ φ : K →+* ℂ, Real.posLog ‖φ x‖ := by
    rw [← Finset.univ.sum_fiberwise (fun φ : K →+* ℂ => NumberField.InfinitePlace.mk φ)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => Real.posLog (w x)) ?_, Finset.sum_const,
      NumberField.InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  have h_next_component : ∑ φ : K →+* ℂ, Real.posLog ‖φ x‖ = ∑ σ : K →ₐ[ℚ] ℂ, Real.log (max 1 ‖σ x‖) := by
    rw [← Equiv.sum_comp (RingHom.equivRatAlgHom K ℂ)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
    rfl
  linarith

theorem height_cubic_lower_bound (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) (hnr : ∀ m : ℕ, 0 < m → α ^ m ≠ 1) :
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation α := by
  have hint : IsIntegral ℚ α := hα.isIntegral
  have hfd : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  have bounded_integer_matrix_span : NumberField ℚ⟮α⟯ := {}
  have he : 1 ≤ (minpoly ℚ α).natDegree := minpoly.natDegree_pos hint
  have hfin : Module.finrank ℚ ℚ⟮α⟯ = (minpoly ℚ α).natDegree := IntermediateField.adjoin.finrank hint
  have hh : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation α = Height.logHeight₁ (AdjoinSimple.gen ℚ α) /
      ((minpoly ℚ α).natDegree : ℝ) := by
    show NumberField.absLogHeight₁ α = _
    unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
    rw [dif_pos hint, Real.log_rpow (Height.mulHeight₁_pos _),
      ← Height.logHeight₁_eq_log_mulHeight₁, hfin]
    ring
  have h_gamma_in_h : IsIntegral ℤ (AdjoinSimple.gen ℚ α) ↔ IsIntegral ℤ α := by
    have h : IsIntegral ℤ (algebraMap ℚ⟮α⟯ ℂ (AdjoinSimple.gen ℚ α)) ↔
        IsIntegral ℤ (AdjoinSimple.gen ℚ α) := isIntegral_algebraMap_iff
    rw [AdjoinSimple.algebraMap_gen] at h
    exact h.symm
  have h_exp_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := by exact_mod_cast he
  have coroot_commutes_with_other_e : (1 : ℝ) ≤ ((minpoly ℚ α).natDegree : ℝ) := by exact_mod_cast he
  by_cases h_8g_le_alpha : IsIntegral ℤ α
  swap
  · obtain ⟨n, quadratic_form_real_part_nonnegativity, hnle, h_is_integral_12⟩ := NumberField.exists_nat_le_mulHeight₁ (AdjoinSimple.gen ℚ α)
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      apply h_8g_le_alpha
      rw [← h_gamma_in_h]
      simpa [hn1] using h_is_integral_12
    have nonvanishing_log_representation : Real.log 2 ≤ Height.logHeight₁ (AdjoinSimple.gen ℚ α) := by
      rw [Height.logHeight₁_eq_log_mulHeight₁]
      exact Real.log_le_log (by norm_num) (le_trans (by exact_mod_cast hn2) hnle)
    rw [hh, div_le_div_iff₀ (by positivity) h_exp_pos]
    have h3 : ((minpoly ℚ α).natDegree : ℝ) ≤ ((minpoly ℚ α).natDegree : ℝ) ^ 3 :=
      le_self_pow₀ coroot_commutes_with_other_e (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right nonvanishing_log_representation (by positivity :
      (0 : ℝ) ≤ 50 * ((minpoly ℚ α).natDegree : ℝ) ^   3)
    nlinarith [Real.log_two_gt_d9]
  set e := (minpoly ℚ α).natDegree with e_def
  have lin_indep : minpoly ℚ α = (minpoly ℤ α).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_8g_le_alpha
  have h_minpoly_monic : (minpoly ℤ α).Monic := minpoly.monic h_8g_le_alpha
  have h_minpoly_degree_2 : (minpoly ℤ α).natDegree = e := by
    rw [e_def, lin_indep, h_minpoly_monic.natDegree_map]
  have hcard : Fintype.card (ℚ⟮α⟯ →ₐ[ℚ] ℂ) = e := (AlgHom.card ℚ ℚ⟮α⟯ ℂ).trans hfin
  set τ : Fin e ≃ (ℚ⟮α⟯ →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq hcard).symm with hτ
  set r : Fin e → ℂ := fun i => τ i (AdjoinSimple.gen ℚ α) with hr
  have hinj : Function.Injective r := by
    intro i j hij
    apply τ.injective
    apply (IntermediateField.adjoin.powerBasis hint).algHom_ext
    rw [IntermediateField.adjoin.powerBasis_gen]
    exact hij
  have h0 : aeval (AdjoinSimple.gen ℚ α) (minpoly ℚ α) = 0 := by
    have h1 : minpoly ℚ (AdjoinSimple.gen ℚ α) = minpoly ℚ α := IntermediateField.minpoly_gen ℚ α
    rw [← h1]
    exact minpoly.aeval ℚ _
  have h_minpoly_root : ∀ i, aeval (r i) (minpoly ℚ α) = 0 := by
    intro i
    show aeval (τ i (AdjoinSimple.gen ℚ α)) (minpoly ℚ α) = 0
    rw [aeval_algHom_apply, h0, map_zero]
  have bounded_integral_power_and_root : ∀ i, aeval (r i) (minpoly ℤ α) = 0 := by
    intro i
    rw [← aeval_map_algebraMap ℚ (r i) (minpoly ℤ α), ← lin_indep]
    exact h_minpoly_root i
  have h_minpoly_eq_2 : ∀ i, minpoly ℚ (r i) = minpoly ℚ α := by
    intro i
    show minpoly ℚ (τ i (AdjoinSimple.gen ℚ α)) = _
    rw [minpoly.algHom_eq (τ i) (τ i).toRingHom.injective]
    exact IntermediateField.minpoly_gen ℚ α
  have h_obtain_3 : ∀ i, IsIntegral ℚ (r i) := fun i =>
    (IsIntegral.of_finite ℚ (AdjoinSimple.gen ℚ α)).map (τ i)
  have hr0 : ∀ i, r i ≠ 0 := by
    intro i h
    have := h_minpoly_root i
    rw [h] at this
    have h0 : (minpoly ℚ α).coeff 0 = 0 := by
      rwa [aeval_def, eval₂_at_zero, map_eq_zero_iff _ (algebraMap ℚ ℂ).injective] at this
    exact (minpoly.coeff_zero_ne_zero hint hα0) h0
  have house_pow_le_pow_house : ∀ m : ℕ, ∃ t : ℤ, ∑ i, r i ^ m = (t : ℂ) := by
    intro m
    have pred_trace := trace_eq_sum_embeddings ℂ (K := ℚ) (L := ℚ⟮α⟯) (x := AdjoinSimple.gen ℚ α ^ m)
    have hti : IsIntegral ℤ (Algebra.trace ℚ ℚ⟮α⟯ (AdjoinSimple.gen ℚ α ^ m)) :=
      Algebra.isIntegral_trace ((h_gamma_in_h.mpr h_8g_le_alpha).pow m)
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hti
    refine ⟨t, ?_⟩
    have h1 : ∑ i, r i ^ m = ∑ σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, σ (AdjoinSimple.gen ℚ α ^ m) := by
      rw [← Equiv.sum_comp τ (fun σ => σ (AdjoinSimple.gen ℚ α ^ m))]
      simp [hr, map_pow]
    rw [h1, ← pred_trace, ← ht]
    simp
  have hdist : ∀ q : ℕ, q.Prime → 8 * e ^ 2 < q →
      Function.Injective (Fin.append r (fun i => r i ^ q)) := by
    intro q hqp hq a b hab
    have h_approx_3 : e * e < q - 1 := by
      have h1 : 1 ≤ e * e := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [sq] at hq
      generalize e * e = E at *
      omega
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hab
    · rw [hinj hab]
    · exact (no_root_of_unity_power_contradiction hα0 hnr hint (h_minpoly_eq_2 _) hqp.two_le (by rw [← hab]; exact h_minpoly_root _)).elim
    · exact (no_root_of_unity_power_contradiction hα0 hnr hint (h_minpoly_eq_2 _) hqp.two_le (by rw [hab]; exact h_minpoly_root _)).elim
    · rename_i i j
      have hij : r i = r j := qth_power_injective_low_degree hqp h_approx_3 (h_obtain_3 i) (h_obtain_3 j) (by rw [h_minpoly_eq_2])
        (by rw [h_minpoly_eq_2]) (hr0 j) hab
      rw [hinj hij]
  have v_le_bound_expr := log_height_lower_bound_vandermonde_frobenius_height_bounds he r (minpoly ℤ α) h_minpoly_monic h_minpoly_degree_2 hinj bounded_integral_power_and_root house_pow_le_pow_house hdist
  have nonvanishing_log_representation : ∑ i, Real.log (max 1 ‖r i‖) ≤ Height.logHeight₁ (AdjoinSimple.gen ℚ α) := by
    have h := embeddings_log_sum_le_log_height ℚ⟮α⟯ (AdjoinSimple.gen ℚ α)
    rw [← Equiv.sum_comp τ (fun σ => Real.log (max 1 ‖σ (AdjoinSimple.gen ℚ α)‖))] at h
    exact h
  rw [hh, le_div_iff₀ h_exp_pos]
  have h5 : 1 / (50 * (e : ℝ) ^ 3) * (e : ℝ) = 1 / (50 * (e : ℝ) ^ 2) := by
    field_simp
  rw [h5]
  exact v_le_bound_expr.trans nonvanishing_log_representation

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.vandermonde_frobenius_height_bounds

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds

theorem period_domain_axiom_holds_matrix_quadratic_form_bounds : ideal_geometry_conjectures.height_diophantine_ideal_bounds.inverse_sq_list := fun α hα0 hα hnr => vandermonde_frobenius_height_bounds.height_cubic_lower_bound α hα0 hα hnr

end ideal_geometry_conjectures.height_diophantine_ideal_bounds
