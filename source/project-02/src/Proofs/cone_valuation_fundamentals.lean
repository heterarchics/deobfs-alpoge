import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

section Algebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem cone_formula (D : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    log_sum_over_places D u = derivative_product D u * ∏ l, (u l)⁻¹ := by
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.transpose (Matrix.of fun i j => D j (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [log_sum_over_places, derivative_product, h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

private theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations (D : Derivation ℚ K K) (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) :
    D (aeval u p) = ∑ j, aeval u (pderiv j p) * D (u j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Finset.mul_sum, Pi.single_apply,
      mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval u), map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_assoc]

private theorem aeval_in_span (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) : aeval u p ∈ gen u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

private theorem cone_update_formula (hF : jacobian_factorization_lift_preservation_main_theorems) (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (i : Fin n)
    (r : MvPolynomial (Fin n) ℤ) (hu : log_sum_over_places D u ≠ 0) (hq : aeval u (pderiv i r) ≠ 0) :
    u i ≠ 0 ∧ aeval u r ≠ 0 ∧
      log_sum_over_places D u = aeval u r / (u i * aeval u (pderiv i r)) * log_sum_over_places D (Function.update u i (aeval u r)) ∧
      log_sum_over_places D (Function.update u i (aeval u r)) ≠ 0 := by
  classical
  set y := aeval u r with hy
  set q := aeval u (pderiv i r) with hq_def
  have left_kernel_of_one_minus_eps := cone_formula D u
  have H_product_rule : ∏ l, (u l)⁻¹ ≠ 0 := by rw [left_kernel_of_one_minus_eps] at hu; exact right_ne_zero_of_mul hu
  have det_ratio_eq : derivative_product D u ≠ 0 := by rw [left_kernel_of_one_minus_eps] at hu; exact left_ne_zero_of_mul hu
  have hui : u i ≠ 0 := fun h => H_product_rule (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  obtain ⟨-, D', hD', hmul⟩ := (hF K n D u).2 det_ratio_eq
  have h_d_eq_eval : D' i y = q := by
    rw [hy, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, Finset.sum_eq_single i]
    · rw [hD' i i]
      simp [hq_def]
    · intro j _ hj
      rw [hD' i j]
      simp [Ne.symm hj]
    · simp
  have hy0 : y ≠ 0 := by
    intro h
    apply hq
    rw [← h_d_eq_eval, h, map_zero]
  have h_update_col : derivative_product D (Function.update u i y) = q * derivative_product D u := by
    rw [hmul, (hF K n D' u).1 hD' i y, h_d_eq_eval]
  have h_dual_compatibility : ∏ l, (Function.update u i y l)⁻¹ = (∏ l, (u l)⁻¹) * u i * y⁻¹ := by
    have h1 : (fun l => (Function.update u i y l)⁻¹) = Function.update (fun l => (u l)⁻¹) i y⁻¹ := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    rw [h1, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun l => (u l)⁻¹)]
    field_simp
  have hV : log_sum_over_places D (Function.update u i y) = q * derivative_product D u * ((∏ l, (u l)⁻¹) * u i * y⁻¹) := by
    rw [cone_formula, h_update_col, h_dual_compatibility]
  refine ⟨hui, hy0, ?_, ?_⟩
  · rw [hV, left_kernel_of_one_minus_eps]
    field_simp
  · rw [hV]
    exact mul_ne_zero (mul_ne_zero hq det_ratio_eq) (mul_ne_zero (mul_ne_zero H_product_rule hui) (inv_ne_zero hy0))

end Algebra

section valuation_subring_data_reduced_basis_valuation
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private theorem finite_place_integer_bound_valuation_bounds_and_contradictions (m : ℤ) : v (m : E) ≤ 1 := by
  have logHeight_nat_bound : ∀ k : ℕ, v (k : E) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact logHeight_nat_bound _
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact logHeight_nat_bound _

private theorem valuation_aeval_le_one_cone_fundamental_theory {ι : Type} (w : ι → E) (hw : ∀ j, v (w j) ≤ 1) (p : MvPolynomial ι ℤ) :
    v (aeval w p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [aeval_C] using finite_place_integer_bound_valuation_bounds_and_contradictions v a
  | add p q hp hq => rw [map_add]; exact (FinitePlace.add_le v _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, aeval_X, map_mul]; exact (mul_le_mul hp (hw j) (apply_nonneg v _) zero_le_one).trans (le_of_eq (one_mul 1))

private theorem valuation_eq_one_for_small_integers {N : ℕ} (hN : v (N.factorial : E) = 1) (m : ℤ) (hm : m ≠ 0) (hle : m.natAbs ≤ N) :
    v (m : E) = 1 := by
  have logHeight_nat_bound : ∀ k : ℕ, v (k : E) ≤ 1 := fun k => by exact_mod_cast finite_place_integer_bound_valuation_bounds_and_contradictions v k
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr hm) hle
  have H_product_rule : v (m.natAbs : E) * v (t : E) = 1 := by
    rw [← map_mul, ← Nat.cast_mul, ← ht]; exact hN
  have h1 : v (m.natAbs : E) = 1 := by
    have ha := logHeight_nat_bound m.natAbs
    have hb := logHeight_nat_bound t
    have ha0 := apply_nonneg v (m.natAbs : E)
    by_contra kernel_nonzero
    have : v (m.natAbs : E) < 1 := lt_of_le_of_ne ha kernel_nonzero
    nlinarith [mul_le_mul_of_nonneg_left hb ha0]
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact h1
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact h1

private theorem leading_coeff_valuation_lt_one {n : ℕ} (W : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin n → E)
    (hw : ∀ j, v (w j) ≤ 1) (x : E) (hx : 1 < v x) (h0 : W.eval₂ (aeval w).toRingHom x = 0) :
    v (aeval w W.leadingCoeff) < 1 := by
  have hx0 : 0 < v x := by linarith
  have key : ∀ m, v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k) * v x ≤ v x ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : v (aeval w (W.coeff m) * x ^ m) ≤ v x ^ m := by
        rw [map_mul, map_pow]
        calc v (aeval w (W.coeff m)) * v x ^ m ≤ 1 * v x ^ m :=
              mul_le_mul_of_nonneg_right (valuation_aeval_le_one_cone_fundamental_theory v w hw _) (pow_nonneg hx0.le _)
          _ = v x ^ m := one_mul _
      have hxm : v x ^ m ≤ v x ^ (m + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ m)
      calc v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k + aeval w (W.coeff m) * x ^ m) * v x
          ≤ max (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k)) (v (aeval w (W.coeff m) * x ^ m)) * v x :=
            mul_le_mul_of_nonneg_right (FinitePlace.add_le v _ _) hx0.le
        _ ≤ v x ^ (m + 1) := by
            rcases le_total (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k))
              (v (aeval w (W.coeff m) * x ^ m)) with hle | hle
            · rw [max_eq_right hle, pow_succ]
              exact mul_le_mul_of_nonneg_right hm hx0.le
            · rw [max_eq_left hle]; exact ih.trans hxm
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
  have hd : aeval w W.leadingCoeff * x ^ W.natDegree =
      -∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k := eq_neg_of_add_eq_zero_right h0
  have frame_derivative_formula : v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x ≤ v x ^ W.natDegree := by
    have h := key W.natDegree
    have hd' : ∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k =
        -(aeval w W.leadingCoeff * x ^ W.natDegree) := by rw [hd, neg_neg]
    rwa [hd', map_neg_eq_map, map_mul, map_pow] at h
  have hpos : 0 < v x ^ W.natDegree := pow_pos hx0 _
  have hc0 := apply_nonneg v (aeval w W.leadingCoeff)
  have h2 : v (aeval w W.leadingCoeff) * v x ≤ 1 := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : v x ^ W.natDegree < v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x := by nlinarith
    linarith
  nlinarith

private theorem nonzero_poly_has_nonzero_pderiv {n : ℕ} {r : MvPolynomial (Fin n) ℤ} (hd : r.totalDegree ≠ 0) :
    ∃ i, pderiv i r ≠ 0 := by
  obtain ⟨m, hm, j, hj⟩ : ∃ m ∈ r.support, ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hd ((totalDegree_eq_zero_iff (p := r)).mpr fun m hm j => by_contra fun hj => hc ⟨m, hm, j, hj⟩)
  refine ⟨j, fun h => ?_⟩
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (m - Finsupp.single j 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
  have h0 : (0 : MvPolynomial (Fin n) ℤ).coeff (m - Finsupp.single j 1) = 0 := by simp
  rw [h0] at h1
  have h2 : (((m - Finsupp.single j 1 : Fin n →₀ ℕ) j : ℤ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) h2 h1

private theorem pderiv_total_degree_le_sub_one {n : ℕ} (r : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    (pderiv i r).totalDegree + 1 ≤ r.totalDegree ∨ pderiv i r = 0 := by
  by_cases h : pderiv i r = 0
  · exact Or.inr h
  left
  have key : ∀ m ∈ (pderiv i r).support, (m.sum fun _ e => e) + 1 ≤ r.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ r.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have h1 := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i r).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  have h1 := key m hm
  have h2 : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := Finset.sup_le fun m hm => by
    have := key m hm
    omega
  omega

private theorem constant_polynomial_valuation_eq_one {n : ℕ} (w : Fin n → E) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) {b : ℕ} {r : MvPolynomial (Fin n) ℤ}
    (hb : bounded_height_number_field_structure b r) (bm_def : b ≤ M) (hr : r ≠ 0) (hd : r.totalDegree = 0) : v (aeval w r) = 1 := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  have h0 : r.coeff 0 ≠ 0 := by
    intro h
    apply hr
    rw [hd, h, C_0]
  rw [hd, aeval_C, algebraMap_int_eq, eq_intCast]
  apply hM _ h0
  have h1 : (r.coeff 0).natAbs ≤ 2 ^ b :=
    le_trans (Finset.single_le_sum (f := fun a => (r.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h0)) hb.2
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) bm_def)

private theorem descent_step_for_valuation_lt_one {n : ℕ} (w : Fin n → E) (hw : ∀ j, v (w j) ≤ 1) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) :
    ∀ (k b : ℕ) (r : MvPolynomial (Fin n) ℤ), r.totalDegree ≤ k → 2 ^ k * b ≤ M → bounded_height_number_field_structure b r → r ≠ 0 →
      v (aeval w r) < 1 → ∃ (r' : MvPolynomial (Fin n) ℤ) (i : Fin n), bounded_height_number_field_structure (2 ^ k * b) r' ∧
        v (aeval w r') < 1 ∧ v (aeval w (pderiv i r')) = 1 := by
  intro k
  induction k with
  | zero =>
    intro b r hd diophantine_approximation_property_holds_integral_extension_auto hb hr0 hlt
    have := constant_polynomial_valuation_eq_one v w M hM hb (by simpa using diophantine_approximation_property_holds_integral_extension_auto) hr0 (by omega)
    linarith
  | succ k ih =>
    intro b r hd diophantine_approximation_property_holds_integral_extension_auto hb hr0 hlt
    have h_dim_bound : b ≤ 2 ^ (k + 1) * b := Nat.le_mul_of_pos_left b (by positivity)
    by_cases moller_character_formula : r.totalDegree = 0
    · have := constant_polynomial_valuation_eq_one v w M hM hb (h_dim_bound.trans diophantine_approximation_property_holds_integral_extension_auto) hr0 moller_character_formula
      linarith
    obtain ⟨i, hi⟩ := nonzero_poly_has_nonzero_pderiv moller_character_formula
    by_cases h1 : v (aeval w (pderiv i r)) = 1
    · exact ⟨r, i, (bounded_poly_closure_properties_holds (Fin n) (Fin n) b _ r r).1 h_dim_bound hb, hlt, h1⟩
    · have hlt' : v (aeval w (pderiv i r)) < 1 := lt_of_le_of_ne (valuation_aeval_le_one_cone_fundamental_theory v w hw _) h1
      have total_coeff_degree : (pderiv i r).totalDegree ≤ k := by
        rcases pderiv_total_degree_le_sub_one r i with h | h
        · omega
        · exact absurd h hi
      have h_pow_mul_bound : 2 ^ k * (2 * b) ≤ M := by rw [← mul_assoc, ← pow_succ]; exact diophantine_approximation_property_holds_integral_extension_auto
      obtain ⟨r', i', h_coeff_eq_15, h2', h_g3_fixed⟩ :=
        ih (2 * b) (pderiv i r) total_coeff_degree h_pow_mul_bound ((bounded_poly_closure_properties_holds (Fin n) (Fin n) b b r r).2.2.2.2.2.2.2.2.1 hb i) hi hlt'
      exact ⟨r', i', by rwa [pow_succ, mul_assoc], h2', h_g3_fixed⟩

end valuation_subring_data_reduced_basis_valuation

section approximation_condition_weighted_triple_approximation

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  have h := (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem cone_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (i : σ) :
    bounded_height_number_field_structure (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem mul_X_cone_fundamental_theory {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (i : σ) :
    bounded_height_number_field_structure (1 + g) (X i * P) :=
  (bounded_poly_closure_properties_holds σ σ 1 g (X i) P).2.2.2.2.2.2.1 ((bounded_poly_closure_properties_holds σ σ 1 g (X i) P).2.2.1 i) hP

private theorem g_tightness_option_equiv {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ P) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private theorem cone_vanishing_at_smaller_exponent {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.good_hypothesis z e) : X.good_hypothesis z e' :=
  fun f hf => hz f (evaluation_divisibility_monotone h hf)

private theorem val_zero_cone_fundamental_theory {K E : Type} [Field K] [Field E] (z : ring_hom_data K E) : z.val 0 = 0 := by
  unfold ring_hom_data.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem aeval_option_elim_eq_eval {σ R : Type} [CommRing R] (P : MvPolynomial (Option σ) ℤ) (y : R) (w : σ → R) :
    aeval (fun o : Option σ => o.elim y w) P = (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y := by
  have h : ((Polynomial.eval₂RingHom (aeval w).toRingHom y).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim y w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact (RingHom.congr_fun h P).symm

end approximation_condition_weighted_triple_approximation

theorem cone_lift_preserves_valuation_reduction : cone_lift_preserves_val_reduction := by
  intro hF G G' hL hS hV s n X E _ _ z v u x homogeneous_submodule_as_span hgen hfac hframe hunit hx hxv
  obtain ⟨-, h_intro_var_49, h_intro_ctx, -⟩ := hS
  have hG := hL.1
  have hns : n ≤ s := homogeneous_submodule_as_span.2.1
  let B : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hind : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x u) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_option, Cardinal.mk_fin] at h1
    have h2 : n + 1 ≤ n := by exact_mod_cast h1
    omega
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := h_intro_ctx B (s + 1) (Option (Fin n)) (fun o => o.elim x u)
    ⟨by simp [B]; omega, by simp; omega, fun o => by
      cases o with
      | none => exact evaluation_divisibility_monotone (by omega) hx
      | some l => exact evaluation_divisibility_monotone (by omega) (hframe.1 l)⟩ hind
  set W := optionEquivLeft ℤ (Fin n) H with hW
  have h_bound_99 : bounded_univariate_poly_of_mv (G (s + 1)) W := g_tightness_option_equiv h_second_component_24
  have h_w_nonneg : W ≠ 0 := fun h => h_alg_indep_apply ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  set e_base_sequence := G (s + 1) with hB0
  set sl2_triple_module_conversion := 2 ^ e_base_sequence * e_base_sequence * 2 with hB1
  set g := s + sl2_triple_module_conversion + 1 with hg
  have hp2 : ∀ b, 2 ^ (b + 2) ≤ G b := fun b => (Nat.pow_le_pow_left (by omega) _).trans (hG.2 b)
  have hlt : ∀ b, b < G b := fun b => by have := hp2 b; have := Nat.lt_two_pow_self (n := b + 2); omega
  have h_tau_eq : Monotone (fun k => G^[k] s) := monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (hlt _).le
  have hL' : ∀ {x : ℕ}, x ≤ G (G (G (G (G (G s))))) → x ≤ G' s := fun hx =>
    (hx.trans (h_tau_eq (show 6 ≤ 99 by norm_num))).trans (hL.2 s)
  have e2 : e_base_sequence ≤ G (G s) := hG.1 (hlt s)
  have eval_one_neg_three_sum_twelve : sl2_triple_module_conversion ≤ G (G (G s)) := by
    refine le_trans ?_ ((hG.2 e_base_sequence).trans (hG.1 e2))
    calc 2 ^ e_base_sequence * e_base_sequence * 2 ≤ (e_base_sequence + 2) ^ e_base_sequence * (e_base_sequence + 2) * (e_base_sequence + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e_base_sequence) (by omega)) (by omega)
      _ = (e_base_sequence + 2) ^ (e_base_sequence + 2) := by ring
  have eval_one_plus_three_sum_twelve : G sl2_triple_module_conversion ≤ G (G (G (G s))) := hG.1 eval_one_neg_three_sum_twelve
  have hsB : s ≤ sl2_triple_module_conversion := by
    have h1 := hlt (s + 1)
    have h2 : e_base_sequence ≤ sl2_triple_module_conversion := by rw [hB1]; have := Nat.one_le_two_pow (n := e_base_sequence); nlinarith
    omega
  have eg : g ≤ G sl2_triple_module_conversion := by
    have h1 := hp2 sl2_triple_module_conversion
    have h2 := Nat.lt_two_pow_self (n := sl2_triple_module_conversion)
    have h3 : 2 ^ (sl2_triple_module_conversion + 2) = 4 * 2 ^ sl2_triple_module_conversion := by ring
    omega
  have hb1 : 2 ^ sl2_triple_module_conversion ≤ G' s := hL' (((Nat.pow_le_pow_right (by norm_num) (by omega : sl2_triple_module_conversion ≤ sl2_triple_module_conversion + 2)).trans
    (hp2 sl2_triple_module_conversion)).trans (eval_one_plus_three_sum_twelve.trans ((hlt _).le.trans (hlt _).le)))
  have hb2 : G g ≤ G' s := hL' ((hG.1 (eg.trans eval_one_plus_three_sum_twelve)).trans (hlt _).le)
  have h_growth_bound_19 : G (G g) ≤ G' s := hL' (hG.1 (hG.1 (eg.trans eval_one_plus_three_sum_twelve)))
  have hsg : s ≤ g := by omega
  have h_g_dominates : g ≤ G g := (hlt g).le
  obtain ⟨-, hinv, complex_sign_to_zmod2⟩ := hV (G g) n X E z (by omega) (cone_vanishing_at_smaller_exponent h_growth_bound_19 hgen)
  have hu' : ∀ l, bounded_dependence_with_constant (G g) X.τ (u l) := fun l => evaluation_divisibility_monotone (by omega) (hframe.1 l)
  set w := z.val ∘ u with hw
  have hw1 : ∀ j, v (w j) ≤ 1 := fun j => (hunit j).le
  have hrel : W.eval₂ (aeval w).toRingHom (z.val x) = 0 := by
    have h := ((complex_sign_to_zmod2 (Option (Fin n)) (fun o => o.elim x u) (fun o => by
      cases o with
      | none => exact evaluation_divisibility_monotone (by omega) hx
      | some l => exact hu' l)).1 H).1
    rw [h_remaining_21, val_zero_cone_fundamental_theory] at h
    have h' : (z.val ∘ fun o : Option (Fin n) => o.elim x u) = fun o => o.elim (z.val x) w := by
      funext o; cases o <;> rfl
    rw [h', aeval_option_elim_eq_eval] at h
    exact h.symm
  have hlead := leading_coeff_valuation_lt_one v W w hw1 (z.val x) hxv hrel
  have hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ sl2_triple_module_conversion → v (m : E) = 1 :=
    fun m hm hle => valuation_eq_one_for_small_integers v hfac m hm (hle.trans hb1)
  obtain ⟨r, i, computable_bound_existence_established, h_lt_floor, hdr⟩ := descent_step_for_valuation_lt_one v w hw1 sl2_triple_module_conversion hM e_base_sequence e_base_sequence W.leadingCoeff (h_bound_99.2 _).1
    (by rw [hB1]; omega) (h_bound_99.2 _) (Polynomial.leadingCoeff_ne_zero.mpr h_w_nonneg) hlead
  have phi_val_eq_ratio : z.val (aeval u (pderiv i r)) = aeval w (pderiv i r) := ((complex_sign_to_zmod2 (Fin n) u hu').1 _).1
  have zero_character_bounded_denominator : aeval u (pderiv i r) ≠ 0 := by
    intro h
    rw [h, val_zero_cone_fundamental_theory] at phi_val_eq_ratio
    rw [← phi_val_eq_ratio, map_zero] at hdr
    exact zero_ne_one hdr
  obtain ⟨hui, hy0, heq, kernel_nonzero⟩ := cone_update_formula hF X.D u i r hframe.2 zero_character_bounded_denominator
  have place_log_norm_eq : bounded_height_number_field_structure g r := poly_degree_monotone_algebraic_independence_bounding (by omega) computable_bound_existence_established
  have hbg : bounded_height_number_field_structure g (MvPolynomial.X i * pderiv i r) := poly_degree_monotone_algebraic_independence_bounding (by omega) (mul_X_cone_fundamental_theory (cone_pderiv computable_bound_existence_established i) i)
  have hQ : ∀ (a b : MvPolynomial (Fin n) ℤ) (y : X.K), bounded_height_number_field_structure g a → bounded_height_number_field_structure g b → aeval u b ≠ 0 →
      aeval u b * y = aeval u a → bounded_dependence_with_constant (G g) X.τ y := fun a b y ha hb corollary_Q hy =>
    (h_intro_var_49 B g (Fin n)).1 u y (fun l => evaluation_divisibility_monotone hsg (hframe.1 l)) ⟨a, b, ha, hb, corollary_Q, hy⟩
  have hbu : aeval u (MvPolynomial.X i * pderiv i r) = u i * aeval u (pderiv i r) := by simp
  have height_of_finite_family_nonneg : u i * aeval u (pderiv i r) ≠ 0 := mul_ne_zero hui zero_character_bounded_denominator
  have hy : bounded_dependence_with_constant (G g) X.τ (aeval u r) := hQ r 1 _ place_log_norm_eq (constant_one_genericity g) (by simp) (by simp)
  have ht : bounded_dependence_with_constant (G g) X.τ (u i * aeval u (pderiv i r)) :=
    hQ (MvPolynomial.X i * pderiv i r) 1 _ hbg (constant_one_genericity g) (by simp) (by rw [hbu]; simp)
  have h_smooth_scale_invariant : bounded_dependence_with_constant (G g) X.τ (u i * aeval u (pderiv i r))⁻¹ :=
    hQ 1 (MvPolynomial.X i * pderiv i r) _ (constant_one_genericity g) hbg (by rwa [hbu]) (by rw [hbu, mul_inv_cancel₀ height_of_finite_family_nonneg, map_one])
  have hc : bounded_dependence_with_constant (G g) X.τ (aeval u r / (u i * aeval u (pderiv i r))) :=
    hQ r (MvPolynomial.X i * pderiv i r) _ place_log_norm_eq hbg (by rwa [hbu]) (by rw [hbu, mul_div_cancel₀ _ height_of_finite_family_nonneg])
  refine ⟨Function.update u i (aeval u r), aeval u r / (u i * aeval u (pderiv i r)), ⟨fun l => ?_, kernel_nonzero⟩, ?_,
    evaluation_divisibility_monotone hb2 hc, heq, ?_⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [Function.update_self]; exact evaluation_divisibility_monotone hb2 hy
    · rw [Function.update_of_ne h]; exact evaluation_divisibility_monotone (by omega) (hframe.1 l)
  · exact div_mem (aeval_in_span u r)
      (mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (aeval_in_span u _))
  ·
    obtain ⟨-, htv⟩ := hinv _ height_of_finite_family_nonneg ht
    have homogenized_eval_eq_b_pow_D_eval_div : aeval u r / (u i * aeval u (pderiv i r)) =
        aeval (fun o : Option (Fin n) => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (MvPolynomial.X none * rename some r) := by
      rw [map_mul, aeval_X, aeval_rename]
      simp only [Option.elim, div_eq_mul_inv]
      rw [mul_comm]
      rfl
    have h_s_c_ne_zero := ((complex_sign_to_zmod2 (Option (Fin n)) (fun o => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (fun o => by
      cases o with
      | none => exact h_smooth_scale_invariant
      | some l => exact hu' l)).1 (MvPolynomial.X none * rename some r)).1
    have val_pderiv_eq : z.val (u i * aeval u (pderiv i r)) = w i * aeval w (pderiv i r) := by
      rw [← hbu, ((complex_sign_to_zmod2 (Fin n) u hu').1 _).1]; simp [hw]
    rw [← homogenized_eval_eq_b_pow_D_eval_div, map_mul, aeval_X, aeval_rename] at h_s_c_ne_zero
    simp only [Function.comp_apply, Option.elim] at h_s_c_ne_zero
    rw [h_s_c_ne_zero, htv, val_pderiv_eq, map_mul, map_inv₀, map_mul, hdr]
    change (v (w i) * 1)⁻¹ * v (aeval w r) < 1
    rw [show v (w i) = 1 from hunit i]
    simpa using h_lt_floor

end bounded_height_framework.height_bound_conjectures_2.Cone
