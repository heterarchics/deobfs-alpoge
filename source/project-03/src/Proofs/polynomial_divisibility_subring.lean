module
public import Proofs.algebra_map_adjoin
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem theta_zero_equals_one_in_localized_ring : is_polynomial_of_degree 0 (1 : mv_polynomial_over_mv g) := by
  simpa using degree_algebraMap_eq_zero (g := g) 1

private theorem divisibility_of_zero_in_localized_ring (d : ℕ) : is_d_integral_element d (0 : fraction_ring_of_integral_domain g) :=
  ⟨0, 0, 1, one_ne_zero, zero_element_has_degree_zero_in_localized_ring _, theta_zero_equals_one_in_localized_ring, by rw [zero_mul, map_zero]⟩

private theorem divisibility_finset_sum_simultaneous_vanishing_lift {ι : Type*} (t : Finset ι) {d : ℕ} {x : ι → fraction_ring_of_integral_domain g}
    (hx : ∀ i ∈ t, is_d_integral_element d (x i)) : is_d_integral_element d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact divisibility_of_zero_in_localized_ring d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private def polynomial_divisibility_subring (g : ℕ) : Subring (Polynomial (fraction_ring_of_integral_domain g)) where
  carrier := {P | ∀ n, is_d_integral_element n (P.coeff n)}
  mul_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_mul]
    refine divisibility_finset_sum_simultaneous_vanishing_lift _ fun p hp => ?_
    have h := (hP p.1).mul (hQ p.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at h
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 := algebra_map_preserves_degree_gaussian_theta_transformations (g := g) theta_zero_equals_one_in_localized_ring
      rwa [map_one] at h1
    · exact divisibility_of_zero_in_localized_ring n
  add_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_add]
    exact (hP n).add (hQ n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact divisibility_of_zero_in_localized_ring n
  neg_mem' {P} hP n := by
    rw [Polynomial.coeff_neg]
    have h := (hP n).degree_pred_scalar_mul (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

private theorem mem_polynomial_divisibility_subring_iff {P : Polynomial (fraction_ring_of_integral_domain g)} :
    P ∈ polynomial_divisibility_subring g ↔ ∀ n, is_d_integral_element n (P.coeff n) :=
  ⟨fun h => h, fun h => h⟩

private theorem monomial_in_divisibility_subring {k : ℕ} {c : fraction_ring_of_integral_domain g} (hc : is_d_integral_element k c) :
    Polynomial.C c * Polynomial.X ^ k ∈ polynomial_divisibility_subring g := mem_polynomial_divisibility_subring_iff.mpr fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact hc
  · exact divisibility_of_zero_in_localized_ring n

private theorem aeval_preserves_divisibility_subring {σ : Type*} {f : σ → Polynomial (fraction_ring_of_integral_domain g)}
    (hf : ∀ i, f i ∈ polynomial_divisibility_subring g) (p : MvPolynomial σ ℤ) : aeval f p ∈ polynomial_divisibility_subring g := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (hf i)

private theorem eval_one_zero_implies_zero {P : Polynomial (fraction_ring_of_integral_domain g)}
    (hP : P ∈ polynomial_divisibility_subring g) (h : P.eval 1 = 0) : P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  have hz := is_d_integral_element.kernel_coefficients_vanish (fun d _ => mem_polynomial_divisibility_subring_iff.mp hP d) h
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < P.natDegree + 1
  · exact hz n (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem aeval_commutes_ring_hom {σ K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (p : MvPolynomial σ ℤ) : aeval (fun i => f (v i)) p = f (aeval v p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

private theorem aeval_composition_identity {σ K : Type*} [CommRing K] (c : σ → ℤ) (v : σ → K) (p : MvPolynomial σ ℤ) :
    aeval v (aeval (fun i => C (c i) * X i) p) = aeval (fun i => (c i : K) * v i) p := by
  rw [show aeval (fun i => C (c i) * X i) p = bind₁ (fun i => C (c i) * X i) p from rfl, aeval_bind₁]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp

private theorem aeval_natDegree_bound {σ R : Type*} [CommRing R] {f : σ → Polynomial R} {K : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ K) (p : MvPolynomial σ ℤ) : (aeval f p).natDegree ≤ p.totalDegree * K := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast, Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i * K :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * K := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * K := Nat.mul_le_mul_right _ (le_totalDegree hm)

private theorem weight_dvd_evaluation
    (o : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) :
    is_d_integral_element (option_sum_to_nat_simultaneous_vanishing_lift g M o) (algebra_map_option_sum g M o) := by
  rcases o with _ | a | f | E
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_algebraMap_eq_zero _)
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_generator M a)
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (frame_element_has_degree_bound M f)
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_relation_element M E)

private theorem height_monotone_simultaneous_vanishing_lift {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : main_estimates_and_descent a P) :
    main_estimates_and_descent b P :=
  (bounded_poly_closure_properties_holds σ σ a b P 0).1 h hP

private theorem height_of_variable_simultaneous_vanishing_lift {σ : Type} (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private theorem natCast_isDiv {σ : Type} {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : main_estimates_and_descent a (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ a a 0 0).2.2.2.1 m h

private theorem height_of_product_simultaneous_vanishing_lift {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (hQ : main_estimates_and_descent b Q) :
    main_estimates_and_descent (a + b) (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_of_aeval {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, main_estimates_and_descent b (f i)) : main_estimates_and_descent (a + a * b) (aeval f P) :=
  (bounded_poly_closure_properties_holds σ τ a b P 0).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem height_of_finset_sum_simultaneous_vanishing_lift {σ ι : Type} {a : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, main_estimates_and_descent a (f i)) : main_estimates_and_descent (a + t.card) (∑ i ∈ t, f i) :=
  ((bounded_poly_closure_properties_holds σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {z : K} {a b : ℕ} (h : bounded_dependence_with_constant a y z)
    (hab : a ≤ b) : bounded_dependence_with_constant b y z := by
  obtain ⟨H, hH, h_second_component_15, h_coeff_degree_2⟩ := h
  exact ⟨H, hH, height_monotone_simultaneous_vanishing_lift hab h_second_component_15, h_coeff_degree_2⟩

private theorem polynomial_bound_by_power_simultaneous_vanishing_lift (L : ℕ) (hL : 7 ≤ L) :
    L + L * ((L * L + 1 + L * L) * L + 1) ≤ (L + 2) ^ (L + 2) ∧
      (L * L + 1) * (L * L + 1) + (L * L + 1 + L * L) * (L * L + 1) * (L * L + 1) + 1 + (L * L + 1) ≤
        (L + 2) ^ (L + 2) := by
  have h7 : (L + 2) ^ 7 ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 7 := ⟨L - 7, by omega⟩
  constructor <;> refine le_trans ?_ h7 <;> ring_nf <;> nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7)]

theorem decomposition_vanishing_and_bound {G : ℕ → ℕ} (hS : approximation_condition_weighted_triple_approximation G) (hG : good_function_structure_probabilistic_independence_bounds G) (E : alg_indep_data_algebraic_independence_bounding) (ψ : fraction_ring_of_integral_domain g →+* E.K) {s : ℕ}
    (hs : g + M ≤ s) (hw : E.good_tuple_structure_truncated_gauge_approximation s fun o => ψ (algebra_map_option_sum g M o)) {x : fraction_ring_of_integral_domain g}
    (hx : x ∈ subfield_closure_from_range g M) (hxs : bounded_dependence_with_constant s E.y (ψ x)) {D : ℕ} {xs : ℕ → fraction_ring_of_integral_domain g}
    (hxd : ∀ d, is_d_integral_element d (xs d) ∧ xs d ∈ subfield_closure_from_range g M) (hsum : x = ∑ d ∈ Finset.range D, xs d) :
    (∀ d < D, G^[4] s ≤ d → xs d = 0) ∧ ∀ d < D, bounded_dependence_with_constant (G^[4] s) E.y (ψ (xs d)) := by
  classical
  obtain ⟨⟨-, h_intro_var_52, -, -, h_extra_param, -⟩, -⟩ := hS
  have hs1 : 1 ≤ s := by
    have h := hw.2.1
    rw [Fintype.card_option] at h
    omega
  set L := G s with hL
  have h_decomposition : (s + 2) ^ (s + 2) ≤ L := hG.2 s
  have h_exp_lower_bound_2 : 27 ≤ L := by
    have h3 : 27 ≤ (s + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_decomposition)
  have term_juztjx : (L + 2) ^ (L + 2) ≤ G^[2] s := hG.2 L
  have h_iterate_lt : G^[2] s < G^[3] s := good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG (G^[2] s)
  have h_iter_lt : G^[3] s < G^[4] s := good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG (G^[3] s)
  have h_reg_cond : L * L ≤ (L + 2) ^ (L + 2) := by
    calc L * L ≤ (L + 2) ^ 2 := by nlinarith
      _ ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsL : s ≤ G^[2] s := (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG s).le.trans ((Nat.le_mul_self L).trans (h_reg_cond.trans term_juztjx))
  set m0 := L * L with hm0
  have hK : dimension_formula_g g + g + 2 ≤ L := by
    have hgs : g ≤ s := by omega
    have h1 : g * (g + 1) / 2 ≤ s * (s + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hgs (by omega))
    have h2 : s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ (s + 2) := by
      calc s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ 3 := by ring_nf; nlinarith
        _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold dimension_formula_g
    generalize g * (g + 1) / 2 = q at h1 ⊢
    generalize s * (s + 1) = r at h1 h2
    generalize (s + 2) ^ (s + 2) = e at h2 h_decomposition
    omega
  have hwt : ∀ o, option_sum_to_nat_simultaneous_vanishing_lift g M o ≤ L := by
    rintro (_ | _ | _ | _) <;> simp only [option_sum_to_nat_simultaneous_vanishing_lift, Option.elim, Sum.elim] <;> omega
  set w := algebra_map_option_sum g M with h_w_def
  set W : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) → E.K := fun o => ψ (w o)
    with h_weight_def
  have h_psi_in_gen : ψ x ∈ gen W := by
    have hle : subfield_closure_from_range g M ≤ (gen W).toSubfield.comap ψ :=
      Subfield.closure_le.mpr (by
        rintro _ ⟨o, rfl⟩
        exact Subfield.mem_comap.mpr (IntermediateField.subset_adjoin ℚ (Set.range W) ⟨o, rfl⟩))
    exact hle hx
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := h_extra_param E s _ W (ψ x) hw hxs h_psi_in_gen
  have hW : ∀ p : MvPolynomial _ ℤ, aeval W p = ψ (aeval w p) := fun p => aeval_commutes_ring_hom ψ w p
  have b_zero_eq : aeval w b ≠ 0 := fun h => corollary_Q (by rw [hW, h, map_zero])
  have hab' : aeval w b * x = aeval w a := ψ.injective (by rw [map_mul, ← hW, ← hW, hab])
  set lift : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) → Polynomial (fraction_ring_of_integral_domain g) :=
    fun o => Polynomial.C (w o) * Polynomial.X ^ option_sum_to_nat_simultaneous_vanishing_lift g M o with h_poly_def_2
  have hlift : ∀ o, lift o ∈ polynomial_divisibility_subring g := fun o =>
    monomial_in_divisibility_subring (weight_dvd_evaluation o)
  have forall_poly_fraction_ring : ∀ (t : fraction_ring_of_integral_domain g) (p : MvPolynomial _ ℤ),
      (aeval lift p).eval t = aeval (fun o => w o * t ^ option_sum_to_nat_simultaneous_vanishing_lift g M o) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom]
    refine (aeval_commutes_ring_hom (Polynomial.evalRingHom t) lift p).symm.trans ?_
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_poly_def_2]
  have eval_one_eq_aeval_w : ∀ p : MvPolynomial _ ℤ, (aeval lift p).eval 1 = aeval w p := fun p => by
    rw [forall_poly_fraction_ring]
    simp only [one_pow, mul_one]
  set exp_bound_exponential_bounds_separability_subfields : Polynomial (fraction_ring_of_integral_domain g) := ∑ d ∈ Finset.range D, Polynomial.C (xs d) * Polynomial.X ^ d with poly_def
  have h_pow_bound_11 : exp_bound_exponential_bounds_separability_subfields ∈ polynomial_divisibility_subring g := sum_mem fun d _ => monomial_in_divisibility_subring (hxd d).1
  have h_eval_one : exp_bound_exponential_bounds_separability_subfields.eval 1 = x := by simp [exp_bound_exponential_bounds_separability_subfields, hsum, Polynomial.eval_finsetSum]
  have H_product_rule : exp_bound_exponential_bounds_separability_subfields * aeval lift b = aeval lift a := by
    have h0 := eval_one_zero_implies_zero
      (sub_mem (mul_mem h_pow_bound_11 (aeval_preserves_divisibility_subring hlift b)) (aeval_preserves_divisibility_subring hlift a))
      (by rw [Polynomial.eval_sub, Polynomial.eval_mul, h_eval_one, eval_one_eq_aeval_w, eval_one_eq_aeval_w, mul_comm, hab', sub_self])
    exact sub_eq_zero.mp h0
  have h_degree_bound_2 : ∀ o, (lift o).natDegree ≤ L := fun o => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hwt o)
  have auxiliary_result : (aeval lift a).natDegree ≤ m0 := (aeval_natDegree_bound h_degree_bound_2 a).trans (Nat.mul_le_mul_right _ ha.1)
  have h_choice_5 : (aeval lift b).natDegree ≤ m0 := (aeval_natDegree_bound h_degree_bound_2 b).trans (Nat.mul_le_mul_right _ hb.1)
  have hB0 : aeval lift b ≠ 0 := fun h => b_zero_eq (by rw [← eval_one_eq_aeval_w, h, Polynomial.eval_zero])
  have nat_deg_le : exp_bound_exponential_bounds_separability_subfields.natDegree ≤ m0 := by
    by_cases hX : exp_bound_exponential_bounds_separability_subfields = 0
    · rw [hX, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have h := Polynomial.natDegree_mul hX hB0
      rw [H_product_rule] at h
      omega
  have hcoeff : ∀ d < D, exp_bound_exponential_bounds_separability_subfields.coeff d = xs d := by
    intro d hd
    simp [exp_bound_exponential_bounds_separability_subfields, Polynomial.finsetSum_coeff, hd]
  have h_pow_bound_7 : ∀ d, m0 < d → exp_bound_exponential_bounds_separability_subfields.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun d hd term_mrmovy => by rw [← hcoeff d hd]; exact h_pow_bound_7 d (by omega), fun d hd => ?_⟩
  by_cases hdn : m0 < d
  · rw [← hcoeff d hd, h_pow_bound_7 d hdn, map_zero]
    refine ⟨X none, X_ne_zero _, height_monotone_simultaneous_vanishing_lift (by omega) (height_of_variable_simultaneous_vanishing_lift none), by simp⟩
  push Not at hdn
  have : CharZero (fraction_ring_of_integral_domain g) := RingHom.charZero ψ
  set n := m0 + 1 with hn
  set T := m0 + 1 + m0 with hT
  set B := aeval lift b with hB
  set S := (Finset.range T).filter (fun t : ℕ => B.eval (t : fraction_ring_of_integral_domain g) ≠ 0) with h_s_def_2
  have h_encard_le_card : n ≤ S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun t : ℕ => B.eval (t : fraction_ring_of_integral_domain g) ≠ 0)
    have h2 : ((Finset.range T).filter (fun t : ℕ => ¬ B.eval (t : fraction_ring_of_integral_domain g) ≠ 0)).card ≤ m0 := by
      calc _ ≤ B.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun t : ℕ => (t : fraction_ring_of_integral_domain g))
              (fun t ht => by
                rw [Finset.mem_coe, Finset.mem_filter, not_not] at ht
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB0, Polynomial.IsRoot.def]
                exact ht.2)
              (fun t _ t' _ h => Nat.cast_injective h)
        _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
        _ ≤ B.natDegree := Polynomial.card_roots' _
        _ ≤ m0 := h_choice_5
    rw [Finset.card_range, ← h_s_def_2] at h1
    omega
  obtain ⟨S', subset_card, h_card_lt_pow⟩ := Finset.exists_subset_card_eq h_encard_le_card
  set s_component : Fin n → ℕ := fun i => S'.orderEmbOfFin h_card_lt_pow i with height_one_spectrum_of_maximal
  have s_component_injective : Function.Injective s_component := (S'.orderEmbOfFin h_card_lt_pow).injective
  have s_component_mem_s : ∀ i, s_component i ∈ S := fun i => subset_card (Finset.orderEmbOfFin_mem S' h_card_lt_pow i)
  have h_component_lt_t : ∀ i, s_component i < T := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (s_component_mem_s i)).1
  have h_eval_ne_zero_11 : ∀ i, B.eval (s_component i : fraction_ring_of_integral_domain g) ≠ 0 := fun i => (Finset.mem_filter.mp (s_component_mem_s i)).2
  have mv_poly_bound : ∀ (t : ℕ) (p : MvPolynomial _ ℤ),
      aeval W (aeval (fun o => C ((t : ℤ) ^ option_sum_to_nat_simultaneous_vanishing_lift g M o) * X o) p) = ψ ((aeval lift p).eval (t : fraction_ring_of_integral_domain g)) := by
    intro t p
    rw [aeval_composition_identity, forall_poly_fraction_ring, ← aeval_commutes_ring_hom]
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [h_weight_def, mul_comm]
  have h_nonvanishing_8 : ∀ t < T, ∀ o, ((t : ℤ) ^ option_sum_to_nat_simultaneous_vanishing_lift g M o).natAbs ≤ 2 ^ (T * L) := by
    intro t ht o
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc t ^ option_sum_to_nat_simultaneous_vanishing_lift g M o ≤ T ^ L :=
          (Nat.pow_le_pow_left ht.le _).trans (Nat.pow_le_pow_right (by omega) (hwt o))
      _ ≤ (2 ^ T) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (T * L) := (pow_mul _ _ _).symm
  have bounded_height_poly : ∀ t < T, ∀ p : MvPolynomial _ ℤ, main_estimates_and_descent L p →
      main_estimates_and_descent (G^[2] s) (aeval (fun o => C ((t : ℤ) ^ option_sum_to_nat_simultaneous_vanishing_lift g M o) * X o) p) := by
    intro t ht p hp
    have h1 := height_of_aeval hp _ fun o => height_of_product_simultaneous_vanishing_lift (natCast_isDiv (h_nonvanishing_8 t ht o)) (height_of_variable_simultaneous_vanishing_lift o)
    exact height_monotone_simultaneous_vanishing_lift ((polynomial_bound_by_power_simultaneous_vanishing_lift L (by omega)).1.trans term_juztjx) h1
  have hxt : ∀ i, bounded_dependence_with_constant (G^[3] s) E.y (ψ (exp_bound_exponential_bounds_separability_subfields.eval (s_component i : fraction_ring_of_integral_domain g))) := by
    intro i
    have hq : bounded_rational_expression (G^[2] s) W (ψ (exp_bound_exponential_bounds_separability_subfields.eval (s_component i : fraction_ring_of_integral_domain g))) := by
      refine ⟨_, _, bounded_height_poly _ (h_component_lt_t i) a ha, bounded_height_poly _ (h_component_lt_t i) b hb, ?_, ?_⟩
      · rw [mv_poly_bound]
        exact (map_ne_zero ψ).mpr (h_eval_ne_zero_11 i)
      · rw [mv_poly_bound, mv_poly_bound, ← map_mul, ← Polynomial.eval_mul, mul_comm, H_product_rule]
    exact (h_intro_var_52 E (G^[2] s) _).1 W _ (fun l => approx_bound_monotone_degree (hw.2.2 l) hsL) hq
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => (s_component i : ℤ) with hV
  have h_det_ne_zero_4 : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => s_component_injective (by exact_mod_cast h)
  have h_p_divides : ∀ i k, |V i k| ≤ 2 ^ (T * n) := by
    intro i k
    rw [hV, Matrix.vandermonde_apply]
    have h : s_component i ^ (k : ℕ) ≤ 2 ^ (T * n) :=
      calc s_component i ^ (k : ℕ) ≤ T ^ n := (Nat.pow_le_pow_left (h_component_lt_t i).le _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
        _ ≤ (2 ^ T) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (T * n) := (pow_mul _ _ _).symm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have matrix_bound : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i k, |A i k| ≤ 2 ^ (T * n)) →
      A.det.natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro A hA
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    have h' : A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := by exact_mod_cast h
    calc A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := h'
      _ ≤ (2 ^ n) ^ n * (2 ^ (T * n)) ^ n :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (n * n + T * n * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have h_adjugate_bound_2 : ∀ j i, (V.adjugate j i).natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine matrix_bound _ fun i' k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · exact h_p_divides _ _
  set h_matrix_v : Matrix (Fin n) (Fin n) E.K := (Int.castRingHom E.K).mapMatrix V with hVK
  set pair_to_fin2 : Fin n → E.K := fun k => ψ (exp_bound_exponential_bounds_separability_subfields.coeff k) with h_s_c_ne_zero
  set eval_option_sum : Fin n → E.K := fun i => ψ (exp_bound_exponential_bounds_separability_subfields.eval (s_component i : fraction_ring_of_integral_domain g)) with eval_def_eq
  have h_eval_sum_eq : eval_option_sum = h_matrix_v.mulVec pair_to_fin2 := by
    funext i
    simp only [eval_def_eq, Matrix.mulVec, dotProduct, hVK, RingHom.mapMatrix_apply, Matrix.map_apply, hV,
      Matrix.vandermonde_apply, h_s_c_ne_zero]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by omega), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have v_le_bound_expr : h_matrix_v.adjugate.mulVec eval_option_sum = h_matrix_v.det • pair_to_fin2 := by
    rw [h_eval_sum_eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have adjugate_map_eq : h_matrix_v.adjugate = (Int.castRingHom E.K).mapMatrix V.adjugate := (RingHom.map_adjugate _ _).symm
  have det_ne_zero_3 : h_matrix_v.det = (V.det : E.K) := (RingHom.map_det _ _).symm
  set j : Fin n := ⟨d, by omega⟩ with hj
  have hq : bounded_rational_expression (G^[3] s) eval_option_sum (ψ (xs d)) := by
    refine ⟨∑ i : Fin n, C (V.adjugate j i) * X i, C V.det, ?_, ?_, ?_, ?_⟩
    · have h := height_of_finset_sum_simultaneous_vanishing_lift (a := n * n + T * n * n + 1) Finset.univ
        (fun i : Fin n => (C (V.adjugate j i) * X i : MvPolynomial (Fin n) ℤ))
        fun i _ => height_of_product_simultaneous_vanishing_lift (natCast_isDiv (h_adjugate_bound_2 j i)) (height_of_variable_simultaneous_vanishing_lift i)
      refine height_monotone_simultaneous_vanishing_lift ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact (polynomial_bound_by_power_simultaneous_vanishing_lift L (by omega)).2.trans (term_juztjx.trans h_iterate_lt.le)
    · refine height_monotone_simultaneous_vanishing_lift ?_ (natCast_isDiv (matrix_bound V h_p_divides))
      have := (polynomial_bound_by_power_simultaneous_vanishing_lift L (by omega)).2
      exact ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ n)).trans (this.trans (term_juztjx.trans h_iterate_lt.le))
    · rw [aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr h_det_ne_zero_4
    · have h := congrFun v_le_bound_expr j
      rw [adjugate_map_eq, det_ne_zero_3] at h
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, h_s_c_ne_zero, eq_intCast] at h
      rw [aeval_C, map_sum, eq_intCast, ← hcoeff d hd]
      simp only [map_mul, aeval_X, eq_intCast, map_intCast]
      have h_j_def : (j : ℕ) = d := rfl
      rw [h_j_def] at h
      exact h.symm
  exact (h_intro_var_52 E (G^[3] s) (Fin n)).1 eval_option_sum _ hxt hq

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
