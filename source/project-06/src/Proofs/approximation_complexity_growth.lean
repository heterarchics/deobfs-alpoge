module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
namespace size_bound_class
open MvPolynomial

variable {G : ℕ → ℕ}

private lemma integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

private lemma interpolant_integer_bounded {τ K : Type} [CommRing K] (y : τ → K) {k : ℕ} (m : ℤ) (hk : 1 ≤ k)
    (hm : m.natAbs + 1 ≤ 2 ^ k) : bounded_dependence_with_constant k y (m : K) := by
  classical
  refine ⟨X none - C m, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option τ) ℤ => p.coeff (Finsupp.single none 1)) h
    simp only [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; exact hk) (by rw [totalDegree_C]; omega))
  · have hs0 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hs : (X none - C m : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro a ha
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      simp only [not_or] at hc
      exact ha (by simp [Ne.symm hc.1, Ne.symm hc.2])
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [Finset.sum_pair hs0]
    simp only [coeff_sub, coeff_X, coeff_C]
    simpa [hs0, hs0.symm, add_comm] using hm

private lemma g_lower_bound_linear (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private lemma iterate_monotone_in_argument (hG : good_function_structure_probabilistic_independence_bounds G) {k k' : ℕ} (h : k ≤ k') (g : ℕ) : G^[k] g ≤ G^[k'] g :=
  hG.1.monotone_iterate_of_le_map ((Nat.le_add_right g 2).trans (g_lower_bound_linear hG g)) h

private lemma iterate_grow_monotone_number_field_approximation_and_witt_vectors {E : alg_indep_data_algebraic_independence_bounding} (hG : good_function_structure_probabilistic_independence_bounds G) {g k k' : ℕ} {x : E.K} (h : k ≤ k')
    (hx : bounded_dependence_with_constant (G^[k] g) E.y x) : bounded_dependence_with_constant (G^[k'] g) E.y x :=
  property_monotone_degree_transcendence_basis_existence_3_3 (iterate_monotone_in_argument hG h g) hx

private lemma approx_add_bounded_complexity_framework (hA : inverse_and_integer_relation_preservation G) {E : alg_indep_data_algebraic_independence_bounding} {g k : ℕ} {a b : E.K} (ha : bounded_dependence_with_constant (G^[k] g) E.y a)
    (hb : bounded_dependence_with_constant (G^[k] g) E.y b) : bounded_dependence_with_constant (G^[k + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

private lemma approx_mul_bounded_complexity_framework (hA : inverse_and_integer_relation_preservation G) {E : alg_indep_data_algebraic_independence_bounding} {g k : ℕ} {a b : E.K} (ha : bounded_dependence_with_constant (G^[k] g) E.y a)
    (hb : bounded_dependence_with_constant (G^[k] g) E.y b) : bounded_dependence_with_constant (G^[k + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

private lemma approx_inv_bounded_complexity_framework (hA : inverse_and_integer_relation_preservation G) {E : alg_indep_data_algebraic_independence_bounding} {g k : ℕ} {a : E.K} (ha : bounded_dependence_with_constant (G^[k] g) E.y a) :
    bounded_dependence_with_constant (G^[k + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

private lemma approx_small_integer (hG : good_function_structure_probabilistic_independence_bounds G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    bounded_dependence_with_constant (G^[1] g) E.y (m : E.K) := by
  have h := g_lower_bound_linear hG g
  refine interpolant_integer_bounded E.y m (by simp; omega) ?_
  have : 2 ^ (g + 2) ≤ 2 ^ G g := Nat.pow_le_pow_right (by norm_num) h
  simp only [Function.iterate_one]
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := g)
  omega

private lemma approx_multiset_product (hA : inverse_and_integer_relation_preservation G) (hG : good_function_structure_probabilistic_independence_bounds G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, bounded_dependence_with_constant g E.y (w l)) (S : Multiset ι) :
    bounded_dependence_with_constant (G^[Multiset.card S + 1] g) E.y (S.map w).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using approx_small_integer hG E (g := g) 1 Nat.one_le_two_pow
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact approx_mul_bounded_complexity_framework hA (iterate_grow_monotone_number_field_approximation_and_witt_vectors hG (k := 0) (by omega) (hw a)) ih

private lemma approx_finset_sum_bounded_complexity_framework (hA : inverse_and_integer_relation_preservation G) (hG : good_function_structure_probabilistic_independence_bounds G) {E : alg_indep_data_algebraic_independence_bounding} {g T : ℕ} (hT : 1 ≤ T) {α : Type}
    (s : Finset α) (f : α → E.K) (hf : ∀ a ∈ s, bounded_dependence_with_constant (G^[T] g) E.y (f a)) :
    bounded_dependence_with_constant (G^[T + s.card] g) E.y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iterate_grow_monotone_number_field_approximation_and_witt_vectors hG hT (approx_small_integer hG E (g := g) 0 (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact approx_add_bounded_complexity_framework hA (iterate_grow_monotone_number_field_approximation_and_witt_vectors hG (by omega) (hf a (by simp)))
      (ih fun b hb => hf b (by simp [hb]))

private lemma approx_mv_polynomial_eval (hA : inverse_and_integer_relation_preservation G) (hG : good_function_structure_probabilistic_independence_bounds G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, bounded_dependence_with_constant g E.y (w l)) (P : MvPolynomial ι ℤ) (hP : main_estimates_and_descent g P) :
    bounded_dependence_with_constant (G^[g + 2 + 2 ^ g] g) E.y (aeval w P) := by
  classical
  have hcard : P.support.card ≤ 2 ^ g := by
    have := Finset.card_nsmul_le_sum P.support (fun a => (P.coeff a).natAbs) 1
      (fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans hP.2
  rw [aeval_def, eval₂_eq]
  refine iterate_grow_monotone_number_field_approximation_and_witt_vectors hG (by omega) (approx_finset_sum_bounded_complexity_framework hA hG (T := g + 2) (by omega) _ _ fun d hd => ?_)
  have H_product_rule : ∏ i ∈ d.support, w i ^ d i = (d.toMultiset.map w).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp [Finsupp.count_toMultiset]
  have total_coeff_degree : Multiset.card d.toMultiset ≤ g := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hd).trans hP.1
  have hc : (P.coeff d).natAbs ≤ 2 ^ g :=
    (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hP.2
  rw [H_product_rule, eq_intCast]
  exact approx_mul_bounded_complexity_framework hA (k := g + 1) (iterate_grow_monotone_number_field_approximation_and_witt_vectors hG (by omega) (approx_small_integer hG E _ hc))
    (iterate_grow_monotone_number_field_approximation_and_witt_vectors hG (by omega) (approx_multiset_product hA hG w hw _))

private lemma approx_matrix_determinant (hA : inverse_and_integer_relation_preservation G) (hG : good_function_structure_probabilistic_independence_bounds G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι E.K) (hcard : Fintype.card ι ≤ g) (hM : ∀ i j, bounded_dependence_with_constant g E.y (M i j)) :
    bounded_dependence_with_constant (G^[g + 2 + g.factorial] g) E.y M.det := by
  rw [Matrix.det_apply']
  refine iterate_grow_monotone_number_field_approximation_and_witt_vectors hG ?_ (approx_finset_sum_bounded_complexity_framework hA hG (T := g + 2) (by omega) _ _ fun σ _ => ?_)
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.add_le_add_left (Nat.factorial_le hcard) _
  · have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs ≤ 2 ^ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Nat.one_le_two_pow]
    rw [Finset.prod_eq_multiset_prod]
    refine approx_mul_bounded_complexity_framework hA (k := g + 1) (iterate_grow_monotone_number_field_approximation_and_witt_vectors hG (by omega) (approx_small_integer hG E _ hs))
      (iterate_grow_monotone_number_field_approximation_and_witt_vectors hG ?_ (approx_multiset_product hA hG (fun i => M (σ i) i) (fun i => hM _ _) _))
    show Finset.univ.card + 1 ≤ g + 1
    rw [Finset.card_univ]
    omega

private lemma count_scaled (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : g + 4 + 2 ^ g ≤ G^[99] g ∧ g + 2 + g.factorial ≤ G^[99] g := by
  have h2 : G (G g) ≤ G^[99] g := iterate_monotone_in_argument hG (k := 2) (by norm_num) g
  have h1 := g_lower_bound_linear hG (G g)
  have h0 := hG.2 g
  have hq : (g + 2) ^ (g + 2) = (g + 2) ^ g * (g + 2) ^ 2 := pow_add _ _ _
  have hp : 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
  have hf : g.factorial ≤ (g + 2) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) _)
  have hg := Nat.lt_two_pow_self (n := g)
  have hB : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have from_membership : (g + 2) ^ 2 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.le_mul_of_pos_left _ hB
  have transfer_prop_a : (g + 2) ^ g * 4 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  generalize (g + 2) ^ g * (g + 2) ^ 2 = U at *
  generalize (g + 2) ^ g = B at *
  generalize 2 ^ g = T at *
  constructor <;> nlinarith

theorem base_case_preservation_result : base_case_preserves_bounded_complexity_framework := by
  intro G G' left_kernel_of_one_minus_eps hA
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hfin : ∀ {E : alg_indep_data_algebraic_independence_bounding} {g k : ℕ} {x : E.K}, k ≤ G^[99] g → bounded_dependence_with_constant (G^[k] g) E.y x →
      bounded_dependence_with_constant (G' g) E.y x :=
    fun hk hx => property_monotone_degree_transcendence_basis_existence_3_3 ((iterate_monotone_in_argument hG hk _).trans (left_kernel_of_one_minus_eps.2 _)) hx
  intro E g ι
  constructor
  · rintro w x hw ⟨a, b, ha, hb, corollary_Q, hab⟩
    have hx : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ corollary_Q, one_mul]
    rw [hx]
    refine hfin (k := g + 2 + 2 ^ g + 2) (by have := (count_scaled hG g).1; omega) ?_
    exact approx_mul_bounded_complexity_framework hA (iterate_grow_monotone_number_field_approximation_and_witt_vectors hG (by omega) (approx_mv_polynomial_eval hA hG w hw a ha))
      (approx_inv_bounded_complexity_framework hA (approx_mv_polynomial_eval hA hG w hw b hb))
  · intro _ _ M hcard hM
    exact hfin (count_scaled hG g).2 (approx_matrix_determinant hA hG M hcard hM)

end size_bound_class
end bounded_height_framework.V.algebraic_independence_bounding
