module
public import Proofs.valuation_agreement_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 Polynomial IntermediateField Module

namespace tower_bounds_and_valuations

theorem tower_succ_base (k b : ℕ) : iterated_double_exponential (k + 1) b = 2 ^ iterated_double_exponential k b := by
  rw [iterated_double_exponential, iterated_double_exponential, Function.iterate_succ_apply']

theorem tower_zero_base (b : ℕ) : iterated_double_exponential 0 b = b + 1 := rfl

theorem tower_monotone_in_second_arg (k : ℕ) : Monotone (iterated_double_exponential k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem tower_two_lower_bound (b : ℕ) : 4 * (b + 1) ^ 2 ≤ iterated_double_exponential 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ iterated_double_exponential 2 b := by
    rw [tower_succ_base, tower_succ_base, tower_zero_base]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem tower_four_lower_bound (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ iterated_double_exponential 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ iterated_double_exponential 2 b := le_trans (by simp only [e]; nlinarith) (tower_two_lower_bound b)
  have h1 : b * e ≤ iterated_double_exponential 3 b := by
    rw [tower_succ_base]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [tower_succ_base]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem tower_four_to_five_gap {x b : ℕ} (h : x ≤ iterated_double_exponential 4 b) : x ≤ iterated_double_exponential 5 b - 1 := by
  have : iterated_double_exponential 4 b < iterated_double_exponential 5 b := by rw [tower_succ_base]; exact Nat.lt_two_pow_self
  omega

theorem tower_five_minus_one_identity (b : ℕ) : tower_function_3 (iterated_double_exponential 5 b - 1) = tower_function_8 b := by
  have : 0 < iterated_double_exponential 5 b := by rw [tower_succ_base]; positivity
  rw [tower_function_3, tower_function_8, show iterated_double_exponential 3 (iterated_double_exponential 5 b - 1) = (fun x => 2 ^ x)^[3] (iterated_double_exponential 5 b) by
    rw [iterated_double_exponential, Nat.sub_add_cancel this], iterated_double_exponential, iterated_double_exponential, ← Function.iterate_add_apply]

theorem adjoin_finrank_bound_tower_bounds_and_valuations {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem minpoly_degree_bound_bounded_complexity_framework_2 {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))

theorem charpoly_splits_over_embeddings {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp

theorem tower_self_bound (k x : ℕ) : x ≤ iterated_double_exponential k x := by
  induction k with
  | zero => rw [tower_zero_base]; omega
  | succ k ih => rw [tower_succ_base]; exact ih.trans Nat.lt_two_pow_self.le

theorem monic_poly_coeff_formula_tower_bounds_and_valuations {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem monic_poly_is_monic_tower_bounds_and_valuations {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem scaled_roots_polynomial_coefficients {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp

section House
variable {X : ℕ} (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) (hX : 2 ≤ X)
include h_height_axiom hX

theorem valuation_monotone_tower_bounds_and_valuations {s a b : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (hab : a ≤ b) : bounded_growth_embeddings X b y :=
  (h_height_axiom s X a b y 0 hX).1 h hab

theorem add_polynomial_evaluation_and_degree_bounds {s a b : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') :
    bounded_growth_embeddings X (max a b + 1) (y + y') :=
  (h_height_axiom s X a b y y' hX).2.2.1 h h'

theorem mul_polynomial_evaluation_and_degree_bounds {s a b : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') : bounded_growth_embeddings X (a + b) (y * y') :=
  (h_height_axiom s X a b y y' hX).2.2.2.1 h h'

theorem valuation_of_integer_bounded_tower_bounds_and_valuations {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : bounded_growth_embeddings X b (n : integral_closure_of_poly_in_alg_closure s) := by
  have hS : MainHypothesis X b (MvPolynomial.C n : mv_poly_over_int s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, h0]
    · rw [mv_polynomial_l1_norm_polynomial_l1_norm_height, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (h_height_axiom s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem valuation_of_variable_tower_bounds_and_valuations {s : ℕ} (j : Fin s) : bounded_growth_embeddings X 1 (derivation_restrict_to_int (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) := by
  have hS : MainHypothesis X 1 (MvPolynomial.X j : mv_poly_over_int s) := by
    refine ⟨by simp, ?_⟩
    simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, MvPolynomial.support_X]
    omega
  exact (h_height_axiom s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem valuation_sum_finsupp {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → integral_closure_of_poly_in_alg_closure s) (h : ∀ k ∈ u, bounded_growth_embeddings X a (f k)) :
    bounded_growth_embeddings X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (add_polynomial_evaluation_and_degree_bounds h_height_axiom hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem root_lifting_integral_closure_tower_bounds_and_valuations (hr_applied : root_factorization_lift) {s : ℕ} (q : Polynomial (integral_closure_of_poly_in_alg_closure s)) (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := hr_applied s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem iterated_double_exponential_monotone (k j b : ℕ) : iterated_double_exponential k b ≤ iterated_double_exponential (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, tower_succ_base]; exact Nat.lt_two_pow_self.le)

theorem nonzero_integer_injective_cast {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := by
  have h : (n : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem quadratic_upper_bound_tower_bounds_and_valuations (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end tower_bounds_and_valuations

open tower_bounds_and_valuations

theorem conditional_relation_one_instance : conditional_valuation_agreement_height_bound_formula := by
  intro h_intro_13 h_height_axiom h_sigma_15 hr_applied h_t_3 G _ h_dim_bound_10 N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.scale_nonzero_bound.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * charpoly_coefficient_map d x₀ l with hw
  obtain ⟨χ, hχ⟩ := h_intro_13 s (fun j => (S.pad_with_one j : ℂ))
  have comp_ring_hom_eq_2 : χ.comp derivation_restrict_to_int = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.pad_with_one).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : integral_closure_of_poly_in_alg_closure s, ((S.eqn i).map derivation_restrict_to_int).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine root_lifting_integral_closure_tower_bounds_and_valuations hr_applied _ χ ((S.monic_height_bound i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.monic_height_bound i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, comp_ring_hom_eq_2, IsRoot, eval_map]
    exact h0
  choose t' h_lift_prop h_lift_proof using hlift
  have h_bounded_growth_5 : ∀ i, bounded_growth_embeddings N (b + 1) (t' i) := fun i =>
    h_sigma_15 N b s _ _ hX ((S.monic_height_bound i).1.map _)
      (fun k => by rw [coeff_map]; exact (h_height_axiom s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.monic_height_bound i).2.1.2 k)) (h_lift_prop i)
  set v : Fin s ⊕ Fin r → integral_closure_of_poly_in_alg_closure s := Sum.elim (fun j => (g₀ : integral_closure_of_poly_in_alg_closure s) * derivation_restrict_to_int (MvPolynomial.X j)) t' with frame_derivative_formula
  have chi_v_eq : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [frame_derivative_formula, hχ, hw, galois_descent_data_galois_descent_heights.pad_with_one]
    · exact h_lift_proof i
  have bounded_growth_2 : ∀ k, bounded_growth_embeddings N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [frame_derivative_formula] using mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX (valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := b) g₀ S.scale_nonzero_bound.2) (valuation_of_variable_tower_bounds_and_valuations h_height_axiom hX j)
    · exact h_bounded_growth_5 i
  set A : Fin d → integral_closure_of_poly_in_alg_closure s := fun l => ∑ k, (S.right l k : integral_closure_of_poly_in_alg_closure s) * v k with hA
  have charpoly_coefficient_eq : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * charpoly_coefficient_map d x₀ l) := by
    intro l
    have h_sum_inverse : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * charpoly_coefficient_map d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * charpoly_coefficient_map d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * charpoly_coefficient_map d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * charpoly_coefficient_map d x₀ l := by simp [h_sum_inverse]
    rw [← key]
    simp [hA, chi_v_eq]
  have bounded_growth_4 : ∀ l, bounded_growth_embeddings N (3 * b + 1) (A l) := by
    intro l
    have h := valuation_sum_finsupp h_height_axiom hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : integral_closure_of_poly_in_alg_closure s) * v k) fun k _ =>
      mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX (valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (bounded_growth_2 k)
    refine valuation_monotone_tower_bounds_and_valuations h_height_axiom hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → integral_closure_of_poly_in_alg_closure s := fun l => if h : l < d then (g₀ : integral_closure_of_poly_in_alg_closure s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with pow_le_house_pow
  set q : Polynomial (integral_closure_of_poly_in_alg_closure s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with h_def_q
  have hq : q.Monic := monic_poly_is_monic_tower_bounds_and_valuations d cN
  have h_bounded_growth_4 : ∀ l, bounded_growth_embeddings N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have house_pow_le_pow_house : bounded_growth_embeddings N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : integral_closure_of_poly_in_alg_closure s) := by
        refine valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.scale_nonzero_bound.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX house_pow_le_pow_house (bounded_growth_4 ⟨l, hl⟩)
      simp only [pow_le_house_pow, hl, ↓reduceDIte]
      push_cast at h
      exact valuation_monotone_tower_bounds_and_valuations h_height_axiom hX h (by omega)
    · simp only [pow_le_house_pow, hl, ↓reduceDIte]
      simpa using valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have bounded_growth_coeffs : ∀ k, bounded_growth_embeddings N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [h_def_q, monic_poly_coeff_formula_tower_bounds_and_valuations]
    have h1 : bounded_growth_embeddings N (b * b + 3 * b + 1) (if k = d then (1 : integral_closure_of_poly_in_alg_closure s) else 0) := by
      split_ifs
      · simpa using valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : bounded_growth_embeddings N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact h_bounded_growth_4 k
      · simpa using valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using add_polynomial_evaluation_and_degree_bounds h_height_axiom hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with h_p_def_2
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have h_product_factorization : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← charpoly_splits_over_embeddings x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have h_q_map_prod : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [scaled_roots_polynomial_coefficients (Int.cast_ne_zero.2 hg0) _ _ h_product_factorization, h_def_q]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [pow_le_house_pow, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, charpoly_coefficient_eq]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [charpoly_coefficient_map, h_p_def_2]
    ring
  obtain ⟨y, hq_mem, third_component_2⟩ := hr_applied s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq h_q_map_prod
  have all_roots_of_q : ∀ i, q.IsRoot (y i) := fun i => by
    rw [hq_mem, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have bounded_growth_3 : ∀ i, bounded_growth_embeddings N (b * b + 3 * b + 3) (y i) := fun i => h_sigma_15 N _ s q (y i) hX hq bounded_growth_coeffs (all_roots_of_q i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, h_root_lifting_2, h_root_lifting⟩ := root_lifting_integral_closure_tower_bounds_and_valuations hr_applied (X ^ d.factorial - C (1 : integral_closure_of_poly_in_alg_closure s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have h_zeta_pow_2 : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using h_root_lifting_2
  have bounded_growth : bounded_growth_embeddings N 2 ζ := by
    refine h_sigma_15 N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) h_root_lifting_2
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → bounded_growth_embeddings N 0 (if p then (1 : integral_closure_of_poly_in_alg_closure s) else 0) := by
      intro p _
      split_ifs
      · simpa using valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := 0) 1 (by simp)
      · simpa using valuation_of_integer_bounded_tower_bounds_and_valuations h_height_axiom hX (s := s) (b := 0) 0 (by simp)
    have h1 := add_polynomial_evaluation_and_degree_bounds h_height_axiom hX (h0 (k = d.factorial)) ((h_height_axiom s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := fraction_ring_of_mv_poly_algebraic_height_bounds_5 s
  have hint : ∀ z : integral_closure_of_poly_in_alg_closure s, IsIntegral K (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) : Finset _) : Set (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have h_minpoly_degree_bound : ∀ i, (minpoly K (t' i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).natDegree ≤ b := by
    intro i
    have hm := (S.monic_height_bound i).1.map (algebraMap (mv_poly_over_int s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.monic_height_bound i).2.1.1)
    have h := h_lift_prop i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = (integral_closure_of_poly_in_alg_closure s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have finrank_bound_2 : finrank K E ≤ b ^ b := by
    refine (adjoin_finrank_bound_tower_bounds_and_valuations _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact h_minpoly_degree_bound i
  set R : Subring (integral_closure_of_poly_in_alg_closure s) := E.toSubalgebra.toSubring.comap (integral_closure_of_poly_in_alg_closure s).val.toRingHom
  have eval_eq_value : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((derivation_restrict_to_int (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ E
      rw [show ((derivation_restrict_to_int (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
        algebraMap K (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (algebraMap (mv_poly_over_int s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (mv_poly_over_int s) K (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) _)]
      exact E.algebraMap_mem _
    · show (t' i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ E
      exact subset_adjoin K _ (by simp)
  have h_cn_in_r : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [pow_le_house_pow, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (eval_eq_value k))
    · simp only [pow_le_house_pow, hl, ↓reduceDIte]
      exact R.zero_mem
  have h_nat_degree_bound : ∀ i, (minpoly K (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) ∈ lifts (algebraMap E (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, h_def_q, monic_poly_coeff_formula_tower_bounds_and_valuations]
      have hmem : (if n = d then (1 : integral_closure_of_poly_in_alg_closure s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, h_cn_in_r n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, lift_monic, hpdeg, h_lift_monic⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have hq_bound_2 : q.natDegree = d := by
      rw [hq_mem, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) p = 0 := by
      rw [aeval_def, ← eval_map, lift_monic, eval_map,
        show (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (y i) from rfl, eval₂_at_apply, (all_roots_of_q i).eq_zero,
        map_zero]
    refine (minpoly_degree_bound_bounded_complexity_framework_2 E h_lift_monic.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), hq_bound_2]
    exact Nat.mul_le_mul finrank_bound_2 hdb
  have h_minpoly_degree : (minpoly K (ζ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, h_zeta_pow_2]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set scaled_lift_vector_extended_scheme_cofinal_bounds : Fin (d + 1) → integral_closure_of_poly_in_alg_closure s := Fin.snoc (α := fun _ => integral_closure_of_poly_in_alg_closure s) y ζ with coeff_eval_eq
  have minpoly_nat_degree_bound : ∀ k, (minpoly K (scaled_lift_vector_extended_scheme_cofinal_bounds k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [coeff_eval_eq, Fin.snoc_last]; exact h_minpoly_degree.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [coeff_eval_eq, Fin.snoc_castSucc]; exact (h_nat_degree_bound i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := iterated_double_exponential 5 b - 1 with hb'
  have weight_decomp_proximity : iterated_double_exponential 2 b ≤ iterated_double_exponential 4 b := iterated_double_exponential_monotone 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := tower_four_to_five_gap ((tower_two_lower_bound b).trans weight_decomp_proximity)
  obtain ⟨term_kvcltj, h_norm_sq_bound_2⟩ := quadratic_upper_bound_tower_bounds_and_valuations b
  have hrank : finrank K (adjoin K (Set.range fun k => (scaled_lift_vector_extended_scheme_cofinal_bounds k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))) ≤ b' := by
    have hT : Set.range (fun k => (scaled_lift_vector_extended_scheme_cofinal_bounds k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) = ↑(Finset.univ.image fun k => (scaled_lift_vector_extended_scheme_cofinal_bounds k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) := by simp
    rw [hT]
    refine (adjoin_finrank_bound_tower_bounds_and_valuations _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact minpoly_nat_degree_bound i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (scaled_lift_vector_extended_scheme_cofinal_bounds k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine tower_four_to_five_gap (le_trans ?_ (tower_four_lower_bound b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, h_theta_prop_3, h_tower_4, tower_bound⟩ := h_t_3 tower_function_3 (tower_monotone_in_second_arg 3) (fun _ => le_rfl) N b' s (d + 1) scaled_lift_vector_extended_scheme_cofinal_bounds hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [coeff_eval_eq, Fin.snoc_last]; exact valuation_monotone_tower_bounds_and_valuations h_height_axiom hX bounded_growth (by omega)
      | cast i => simp only [coeff_eval_eq, Fin.snoc_castSucc]; exact valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (bounded_growth_3 i) (by omega)) hrank
  rw [tower_five_minus_one_identity] at h_theta_prop_3
  have h_b_le_gb : b' ≤ G b := (Nat.sub_le _ _).trans ((iterated_double_exponential_monotone 5 3 b).trans (h_dim_bound_10 b))
  have hbG : b ≤ G b := le_trans (by omega) h_b_le_gb
  refine ⟨⟨Θ, ⟨valuation_monotone_tower_bounds_and_valuations h_height_axiom hX h_theta_prop_3 (h_dim_bound_10 b), h_tower_4.trans h_b_le_gb⟩, χ, hχ, g₀,
    ⟨hg0, S.scale_nonzero_bound.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := tower_bound (Fin.castSucc i); simp only [coeff_eval_eq, Fin.snoc_castSucc] at h; exact h, valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (bounded_growth_3 i) (by omega), third_component_2 i⟩,
    ζ, ⟨by have h := tower_bound (Fin.last d); simp only [coeff_eval_eq, Fin.snoc_last] at h; exact h, h_zeta_pow_2, by rw [h_root_lifting]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) with hι
  have gap_expression : ((g₀ : ℤ) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := nonzero_integer_injective_cast hg0
  have h_smooth_bound : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) hq_mem
    rw [h_def_q] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s := fun i => ((g₀ : ℤ) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⁻¹ * ι (y i) with h_def_x
  have hx := scaled_roots_polynomial_coefficients (inv_ne_zero gap_expression) (fun i => ι (y i)) (fun l => ι (cN l)) h_smooth_bound
  have h_deg : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
    intro l
    rw [hx, monic_poly_coeff_formula_tower_bounds_and_valuations]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, pow_le_house_pow, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ gap_expression, one_pow, one_mul]
  have h_coeff_eq_18 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have h_matrix_def_2 : ∑ l, (S.left (.inl j) l : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * ι (A l) = (g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * ι (derivation_restrict_to_int (MvPolynomial.X j)) := by
    have factorization_eq : ∀ k, ∑ l, (S.left (.inl j) l : integral_closure_of_poly_in_alg_closure s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : integral_closure_of_poly_in_alg_closure s) * A l = (g₀ : integral_closure_of_poly_in_alg_closure s) * derivation_restrict_to_int (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, factorization_eq]
      simp [frame_derivative_formula]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have h_ratio_eq_x : (fun i => (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / (g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) = x := funext fun i => by
    simp [h_def_x, hι, div_eq_inv_mul]
  rw [h_ratio_eq_x]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * (ι (A l) / (g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← h_coeff_eq_18, h_deg]
    _ = (derivation_restrict_to_int (MvPolynomial.X j) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, h_matrix_def_2, mul_div_cancel_left₀ _ gap_expression]
        rfl

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
