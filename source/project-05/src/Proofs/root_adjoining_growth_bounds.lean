module
public import Proofs.primitive_element_height_bounds
public import Proofs.monic_root_lift

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.root_adjoining_and_growth_bounds
open Polynomial IntermediateField

section
open Polynomial IntermediateField

section Degrees

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem adjoin_root_finite_dimensional_bound (A : IntermediateField F K) [FiniteDimensional F A] (x : K)
    (p : K[X]) (hp : p.Monic) (hcoeff : ∀ k, p.coeff k ∈ A) (hx : p.eval x = 0) :
    ∃ B : IntermediateField F K, A ≤ B ∧ x ∈ B ∧ FiniteDimensional F B ∧
      Module.finrank F B ≤ Module.finrank F A * p.natDegree := by
  obtain ⟨p', is_unit_preserved_under_ring_map, total_coeff_degree, h_nat_degree_bound⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 fun k => ⟨⟨p.coeff k, hcoeff k⟩, rfl⟩) hp
  have hint : IsIntegral A x := ⟨p', h_nat_degree_bound, by rw [← eval_map, is_unit_preserved_under_ring_map, hx]⟩
  let E : IntermediateField A K := A⟮x⟯
  have hle : A ≤ E.restrictScalars F := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hE : extendScalars hle = E := IntermediateField.ext fun _ => Iff.rfl
  have h1 := finrank_bot_mul_relfinrank hle
  rw [relfinrank_eq_finrank_of_le hle, hE, adjoin.finrank hint] at h1
  have h2 : (minpoly A x).natDegree ≤ p.natDegree := by
    rw [← total_coeff_degree]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A x h_nat_degree_bound.ne_zero
      (by rw [aeval_def, ← eval_map, is_unit_preserved_under_ring_map, hx]))
  have hpos : 0 < Module.finrank F (E.restrictScalars F) := by
    rw [← h1]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  refine ⟨E.restrictScalars F, hle, mem_adjoin_simple_self A x, Module.finite_of_finrank_pos hpos, ?_⟩
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

theorem adjoin_roots_finite_dimensional_bound (n : ℕ) :
    ∀ (m : ℕ) (A : IntermediateField F K) [FiniteDimensional F A] (x : Fin m → K) (p : Fin m → K[X]),
      (∀ k, (p k).Monic) → (∀ k j, (p k).coeff j ∈ A) → (∀ k, (p k).eval (x k) = 0) →
      (∀ k, (p k).natDegree ≤ n) →
      ∃ B : IntermediateField F K, A ≤ B ∧ (∀ k, x k ∈ B) ∧ FiniteDimensional F B ∧
        Module.finrank F B ≤ Module.finrank F A * n ^ m := by
  intro m
  induction m with
  | zero =>
    intro A _ x p _ _ _ _
    exact ⟨A, le_rfl, fun k => k.elim0, inferInstance, by rw [pow_zero, mul_one]⟩
  | succ m ih =>
    intro A _ x p h_nat_degree_bound hcoeff bounded_integral_power_and_root total_coeff_degree
    obtain ⟨B₁, h_b1_exists, hx₁, h_compatibility_2, divisor_bound_2⟩ :=
      adjoin_root_finite_dimensional_bound A (x 0) (p 0) (h_nat_degree_bound 0) (hcoeff 0) (bounded_integral_power_and_root 0)
    obtain ⟨B, h_inductive_bound_2, hx, hfin, hrank⟩ := ih B₁ (fun k => x k.succ) (fun k => p k.succ)
      (fun k => h_nat_degree_bound _) (fun k j => h_b1_exists (hcoeff _ j)) (fun k => bounded_integral_power_and_root _) fun k => total_coeff_degree _
    refine ⟨B, h_b1_exists.trans h_inductive_bound_2, Fin.cases (h_inductive_bound_2 hx₁) hx, hfin, hrank.trans ?_⟩
    calc Module.finrank F B₁ * n ^ m ≤ Module.finrank F A * n * n ^ m :=
          Nat.mul_le_mul_right _ (divisor_bound_2.trans (Nat.mul_le_mul_left _ (total_coeff_degree 0)))
      _ = Module.finrank F A * n ^ (m + 1) := by ring

end Degrees

theorem scale_roots_product_formula {R ι : Type} [CommRing R] [IsDomain R] (s : Finset ι) (z : ι → R)
    (g : R) : (∏ i ∈ s, (X - C (z i))).scaleRoots g = ∏ i ∈ s, (X - C (z i * g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end

def bound_function_b_root_adjoining_and_growth_bounds (b : ℕ) : ℕ := b ^ (3 * b) + b ^ 2 + 5 * b + 2

def partial_sum_function (G : ℕ → ℕ) (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), G k

def composed_bound_function_root_adjoining_and_growth_bounds (G₁ : ℕ → ℕ) (b : ℕ) : ℕ := partial_sum_function G₁ (bound_function_b_root_adjoining_and_growth_bounds b) + bound_function_b_root_adjoining_and_growth_bounds b

theorem partial_sum_monotone_root_adjoining_and_growth_bounds (G : ℕ → ℕ) : Monotone (partial_sum_function G) := fun a c h =>
  Finset.sum_le_sum_of_subset fun k hk =>
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ h))

theorem partial_sum_dominates_term (G : ℕ → ℕ) (c : ℕ) : G c ≤ partial_sum_function G c :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ c)

theorem constant_poly_nat_abs {σ : Type} (n : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (MvPolynomial.C n : MvPolynomial σ ℤ) = n.natAbs := by
  classical
  rw [mv_polynomial_l1_norm_polynomial_l1_norm_height, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [MvPolynomial.coeff_C, ite_cond_eq_true _ _ (eq_self 0)]
  · intro m _ hm
    rw [MvPolynomial.coeff_C, ite_cond_eq_false _ _ (eq_false (Ne.symm hm))]
    rfl
  · intro h0
    rw [not_not.1 (MvPolynomial.mem_support_iff.not.1 h0)]
    rfl

theorem eval_x_j_eq_one {σ : Type} (j : σ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (MvPolynomial.X j : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, MvPolynomial.X, MvPolynomial.support_monomial]

section House

variable {s : ℕ} (hH : height_axiom_system_algebraic_height_and_house_bound) {X : ℕ} (hX : 2 ≤ X)
include hH hX

theorem bound_nat_abs_le_pow {a : ℕ} {n : ℤ} (hn : n.natAbs ≤ X ^ a) : bounded_growth_embeddings X a (n : integral_closure_of_poly_in_alg_closure s) := by
  have h := (hH s X a a 0 0 hX).2.2.2.2.1 (MvPolynomial.C n)
    ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, by rw [constant_poly_nat_abs]; exact hn⟩
  rwa [eq_intCast, map_intCast] at h

theorem bound_x_j_level_one (j : Fin s) : bounded_growth_embeddings X 1 (poly_to_integral_closure_map (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) :=
  (hH s X 1 1 0 0 hX).2.2.2.2.1 _ ⟨(MvPolynomial.totalDegree_X j).le, by
    rw [eval_x_j_eq_one, pow_one]; omega⟩

theorem bound_monotone_in_level {a c : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (hac : a ≤ c) : bounded_growth_embeddings X c y :=
  (hH s X a c y y hX).1 h hac

theorem bound_sum_over_finset {ι : Type} (t : Finset ι) (f : ι → integral_closure_of_poly_in_alg_closure s) {a : ℕ}
    (h : ∀ i ∈ t, bounded_growth_embeddings X a (f i)) : bounded_growth_embeddings X (a + t.card) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using bound_nat_abs_le_pow (s := s) hH hX (a := a) (n := 0) (by simp)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h3 := (hH s X a (a + t.card) (f i) (∑ j ∈ t, f j) hX).2.2.1 (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [max_eq_right (Nat.le_add_right a _), add_assoc] at h3

theorem bound_mul_root_adjoining_and_growth_bounds {a c : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X c y') :
    bounded_growth_embeddings X (a + c) (y * y') :=
  (hH s X a c y y' hX).2.2.2.1 h h'

end House

theorem monic_plus_lower_coeff {R : Type} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  classical
  rw [coeff_add, coeff_X_pow, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < d
  · rw [dif_pos h, if_neg h.ne, zero_add, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro l _ hl
      rw [ite_eq_right_iff]
      intro exists_compatible_beta
      exact absurd (Fin.ext exists_compatible_beta.symm) hl
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero fun l _ => by
      rw [ite_eq_right_iff]; intro exists_compatible_beta; exact absurd (exists_compatible_beta ▸ l.2) h, add_zero]

theorem monic_poly_is_monic_root_adjoining_and_growth_bounds {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).Monic ∧
      (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).natDegree = d := by
  have h := degree_sum_fin_lt c
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem root_preserved_under_map {s : ℕ} {p : Polynomial (integral_closure_of_poly_in_alg_closure s)} {z : integral_closure_of_poly_in_alg_closure s} (h : p.IsRoot z) :
    (p.map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))).eval (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = 0 := by
  rw [eval_map, show (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) z from rfl, eval₂_at_apply,
    h.eq_zero, map_zero]

theorem product_linear_factors_is_root {R : Type} [CommRing R] {n : ℕ} (y : Fin n → R) (i : Fin n) :
    (∏ j, (X - C (y j))).IsRoot (y i) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem matrix_mul_one_coeff {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℤ} {N : Matrix κ ι ℤ} (h : M * N = 1) (l m : ι) :
    ∑ o, (M l o : R) * (N o m : R) = if l = m then 1 else 0 := by
  have h' := congrArg (fun P : Matrix ι ι ℤ => ((P l m : ℤ) : R)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at h'
  rw [h']
  split_ifs <;> simp

section compatible_valuation_data

variable {H b s r d : ℕ} {a : Fin d → ℚ}

def scale_vector (S : galois_descent_data_galois_descent_heights H b s r a) : Fin s ⊕ Fin r → ℤ := Sum.elim (fun _ => S.scale) fun _ => 1

def variable_embedding_root_adjoining_and_growth_bounds (w : Fin r → integral_closure_of_poly_in_alg_closure s) : Fin s ⊕ Fin r → integral_closure_of_poly_in_alg_closure s :=
  Sum.elim (fun j => poly_to_integral_closure_map (MvPolynomial.X j)) w

def weighted_sum_construction_root_adjoining_and_growth_bounds (S : galois_descent_data_galois_descent_heights H b s r a) (w : Fin r → integral_closure_of_poly_in_alg_closure s) (l : Fin d) : integral_closure_of_poly_in_alg_closure s :=
  ∑ o, ((scale_vector S o * S.right l o : ℤ) : integral_closure_of_poly_in_alg_closure s) * variable_embedding_root_adjoining_and_growth_bounds w o

def scaled_weighted_sum (S : galois_descent_data_galois_descent_heights H b s r a) (w : Fin r → integral_closure_of_poly_in_alg_closure s) (l : Fin d) : integral_closure_of_poly_in_alg_closure s :=
  ((S.scale ^ (d - 1 - l) : ℤ) : integral_closure_of_poly_in_alg_closure s) * weighted_sum_construction_root_adjoining_and_growth_bounds S w l

def constructed_monic_polynomial (S : galois_descent_data_galois_descent_heights H b s r a) (w : Fin r → integral_closure_of_poly_in_alg_closure s) : Polynomial (integral_closure_of_poly_in_alg_closure s) :=
  X ^ d + ∑ l : Fin d, C (scaled_weighted_sum S w l) * X ^ (l : ℕ)

theorem eval_w_l_equals_scale_times_a_l (S : galois_descent_data_galois_descent_heights H b s r a) (w : Fin r → integral_closure_of_poly_in_alg_closure s) (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ)
    (hχ : ∀ j, χ (poly_to_integral_closure_map (MvPolynomial.X j)) = (S.pad_with_one j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l)) (l : Fin d) :
    χ (weighted_sum_construction_root_adjoining_and_growth_bounds S w l) = S.scale * (a l : ℂ) := by
  have hg : ∀ o, (scale_vector S o : ℂ) * χ (variable_embedding_root_adjoining_and_growth_bounds w o) =
      S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ) := by
    rintro (j | i)
    · simp [scale_vector, variable_embedding_root_adjoining_and_growth_bounds, hχ, galois_descent_data_galois_descent_heights.pad_with_one]
    · simp [scale_vector, variable_embedding_root_adjoining_and_growth_bounds, hw]
  rw [weighted_sum_construction_root_adjoining_and_growth_bounds, map_sum]
  simp_rw [map_mul, map_intCast]
  calc ∑ o, ((scale_vector S o * S.right l o : ℤ) : ℂ) * χ (variable_embedding_root_adjoining_and_growth_bounds w o)
      = ∑ o, (S.right l o : ℂ) * (S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← hg o]
        push_cast
        ring
    _ = S.scale * ∑ m, (∑ o, (S.right l o : ℂ) * (S.left o m : ℂ)) * (a m : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun o _ => by ring
    _ = S.scale * (a l : ℂ) := by
        simp_rw [matrix_mul_one_coeff (R := ℂ) S.inv.2.1]
        simp

theorem left_inl_sum_equals_scale_times_X_j (S : galois_descent_data_galois_descent_heights H b s r a) (w : Fin r → integral_closure_of_poly_in_alg_closure s) (j : Fin s) :
    ∑ l, (S.left (.inl j) l : integral_closure_of_poly_in_alg_closure s) * weighted_sum_construction_root_adjoining_and_growth_bounds S w l = S.scale * poly_to_integral_closure_map (MvPolynomial.X j) := by
  classical
  simp_rw [weighted_sum_construction_root_adjoining_and_growth_bounds, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ l, (S.left (.inl j) l : integral_closure_of_poly_in_alg_closure s) * (((scale_vector S o * S.right l o : ℤ) : integral_closure_of_poly_in_alg_closure s) *
        variable_embedding_root_adjoining_and_growth_bounds w o)
      = ∑ o, (scale_vector S o : integral_closure_of_poly_in_alg_closure s) * (∑ l, (S.left (.inl j) l : integral_closure_of_poly_in_alg_closure s) * (S.right l o : integral_closure_of_poly_in_alg_closure s)) *
          variable_embedding_root_adjoining_and_growth_bounds w o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = S.scale * poly_to_integral_closure_map (MvPolynomial.X j) := by
        simp_rw [matrix_mul_one_coeff (R := integral_closure_of_poly_in_alg_closure s) S.inv.1]
        simp [scale_vector, variable_embedding_root_adjoining_and_growth_bounds]

theorem mapped_poly_is_scaled_roots_of_monic (S : galois_descent_data_galois_descent_heights H b s r a) (w : Fin r → integral_closure_of_poly_in_alg_closure s) (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ)
    (hχ : ∀ j, χ (poly_to_integral_closure_map (MvPolynomial.X j)) = (S.pad_with_one j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l))
    (p : Polynomial ℚ) (hp : p.Monic) (hpd : p.natDegree = d) (hpa : ∀ l : Fin d, p.coeff l = a l) :
    (constructed_monic_polynomial S w).map χ = (p.map (algebraMap ℚ ℂ)).scaleRoots (S.scale : ℂ) := by
  have total_coeff_degree : (p.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hpd]
  ext k
  rw [coeff_map, constructed_monic_polynomial, monic_plus_lower_coeff, coeff_scaleRoots, total_coeff_degree, coeff_map]
  by_cases hk : k < d
  · rw [dif_pos hk, scaled_weighted_sum, map_mul, map_intCast, eval_w_l_equals_scale_times_a_l S w χ hχ hw,
      hpa ⟨k, hk⟩, show d - k = d - 1 - k + 1 by omega]
    simp only [eq_ratCast]
    push_cast
    ring
  · rw [dif_neg hk]
    by_cases factorial_divisibility_preservation : k = d
    · have h1 : p.coeff k = 1 := by rw [factorial_divisibility_preservation, ← hpd]; exact hp.coeff_natDegree
      rw [ite_cond_eq_true _ _ (eq_true factorial_divisibility_preservation), h1, factorial_divisibility_preservation, Nat.sub_self]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false factorial_divisibility_preservation), map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp

end compatible_valuation_data

theorem b_pow_3b_leq_bound (b : ℕ) : b ^ (3 * b) ≤ bound_function_b_root_adjoining_and_growth_bounds b := by
  unfold bound_function_b_root_adjoining_and_growth_bounds
  omega

theorem quadratic_leq_bound (b : ℕ) : b * b + (4 * b + 1) + 1 ≤ bound_function_b_root_adjoining_and_growth_bounds b := by
  unfold bound_function_b_root_adjoining_and_growth_bounds
  nlinarith [Nat.zero_le (b ^ (3 * b))]

theorem exists_integer_poly_evaluating_to_X_j {H b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights H b s r a)
    (w : Fin r → integral_closure_of_poly_in_alg_closure s) (y : Fin d → integral_closure_of_poly_in_alg_closure s) (hq_mem : constructed_monic_polynomial S w = ∏ i, (X - C (y i))) (j : Fin s) :
    ∃ P : MvPolynomial (Fin d) ℤ, MvPolynomial.aeval (fun i => (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / S.scale) P =
      ((poly_to_integral_closure_map (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
  classical
  have hinj : Function.Injective (algebraMap (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) := by
    rw [IsScalarTower.algebraMap_eq (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)]
    exact (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).injective.comp (IsFractionRing.injective _ _)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (S.scale : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := by
    rw [← map_intCast (algebraMap (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))]
    exact (map_ne_zero_iff _ hinj).2 (Int.cast_ne_zero.2 S.scale_nonzero_bound.1)
  have h_fourth_component_3 := (monic_poly_is_monic_root_adjoining_and_growth_bounds (scaled_weighted_sum S w)).2
  set xs : Fin d → algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s := fun i => (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / S.scale with hxs
  have H_product_rule : ∏ i, (X - C (xs i)) =
      ((constructed_monic_polynomial S w).map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))).scaleRoots (S.scale : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⁻¹ := by
    rw [hq_mem, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [scale_roots_product_formula]
    simp only [hxs, div_eq_mul_inv]
    rfl
  have hnd : ((constructed_monic_polynomial S w).map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))).natDegree = d := by
    rw [natDegree_map_eq_of_injective (f := algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) Subtype.val_injective]
    exact h_fourth_component_3
  have hcoeff : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (weighted_sum_construction_root_adjoining_and_growth_bounds S w l) / S.scale := by
    intro l
    rw [H_product_rule, coeff_scaleRoots, hnd, coeff_map, constructed_monic_polynomial, monic_plus_lower_coeff, dif_pos l.2,
      scaled_weighted_sum, map_mul, map_intCast, show d - (l : ℕ) = d - 1 - l + 1 by omega]
    push_cast
    rw [inv_pow, pow_succ]
    have hm : (S.scale : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ^ (d - 1 - (l : ℕ)) ≠ 0 := pow_ne_zero _ eval2_homogeneous_scaling_compatible_embedding_lifting
    field_simp
  have h_coeff_eq_13 : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval xs (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have h1 : ∏ i, (X - C (xs i)) = ((Finset.univ.val.map xs).map fun t => X - C t).prod := by
      rw [Multiset.map_map]
      rfl
    have hcard : Multiset.card (Finset.univ.val.map xs) = d := by simp
    rw [h1, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard,
      MvPolynomial.aeval_esymm_eq_multiset_esymm]
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l) *
    ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)), ?_⟩
  rw [map_sum]
  calc ∑ l, MvPolynomial.aeval xs (MvPolynomial.C (S.left (.inl j) l) *
        ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)))
      = ∑ l, (S.left (.inl j) l : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) *
          (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (weighted_sum_construction_root_adjoining_and_growth_bounds S w l) / S.scale) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, map_mul, map_pow, map_neg, map_one, ← h_coeff_eq_13, hcoeff,
          eq_intCast]
    _ = algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (∑ l, (S.left (.inl j) l : integral_closure_of_poly_in_alg_closure s) * weighted_sum_construction_root_adjoining_and_growth_bounds S w l) /
          S.scale := by
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_intCast, mul_div_assoc]
    _ = ((poly_to_integral_closure_map (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
        rw [left_inl_sum_equals_scale_times_X_j, map_mul, map_intCast]
        field_simp
        rfl

theorem growth_rate_transfer (h_intro_6 : charpoly_factors_over_embeddings) (h_bound_41 : dual_number_derivation) (hH : height_axiom_system_algebraic_height_and_house_bound)
    (hR : root_height_bound_algebraic_height_bounds_5_2) (hRs : root_factorization_lift) {G₁ : ℕ → ℕ}
    (h_one_le_prod : ∀ G, Monotone G → (∀ b, G₁ b ≤ G b) → primitive_element_property G) {G : ℕ → ℕ}
    (hG : ∀ b, composed_bound_function_root_adjoining_and_growth_bounds G₁ b ≤ G b) : number_field_generator_property G := by
  intro N b s r d F _ _ x₀ S σ hd hsr moller_character_formula hN hdb
  classical
  have h_witness_65 : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := moller_character_formula.trans_le hdb
  have hbG : bound_function_b_root_adjoining_and_growth_bounds b ≤ G b := (Nat.le_add_left _ _).trans (hG b)
  obtain ⟨χ, hχ⟩ := h_bound_41 s fun j => ((S.pad_with_one j : ℚ) : ℂ)
  have h_rewrite_4 : χ.comp poly_to_integral_closure_map = (algebraMap ℚ ℂ).comp
      (MvPolynomial.aeval fun j => ∑ l, (S.left (.inl j) l : ℚ) * charpoly_coefficient_map d x₀ l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, eq_intCast MvPolynomial.C n, map_intCast]
    · rw [RingHom.comp_apply, hχ j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, eq_ratCast]
      rfl
  have hw : ∀ i : Fin r, ∃ w : integral_closure_of_poly_in_alg_closure s, ((S.eqn i).map poly_to_integral_closure_map).IsRoot w ∧
      χ w = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * charpoly_coefficient_map d x₀ l) := by
    intro i
    refine root_existence_lift_proposition s _ χ _ ((S.monic_height_bound i).1.map _) ?_
    rw [IsRoot, Polynomial.map_map, eval_map, h_rewrite_4, ← hom_eval₂, (S.monic_height_bound i).2.2, map_zero]
  choose w w_choice hw3 using hw
  have hwH : ∀ i, bounded_growth_embeddings N (b + 1) (w i) := fun i =>
    hR N b s _ (w i) hN ((S.monic_height_bound i).1.map _)
      (fun k => by rw [coeff_map]; exact (hH s N b b 0 0 hN).2.2.2.2.1 _ ((S.monic_height_bound i).2.1.2 k))
      (w_choice i)
  obtain ⟨hqm, h_fourth_component_3⟩ : (constructed_monic_polynomial S w).Monic ∧ (constructed_monic_polynomial S w).natDegree = d :=
    monic_poly_is_monic_root_adjoining_and_growth_bounds (scaled_weighted_sum S w)
  have is_unit_preserved_under_ring_map : (constructed_monic_polynomial S w).map χ = ∏ i, (X - C ((S.scale : ℂ) * σ i x₀)) := by
    rw [mapped_poly_is_scaled_roots_of_monic S w χ hχ hw3 _ (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, hd]) (fun l => rfl), h_intro_6 F σ x₀ hd,
      scale_roots_product_formula]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨y, hq_mem, third_component⟩ := hRs s d (constructed_monic_polynomial S w) χ (fun i => S.scale * σ i x₀) hqm is_unit_preserved_under_ring_map
  have g_le_poly_bound : ∀ o, bounded_growth_embeddings N (b + 1) (variable_embedding_root_adjoining_and_growth_bounds w o) := by
    rintro (j | i)
    · exact bound_monotone_in_level hH hN (bound_x_j_level_one hH hN j) (by omega)
    · exact hwH i
  have hwt : ∀ o l, (scale_vector S o * S.right l o).natAbs ≤ N ^ (2 * b) := by
    intro o l
    rw [Int.natAbs_mul, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ (S.inv.2.2.2 l o)
    rcases o with j | i
    · simpa [scale_vector] using S.scale_nonzero_bound.2
    · simpa [scale_vector] using h_witness_65
  have h_card_mul_le : ∀ l, bounded_growth_embeddings N (3 * b + 1 + d) (weighted_sum_construction_root_adjoining_and_growth_bounds S w l) := by
    intro l
    have h := bound_sum_over_finset hH hN Finset.univ
      (fun o => ((scale_vector S o * S.right l o : ℤ) : integral_closure_of_poly_in_alg_closure s) * variable_embedding_root_adjoining_and_growth_bounds w o) (a := 2 * b + (b + 1))
      fun o _ => bound_mul_root_adjoining_and_growth_bounds hH hN (bound_nat_abs_le_pow hH hN (hwt o l)) (g_le_poly_bound o)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr] at h
    exact bound_monotone_in_level hH hN h (by omega)
  have h_remainder_bound : ∀ l, bounded_growth_embeddings N (b * b + (4 * b + 1)) (scaled_weighted_sum S w l) := by
    intro l
    refine bound_mul_root_adjoining_and_growth_bounds hH hN (bound_nat_abs_le_pow hH hN ?_) (bound_monotone_in_level hH hN (h_card_mul_le l) (by omega))
    rw [Int.natAbs_pow]
    calc S.scale.natAbs ^ (d - 1 - (l : ℕ)) ≤ (N ^ b) ^ (d - 1 - (l : ℕ)) :=
          Nat.pow_le_pow_left S.scale_nonzero_bound.2 _
      _ ≤ (N ^ b) ^ b := Nat.pow_le_pow_right h_witness_65 (by omega)
      _ = N ^ (b * b) := by rw [← pow_mul]
  have h_quasi_compact_14 : ∀ k, bounded_growth_embeddings N (b * b + (4 * b + 1)) ((constructed_monic_polynomial S w).coeff k) := by
    intro k
    rw [constructed_monic_polynomial, monic_plus_lower_coeff]
    split_ifs
    · exact h_remainder_bound _
    · simpa using bound_nat_abs_le_pow hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 1)
        (by simpa using Nat.one_le_pow _ _ (by omega))
    · simpa using bound_nat_abs_le_pow hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 0) (by simp)
  have h_witness_14 : ∀ i, bounded_growth_embeddings N (b * b + (4 * b + 1) + 1) (y i) := fun i =>
    hR N _ s _ (y i) hN hqm h_quasi_compact_14 (by rw [hq_mem]; exact product_linear_factors_is_root y i)
  have quadratic_form_real_part_nonnegativity : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  obtain ⟨ζ, h_root_lifting_2, h_root_lifting⟩ := root_existence_lift_proposition s (X ^ d.factorial - C 1 : Polynomial (integral_closure_of_poly_in_alg_closure s)) χ
    (Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (monic_X_pow_sub_C 1 quadratic_form_real_part_nonnegativity) (by
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, eval_sub, eval_pow,
        eval_X, eval_C, (Complex.isPrimitiveRoot_exp _ quadratic_form_real_part_nonnegativity).pow_eq_one, sub_self])
  have h_zeta_pow : ζ ^ d.factorial = 1 := by
    have h := h_root_lifting_2
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  have height_zero_one_bound : ∀ n : ℤ, n.natAbs ≤ 1 → bounded_growth_embeddings N 0 (n : integral_closure_of_poly_in_alg_closure s) := fun n hn =>
    bound_nat_abs_le_pow hH hN (by simpa using hn)
  have card_zeta_le_h : bounded_growth_embeddings N 1 ζ := hR N 0 s _ ζ hN (monic_X_pow_sub_C 1 quadratic_form_real_part_nonnegativity) (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs
      all_goals first
        | simpa using height_zero_one_bound 0 (by simp)
        | simpa using height_zero_one_bound 1 (by simp)
        | simpa using height_zero_one_bound (-1) (by simp)) h_root_lifting_2
  obtain ⟨A₁, -, adjoin_roots_bound_2, h_compatibility_2, divisor_bound_2⟩ := adjoin_roots_finite_dimensional_bound b r
    (⊥ : IntermediateField (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) (fun i => (w i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))
    (fun i => (S.eqn i).map (algebraMap (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))) (fun i => (S.monic_height_bound i).1.map _)
    (fun i k => by
      rw [coeff_map, IsScalarTower.algebraMap_apply (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by
      rw [IsScalarTower.algebraMap_eq (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s), ← Polynomial.map_map]
      exact root_preserved_under_map (w_choice i))
    (fun i => natDegree_map_le.trans (S.monic_height_bound i).2.1.1)
  haveI := h_compatibility_2
  obtain ⟨A₂, good_seq_props, h_finite_dim_2, fiber_finite, h_adjoin_bound_3⟩ := adjoin_root_finite_dimensional_bound A₁ (ζ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)
    (X ^ d.factorial - C 1) (monic_X_pow_sub_C 1 quadratic_form_real_part_nonnegativity)
    (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      exact A₁.sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp))
    (by
      have h := congrArg Subtype.val h_zeta_pow
      push_cast at h
      rw [eval_sub, eval_pow, eval_X, eval_C, h, sub_self])
  haveI := fiber_finite
  have hT : ∀ P : mv_poly_over_int s, ((poly_to_integral_closure_map P : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
      algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) P) := fun P =>
    (IsScalarTower.algebraMap_apply (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) P).symm.trans
      (IsScalarTower.algebraMap_apply (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) P)
  have embedding_in_a2 : ∀ o, (variable_embedding_root_adjoining_and_growth_bounds w o : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ A₂ := by
    rintro (j | i)
    · show ((poly_to_integral_closure_map (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ A₂
      rw [hT]
      exact A₂.algebraMap_mem _
    · exact good_seq_props (adjoin_roots_bound_2 i)
  have coeff_in_a2 : ∀ k, ((constructed_monic_polynomial S w).map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))).coeff k ∈ A₂ := by
    intro k
    rw [coeff_map, constructed_monic_polynomial, monic_plus_lower_coeff]
    split_ifs
    · rw [scaled_weighted_sum, weighted_sum_construction_root_adjoining_and_growth_bounds, map_mul, map_intCast, map_sum]
      refine A₂.mul_mem (intCast_mem A₂ _) (A₂.sum_mem fun o _ => ?_)
      rw [map_mul, map_intCast]
      exact A₂.mul_mem (intCast_mem A₂ _) (embedding_in_a2 o)
    · rw [map_one]
      exact A₂.one_mem
    · rw [map_zero]
      exact A₂.zero_mem
  obtain ⟨A₃, h_adjoin_bound_2, term_wdfgdn, adjoin_roots_bound, h_adjoin_bound⟩ := adjoin_roots_finite_dimensional_bound d d A₂
    (fun i => (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) (fun _ => (constructed_monic_polynomial S w).map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)))
    (fun _ => hqm.map _) (fun _ => coeff_in_a2)
    (fun i => root_preserved_under_map (by rw [hq_mem]; exact product_linear_factors_is_root y i))
    (fun _ => natDegree_map_le.trans h_fourth_component_3.le)
  have h_aux_5 : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) A₃ ≤ b ^ (3 * b) := by
    rw [IntermediateField.finrank_bot, one_mul] at divisor_bound_2
    rw [natDegree_X_pow_sub_C] at h_adjoin_bound_3
    calc Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) A₃ ≤ b ^ r * d.factorial * d ^ d :=
          h_adjoin_bound.trans (Nat.mul_le_mul_right _ (h_adjoin_bound_3.trans (Nat.mul_le_mul_right _ divisor_bound_2)))
      _ ≤ b ^ b * b ^ b * b ^ b := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) ?_) ?_
          · exact (Nat.factorial_le_pow d).trans
              ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
          · exact (Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb)
      _ = b ^ (3 * b) := by ring
  let g : Fin (d + 1) → integral_closure_of_poly_in_alg_closure s := Fin.cases ζ y
  have gk_in_a3 : ∀ k, (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ A₃ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact h_adjoin_bound_2 h_finite_dim_2
    · exact term_wdfgdn i
  have hadj : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (adjoin (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Set.range fun k => (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))) ≤
      bound_function_b_root_adjoining_and_growth_bounds b := by
    haveI := adjoin_roots_bound
    refine (IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 ?_)).trans
      (h_aux_5.trans (b_pow_3b_leq_bound b))
    rintro _ ⟨k, rfl⟩
    exact gk_in_a3 k
  have bounded_embeddings : ∀ k, bounded_growth_embeddings N (bound_function_b_root_adjoining_and_growth_bounds b) (g k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact bound_monotone_in_level hH hN card_zeta_le_h (by have := quadratic_leq_bound b; omega)
    · exact bound_monotone_in_level hH hN (h_witness_14 i) (quadratic_leq_bound b)
  obtain ⟨Θ, h_growth_bounds, h_tower_4, tower_bound⟩ := h_one_le_prod (partial_sum_function G₁) (partial_sum_monotone_root_adjoining_and_growth_bounds G₁)
    (partial_sum_dominates_term G₁) N (bound_function_b_root_adjoining_and_growth_bounds b) s (d + 1) g hN
    (by have := quadratic_leq_bound b; nlinarith) bounded_embeddings hadj
  refine ⟨{ Θ := Θ
            hΘ := ⟨bound_monotone_in_level hH hN h_growth_bounds ((Nat.le_add_right _ _).trans (hG b)), h_tower_4.trans hbG⟩
            χ := χ
            hχ := hχ
            g₀ := S.scale
            hg := ⟨S.scale_nonzero_bound.1, S.scale_nonzero_bound.2.trans (Nat.pow_le_pow_right (by omega)
              ((by have := quadratic_leq_bound b; nlinarith : b ≤ bound_function_b_root_adjoining_and_growth_bounds b).trans hbG))⟩
            y := y
            hy := fun i => ⟨tower_bound i.succ, bound_monotone_in_level hH hN (h_witness_14 i) ((quadratic_leq_bound b).trans hbG),
              third_component i⟩
            ζ := ζ
            hζ := ⟨tower_bound 0, h_zeta_pow, by rw [h_root_lifting]; exact Complex.isPrimitiveRoot_exp _ quadratic_form_real_part_nonnegativity⟩
            coords := exists_integer_poly_evaluating_to_X_j S w y hq_mem }⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.root_adjoining_and_growth_bounds
