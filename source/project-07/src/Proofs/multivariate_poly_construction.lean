module
public import Proofs.diophantine_height_bounds
public import Proofs.empty_module_42

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
namespace multivariate_poly_construction
open Polynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Real

abbrev variable_type_a (d n : ℕ) : Type := (Fin d × Fin (n + 1)) ⊕ (Fin 3 × Fin (n + 1)) ⊕ Fin 3

variable {d n : ℕ}

section Field
variable {k : Type} [Field k]

def cramer_vector (u : variable_type_a d n → k) : k[X][X] :=
  ∑ i : Fin d, monomial i (∑ j : Fin (n + 1), monomial j (u (.inl (i, j))))

def build_aux_poly (u : variable_type_a d n → k) (c : Fin 3) : k[X] :=
  ∑ j : Fin (n + 1), monomial j (u (.inr (.inl (c, j))))

private theorem sum_ite_eq_2 {R : Type} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (i : ℕ) :
    ∑ t : Fin m, (if (t : ℕ) = i then f t else 0) = if h : i < m then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h' : (t : ℕ) = i) => h (by have := t.isLt; omega)

theorem coeff_univariate_of_color (u : variable_type_a d n → k) (c : Fin 3) (j : ℕ) :
    (build_aux_poly u c).coeff j = if h : j < n + 1 then u (.inr (.inl (c, ⟨j, h⟩))) else 0 := by
  simp only [build_aux_poly, finsetSum_coeff, coeff_monomial]
  exact sum_ite_eq_2 (fun t : Fin (n + 1) => u (.inr (.inl (c, t)))) j

theorem coeff_bivariate_of_indices (u : variable_type_a d n → k) (i j : ℕ) : ((cramer_vector u).coeff i).coeff j =
    if h : i < d then (if h' : j < n + 1 then u (.inl (⟨i, h⟩, ⟨j, h'⟩)) else 0) else 0 := by
  have hi : (cramer_vector u).coeff i = if h : i < d then
      ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (⟨i, h⟩, j))) else 0 := by
    simp only [cramer_vector, finsetSum_coeff, coeff_monomial]
    exact sum_ite_eq_2 (fun t : Fin d => ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (t, j)))) i
  rw [hi]
  by_cases h : i < d
  · simp only [dite_eq_left h, finsetSum_coeff, coeff_monomial]
    exact sum_ite_eq_2 (fun t : Fin (n + 1) => u (.inl (⟨i, h⟩, t))) j
  · simp [dite_eq_right h]

theorem natDegree_univariate_le_n (u : variable_type_a d n → k) (c : Fin 3) : (build_aux_poly u c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [coeff_univariate_of_color, dite_eq_right (by omega)]

theorem natDegree_bivariate_lt_d (u : variable_type_a d n → k) (hd : 0 < d) : (cramer_vector u).natDegree < d := by
  have : (cramer_vector u).natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    ext j
    rw [coeff_bivariate_of_indices, dite_eq_right (by omega)]
    simp
  omega

theorem natDegree_coeff_le_n (u : variable_type_a d n → k) (i : ℕ) : ((cramer_vector u).coeff i).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_bivariate_of_indices]
    split_ifs <;> first | omega | rfl

theorem eval_univariate_sum (u : variable_type_a d n → k) (c : Fin 3) (v : k) :
    (build_aux_poly u c).eval v = ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * v ^ (j : ℕ) := by
  simp [build_aux_poly, eval_finsetSum]

theorem evalEval_bivariate_sum (u : variable_type_a d n → k) (x y : k) : (cramer_vector u).evalEval x y =
    ∑ i : Fin d, ∑ j : Fin (n + 1), u (.inl (i, j)) * (x ^ (j : ℕ) * y ^ (i : ℕ)) := by
  simp [cramer_vector, Polynomial.evalEval, eval_finsetSum, mul_assoc]

end Field

section System

abbrev mv_polynomial_var (x : variable_type_a d n) : MvPolynomial (variable_type_a d n) ℤ := MvPolynomial.X x

def eval_poly_z (z : Fin 2 → ℤ) : MvPolynomial (variable_type_a d n) ℤ :=
  ∑ i : Fin d, ∑ j : Fin (n + 1), MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mv_polynomial_var (.inl (i, j))

def binomial_like_sum (c : Fin 3) (a b : MvPolynomial (variable_type_a d n) ℤ) (e : ℕ) : MvPolynomial (variable_type_a d n) ℤ :=
  ∑ j : Fin (n + 1), mv_polynomial_var (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)

def color_zero_poly (t : ℤ) : MvPolynomial (variable_type_a d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (t ^ (j : ℕ)) * mv_polynomial_var (.inr (.inl (0, j)))

def corrected_polynomials (z : Fin 2 → ℤ) : MvPolynomial (variable_type_a d n) ℤ :=
  MvPolynomial.C (z 0) * (eval_poly_z z - mv_polynomial_var (.inr (.inr 0)) * color_zero_poly (z 0)) *
    (eval_poly_z z - mv_polynomial_var (.inr (.inr 1)) * color_zero_poly (z 0)) *
      binomial_like_sum 2 (eval_poly_z z) (color_zero_poly (z 0)) n - binomial_like_sum 1 (eval_poly_z z) (color_zero_poly (z 0)) (n + 2)

def cross_product_2x3 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (variable_type_a d n) ℤ :=
  mv_polynomial_var (.inl (i₀, j₀)) * mv_polynomial_var (.inr (.inl (0, e))) -
    mv_polynomial_var (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then mv_polynomial_var (.inr (.inl (0, j₀))) else 0)

def discriminant_polynomial_multivariate_poly_construction (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (variable_type_a d n) ℤ :=
  mv_polynomial_var (.inr (.inr 2)) * (mv_polynomial_var (.inr (.inr 0)) - mv_polynomial_var (.inr (.inr 1))) *
    binomial_like_sum 1 (mv_polynomial_var (.inr (.inr 0))) 1 n * binomial_like_sum 1 (mv_polynomial_var (.inr (.inr 1))) 1 n *
      mv_polynomial_var (.inr (.inl (0, e))) * cross_product_2x3 i₀ i₁ j₀ e - 1

def polynomial_system_ideal (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    Set (MvPolynomial (variable_type_a d n) ℤ) :=
  insert (discriminant_polynomial_multivariate_poly_construction i₀ i₁ j₀ e) (corrected_polynomials '' {z | z ∈ T ∧ z 0 ∉ E})

end System

section Values
variable {k : Type} [Field k] (u : variable_type_a d n → k)

theorem aeval_binomial_like_sum (c : Fin 3) (a b : MvPolynomial (variable_type_a d n) ℤ) (e : ℕ) :
    MvPolynomial.aeval u (binomial_like_sum c a b e) =
      ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * MvPolynomial.aeval u a ^ (j : ℕ) * MvPolynomial.aeval u b ^ (e - j) := by
  simp [binomial_like_sum]

theorem sum_binomial_eval_relation (c : Fin 3) {a b : k} (hb : b ≠ 0) {e : ℕ} (he : n ≤ e) :
    ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j) = b ^ e * (build_aux_poly u c).eval (a / b) := by
  rw [eval_univariate_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  rw [hm, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem aeval_univariate_eval (t : ℤ) : MvPolynomial.aeval u (color_zero_poly t) = (build_aux_poly u 0).eval (t : k) := by
  rw [eval_univariate_sum]
  simp [color_zero_poly, mul_comm]

theorem aeval_bivariate_eval (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (eval_poly_z z) = (cramer_vector u).evalEval (z 0 : k) (z 1 : k) := by
  rw [evalEval_bivariate_sum]
  simp [eval_poly_z, mul_comm]

theorem eval_main_polynomial (z : Fin 2 → ℤ) (hb : (build_aux_poly u 0).eval (z 0 : k) ≠ 0) :
    MvPolynomial.aeval u (corrected_polynomials z) = (build_aux_poly u 0).eval (z 0 : k) ^ (n + 2) *
      (z 0 * (valuation_apply_x (cramer_vector u) (build_aux_poly u 0) z - u (.inr (.inr 0))) *
        (valuation_apply_x (cramer_vector u) (build_aux_poly u 0) z - u (.inr (.inr 1))) *
          (build_aux_poly u 2).eval (valuation_apply_x (cramer_vector u) (build_aux_poly u 0) z) -
        (build_aux_poly u 1).eval (valuation_apply_x (cramer_vector u) (build_aux_poly u 0) z)) := by
  simp only [corrected_polynomials, map_sub, map_mul, aeval_binomial_like_sum, aeval_univariate_eval, aeval_bivariate_eval,
    MvPolynomial.aeval_X, eq_intCast, map_intCast]
  rw [sum_binomial_eval_relation u 2 hb le_rfl, sum_binomial_eval_relation u 1 hb (by omega)]
  have boolean_component_weight : (cramer_vector u).evalEval (z 0 : k) (z 1 : k) =
      valuation_apply_x (cramer_vector u) (build_aux_poly u 0) z * (build_aux_poly u 0).eval (z 0 : k) := by
    rw [valuation_apply_x, div_mul_cancel₀ _ hb]
  rw [show (cramer_vector u).evalEval (z 0 : k) (z 1 : k) / (build_aux_poly u 0).eval (z 0 : k) =
    valuation_apply_x (cramer_vector u) (build_aux_poly u 0) z from rfl, boolean_component_weight]
  ring

theorem aeval_formula_multivariate_poly_construction_3 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial.aeval u (cross_product_2x3 i₀ i₁ j₀ e) =
    u (.inl (i₀, j₀)) * u (.inr (.inl (0, e))) -
      u (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then u (.inr (.inl (0, j₀))) else 0) := by
  simp only [cross_product_2x3, map_sub, map_mul, MvPolynomial.aeval_X]
  split_ifs <;> simp

theorem aeval_formula_multivariate_poly_construction_4 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    MvPolynomial.aeval u (discriminant_polynomial_multivariate_poly_construction i₀ i₁ j₀ e) = u (.inr (.inr 2)) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) *
      (build_aux_poly u 1).eval (u (.inr (.inr 0))) * (build_aux_poly u 1).eval (u (.inr (.inr 1))) *
        u (.inr (.inl (0, e))) * MvPolynomial.aeval u (cross_product_2x3 i₀ i₁ j₀ e) - 1 := by
  simp only [discriminant_polynomial_multivariate_poly_construction, map_sub, map_mul, map_one, aeval_binomial_like_sum, MvPolynomial.aeval_X]
  rw [sum_binomial_eval_relation u 1 one_ne_zero le_rfl, sum_binomial_eval_relation u 1 one_ne_zero le_rfl]
  simp

end Values

section Data

theorem satisfaction_transfer {F : Type} [Field F] [CharZero F] (S : F → Prop) (h_regulator_bound : S 0) {T : Finset (Fin 2 → ℤ)}
    {E : Finset ℤ} (hE : E.card ≤ n) {i₀ i₁ : Fin d} (hi₁ : (i₁ : ℕ) = 0) {j₀ e : Fin (n + 1)}
    (u : variable_type_a d n → F) (hS : ∀ x, S (u x)) (hu : common_zero_of_integer_set (polynomial_system_ideal T E i₀ i₁ j₀ e) u) :
    quadratic_factorization_of_rational_function S d (2 * n) T := by
  classical
  have hinv := hu _ (Set.mem_insert _ _)
  rw [aeval_formula_multivariate_poly_construction_4, sub_eq_zero] at hinv
  have kernel_nonzero := one_ne_zero (α := F)
  rw [← hinv] at kernel_nonzero
  simp only [mul_ne_zero_iff] at kernel_nonzero
  obtain ⟨⟨⟨⟨⟨-, hαβ⟩, hpα⟩, prime_dvd_pow⟩, hbe⟩, hm⟩ := kernel_nonzero
  have hcoeff : ∀ c : Fin 3, ∀ j, S ((build_aux_poly u c).coeff j) := fun c j => by
    rw [coeff_univariate_of_color]
    split_ifs
    exacts [hS _, h_regulator_bound]
  have hB : build_aux_poly u 0 ≠ 0 := fun h => hbe (by
    have := congrArg (fun q : F[X] => q.coeff e) h
    simp only [coeff_univariate_of_color, dite_eq_left e.isLt, coeff_zero] at this
    exact this)
  refine ⟨cramer_vector u, build_aux_poly u 0, build_aux_poly u 1, build_aux_poly u 2, u (.inr (.inr 0)), u (.inr (.inr 1)),
    E ∪ ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (build_aux_poly u 0).eval (t : F) = 0),
    ⟨natDegree_bivariate_lt_d u (Nat.zero_lt_of_lt i₀.isLt), fun i => (natDegree_coeff_le_n u i).trans
      (by omega), hB, (natDegree_univariate_le_n u 0).trans (by omega), fun i j => ?_, hcoeff 0⟩, ?_, sub_ne_zero.1 hαβ,
    hpα, prime_dvd_pow, (natDegree_univariate_le_n u 1).trans (by omega), (natDegree_univariate_le_n u 2).trans (by omega), hS _, hS _,
    fun j => ⟨hcoeff 1 j, hcoeff 2 j⟩, ?_, ?_⟩
  · rw [coeff_bivariate_of_indices]
    split_ifs
    exacts [hS _, h_regulator_bound, h_regulator_bound]
  · intro c hc
    have key : ∀ (i : Fin d) (j : Fin (n + 1)),
        u (.inl (i, j)) = if (i : ℕ) = 0 then c * u (.inr (.inl (0, j))) else 0 := by
      intro i j
      have h := congrArg (fun A : F[X][X] => (A.coeff i).coeff j) hc
      simp only [coeff_bivariate_of_indices, coeff_C] at h
      rw [dite_eq_left i.isLt, dite_eq_left j.isLt] at h
      rw [h]
      split_ifs <;> simp [coeff_univariate_of_color, not_lt.2 (Fin.is_le j)]
    refine hm ?_
    rw [aeval_formula_multivariate_poly_construction_3, key i₀ j₀, key i₁ e, hi₁]
    split_ifs <;> simp_all
    ring
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (build_aux_poly u 0).eval (t : F) = 0).card ≤ n := by
      refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : F)) (t := (build_aux_poly u 0).roots.toFinset) ?_
        (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_univariate_le_n u 0)))
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      simp [Multiset.mem_toFinset, mem_roots hB, ht.2]
    omega
  · intro z hz h_z_bounded
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and] at h_z_bounded
    have hb : (build_aux_poly u 0).eval (z 0 : F) ≠ 0 := h_z_bounded.2 ⟨z, hz, rfl⟩
    refine ⟨hb, ?_⟩
    have h := hu _ (Set.mem_insert_of_mem _ ⟨z, ⟨hz, h_z_bounded.1⟩, rfl⟩)
    rw [eval_main_polynomial u z hb, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left (pow_ne_zero _ hb))

end Data

section Zero
variable {k : Type} [Field k]

theorem existence_of_evaluation_point_multivariate_poly_construction {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {A : k[X][X]} {B p r : k[X]} {α β : k}
    (hA : A.natDegree < d) (coeff_is_algebraic : ∀ i, (A.coeff i).natDegree ≤ n) (hB : B.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (hαβ : α ≠ β) (hpα : p.eval α ≠ 0) (prime_dvd_pow : p.eval β ≠ 0)
    (hT : ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧
      z 0 * (valuation_apply_x A B z - α) * (valuation_apply_x A B z - β) * r.eval (valuation_apply_x A B z) = p.eval (valuation_apply_x A B z))
    {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hbe : B.coeff e ≠ 0)
    (hm : (A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0) ≠ 0) :
    ∃ u : variable_type_a d n → k, common_zero_of_integer_set (polynomial_system_ideal T E i₀ i₁ j₀ e) u := by
  have kernel_nonzero : (α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hαβ) hpα) prime_dvd_pow) hbe) hm
  obtain ⟨w, hw⟩ : ∃ w : k, 1 = w * ((α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0))) :=
    ⟨_, (inv_mul_cancel₀ kernel_nonzero).symm⟩
  set u : variable_type_a d n → k := Sum.elim (fun x => (A.coeff x.1).coeff x.2)
    (Sum.elim (fun x => (![B, p, r] x.1).coeff x.2) ![α, β, w])
  have coefficients_realizable_as_mvpolynomials : ∀ c : Fin 3, build_aux_poly u c = ![B, p, r] c := by
    intro c
    ext j
    rw [coeff_univariate_of_color]
    split_ifs with h
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      fin_cases c <;> simp <;> omega
  have hnum : cramer_vector u = A := by
    ext i j
    rw [coeff_bivariate_of_indices]
    split_ifs with h h'
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt ((coeff_is_algebraic i).trans_lt (by omega))).symm
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)]
      simp
  have h0 : build_aux_poly u 0 = B := coefficients_realizable_as_mvpolynomials 0
  have h1 : build_aux_poly u 1 = p := coefficients_realizable_as_mvpolynomials 1
  have h2 : build_aux_poly u 2 = r := coefficients_realizable_as_mvpolynomials 2
  refine ⟨u, fun f hf => ?_⟩
  rcases hf with rfl | ⟨z, ⟨hz, h_z_bounded⟩, rfl⟩
  · rw [aeval_formula_multivariate_poly_construction_4, aeval_formula_multivariate_poly_construction_3, h1]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [sub_eq_zero, hw]
    split_ifs <;> simp <;> ring
  · obtain ⟨hb, hz'⟩ := hT z hz h_z_bounded
    rw [← h0] at hb
    rw [eval_main_polynomial u z hb, hnum, h0, h1, h2]
    simp [u, hz']
end Zero

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

def tendsto_cubic_bound (e s : ℕ) (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ e ∧ main_estimates_and_descent s P

theorem tendsto_cubic_bound.mono {e e' s s' : ℕ} {P : MvPolynomial σ ℤ} (h : tendsto_cubic_bound e s P) (he : e ≤ e') (hs : s ≤ s') :
    tendsto_cubic_bound e' s' P :=
  ⟨h.1.trans he, (bounded_poly_closure_properties_hold σ σ s s' P 0).1 hs h.2⟩

theorem variable_bounded_degree_and_size (x : σ) : tendsto_cubic_bound 1 1 (MvPolynomial.X x : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_X x).le, (bounded_poly_closure_properties_hold σ σ 0 0 0 0).2.2.1 x⟩

theorem degree_le_or_zero_zero_poly (e s : ℕ) : tendsto_cubic_bound e s (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, (bounded_poly_closure_properties_hold σ σ s 0 0 0).2.1⟩

theorem constant_bounded_degree_and_size {s : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ s) : tendsto_cubic_bound 0 s (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_C m).le, (bounded_poly_closure_properties_hold σ σ s 0 0 0).2.2.2.1 m h⟩

theorem one_bounded_degree_and_size (e s : ℕ) : tendsto_cubic_bound e s (1 : MvPolynomial σ ℤ) := by
  simpa using (constant_bounded_degree_and_size (σ := σ) (s := s) (m := 1) (by simp [Nat.one_le_two_pow])).mono (Nat.zero_le e) le_rfl

theorem tendsto_cubic_bound.sub_2 {e s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : tendsto_cubic_bound e s P) (hQ : tendsto_cubic_bound e s Q) : tendsto_cubic_bound e (s + 1) (P - Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [sub_eq_add_neg]
  exact (bounded_poly_closure_properties_hold σ σ s s P (-Q)).2.2.2.2.2.1 hP.2 ((bounded_poly_closure_properties_hold σ σ s s Q 0).2.2.2.2.1 hQ.2)

theorem tendsto_cubic_bound.mul {e e' s s' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : tendsto_cubic_bound e s P) (hQ : tendsto_cubic_bound e' s' Q) :
    tendsto_cubic_bound (e + e') (s + s') (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.1 hQ.1),
    (bounded_poly_closure_properties_hold σ σ s s' P Q).2.2.2.2.2.2.1 hP.2 hQ.2⟩

theorem tendsto_cubic_bound.pow {e s : ℕ} {P : MvPolynomial σ ℤ} (hP : tendsto_cubic_bound e s P) (m : ℕ) : tendsto_cubic_bound (m * e) (m * s) (P ^ m) :=
  ⟨(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1),
    (bounded_poly_closure_properties_hold σ σ s 0 P 0).2.2.2.2.2.2.2.1 hP.2 m⟩

theorem height_sum_bound_multivariate_poly_construction {ι : Type} {e s : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ t, tendsto_cubic_bound e s (f i)) :
    tendsto_cubic_bound e (s + t.card) (∑ i ∈ t, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bounded_poly_closure_properties_hold σ ι s 0 0 0
  exact ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1),
    (hsum t f fun i hi => (h i hi).2).1⟩

theorem tendsto_cubic_bound.height_implies {e s : ℕ} {P : MvPolynomial σ ℤ} (h : tendsto_cubic_bound e s P) : basis_structure e s P := by
  refine ⟨h.1, ?_⟩
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h.2.2
  have exp_nilpotent_intertiner : (2 : ℝ) ^ s ≤ exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) s
  refine le_trans (le_of_eq ?_) (h2.trans exp_nilpotent_intertiner)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

end approximation_condition_weighted_triple_approximation

section coefficient_sum_properties
variable {L : ℕ}

theorem height_of_multivariate_poly_construction_2 (hdn : d ≤ n) {z : Fin 2 → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2 ^ L) :
    tendsto_cubic_bound 1 ((2 * n + 1) * L + 2 * n + 2) (eval_poly_z (d := d) (n := n) z) := by
  have log_height_bound_2 : ∀ (i : Fin d) (j : Fin (n + 1)), tendsto_cubic_bound 1 (2 * n * L + 1)
      (MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mv_polynomial_var (d := d) (n := n) (.inl (i, j))) := by
    intro i j
    refine ((constant_bounded_degree_and_size ?_).mul (variable_bounded_degree_and_size _)).mono (by omega) le_rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    have hi : (i : ℕ) ≤ n := (Nat.le_of_lt i.isLt).trans hdn
    calc (z 0).natAbs ^ (j : ℕ) * (z 1).natAbs ^ (i : ℕ) ≤ (2 ^ L) ^ (j : ℕ) * (2 ^ L) ^ (i : ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hz 0) _) (Nat.pow_le_pow_left (hz 1) _)
      _ = 2 ^ (L * j + L * i) := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (2 * n * L) := Nat.pow_le_pow_right (by norm_num) (by
          calc L * j + L * i ≤ L * n + L * n := add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hi)
            _ = 2 * n * L := by ring)
  have := height_sum_bound_multivariate_poly_construction Finset.univ _ fun i (_ : i ∈ Finset.univ) =>
    height_sum_bound_multivariate_poly_construction Finset.univ _ fun j (_ : j ∈ Finset.univ) => log_height_bound_2 i j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem height_of_multivariate_poly_construction_3 {t : ℤ} (ht : t.natAbs ≤ 2 ^ L) :
    tendsto_cubic_bound 1 ((2 * n + 1) * L + 2 * n + 2) (color_zero_poly (d := d) (n := n) t) := by
  have log_height_bound_2 : ∀ j : Fin (n + 1), tendsto_cubic_bound 1 (n * L + 1)
      (MvPolynomial.C (t ^ (j : ℕ)) * mv_polynomial_var (d := d) (n := n) (.inr (.inl (0, j)))) := by
    intro j
    refine ((constant_bounded_degree_and_size ?_).mul (variable_bounded_degree_and_size _)).mono (by omega) le_rfl
    rw [Int.natAbs_pow]
    calc t.natAbs ^ (j : ℕ) ≤ (2 ^ L) ^ (j : ℕ) := Nat.pow_le_pow_left ht _
      _ = 2 ^ (L * j) := by rw [pow_mul]
      _ ≤ 2 ^ (n * L) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.isLt))
  have := height_sum_bound_multivariate_poly_construction Finset.univ _ fun j (_ : j ∈ Finset.univ) => log_height_bound_2 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem height_of_multivariate_poly_construction_4 {s e : ℕ} {a b : MvPolynomial (variable_type_a d n) ℤ} (ha : tendsto_cubic_bound 1 s a) (hb : tendsto_cubic_bound 1 s b)
    (hs : 1 ≤ s) (he : n ≤ e) (c : Fin 3) : tendsto_cubic_bound (e + 1) ((e + 1) * s + (n + 1)) (binomial_like_sum c a b e) := by
  have log_height_bound_2 : ∀ j : Fin (n + 1), tendsto_cubic_bound (e + 1) ((e + 1) * s)
      (mv_polynomial_var (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)) := by
    intro j
    have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
    have h1 : 1 + (j : ℕ) * 1 + (e - j) * 1 = e + 1 := by omega
    have h2 : s + (j : ℕ) * s + (e - j) * s = (e + 1) * s := by
      rw [← h1]
      ring
    exact ((((variable_bounded_degree_and_size _).mono le_rfl hs).mul (ha.pow j)).mul (hb.pow (e - j))).mono h1.le h2.le
  have := height_sum_bound_multivariate_poly_construction Finset.univ _ fun j (_ : j ∈ Finset.univ) => log_height_bound_2 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem height_of_elements {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hdn : d ≤ n)
    (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ L) : ∀ f ∈ polynomial_system_ideal T E i₀ i₁ j₀ e,
      tendsto_cubic_bound ((n + 3) ^ 2) ((2 * n + 8) * ((2 * n + 1) * L + 2 * n + 2) + 2 * n + 4) f := by
  set S := (2 * n + 1) * L + 2 * n + 2 with hS
  have hX : ∀ x : variable_type_a d n, tendsto_cubic_bound 1 S (mv_polynomial_var x) := fun x => (variable_bounded_degree_and_size x).mono le_rfl (by omega)
  have h1 : tendsto_cubic_bound 1 S (1 : MvPolynomial (variable_type_a d n) ℤ) := one_bounded_degree_and_size 1 S
  rintro f (rfl | ⟨z, ⟨hypothesis_z, -⟩, rfl⟩)
  · have hαβ := (hX (.inr (.inr 0))).sub_2 (hX (.inr (.inr 1)))
    have hpα := height_of_multivariate_poly_construction_4 (hX (.inr (.inr 0))) h1 (by omega) le_rfl 1
    have prime_dvd_pow := height_of_multivariate_poly_construction_4 (hX (.inr (.inr 1))) h1 (by omega) le_rfl 1
    have h_weierstrass_eval : tendsto_cubic_bound 1 S (if (i₀ : ℕ) = 0 then mv_polynomial_var (d := d) (n := n) (.inr (.inl (0, j₀))) else 0) := by
      split_ifs
      exacts [hX _, degree_le_or_zero_zero_poly 1 S]
    have exists_orthogonal_nilpotent_element := ((hX (.inl (i₀, j₀))).mul (hX (.inr (.inl (0, e))))).sub_2 ((hX (.inl (i₁, e))).mul h_weierstrass_eval)
    have H_product_rule := (((((hX (.inr (.inr 2))).mul hαβ).mul hpα).mul prime_dvd_pow).mul (hX (.inr (.inl (0, e))))).mul exists_orthogonal_nilpotent_element
    exact (H_product_rule.mono (by nlinarith) (by nlinarith)).sub_2 (one_bounded_degree_and_size _ _)
  · have hA := height_of_multivariate_poly_construction_2 (d := d) hdn (hz z hypothesis_z)
    have hB := height_of_multivariate_poly_construction_3 (d := d) (n := n) (hz z hypothesis_z 0)
    have hC : tendsto_cubic_bound 1 S (MvPolynomial.C (z 0) : MvPolynomial (variable_type_a d n) ℤ) :=
      (constant_bounded_degree_and_size ((hz z hypothesis_z 0).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))).mono (by omega) le_rfl
    have hD : ∀ x, tendsto_cubic_bound 2 (S + S + 1) (eval_poly_z (d := d) (n := n) z - mv_polynomial_var x * color_zero_poly (z 0)) :=
      fun x => (hA.mono (by omega) (by omega)).sub_2 ((hX x).mul hB)
    have h2 := height_of_multivariate_poly_construction_4 hA hB (by omega) le_rfl 2
    have h3 := height_of_multivariate_poly_construction_4 hA hB (by omega) (by omega : n ≤ n + 2) 1
    have H_product_rule := ((hC.mul (hD (.inr (.inr 0)))).mul (hD (.inr (.inr 1)))).mul h2
    exact (H_product_rule.mono (by nlinarith) (by nlinarith)).sub_2 (h3.mono (by nlinarith) (by nlinarith))

end coefficient_sum_properties

section Bounds

theorem natAbs_bound_from_exp {J : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ exp J) : m.natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := by
  have h1 : exp J ≤ exp (⌈J⌉₊ : ℝ) := exp_le_exp.2 (Nat.le_ceil J)
  have h2 : exp (⌈J⌉₊ : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈J⌉₊) := by
    rw [← mul_one (⌈J⌉₊ : ℝ), Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by norm_num; linarith [Real.exp_one_lt_d9]) _
  have : ((m.natAbs : ℕ) : ℝ) ≤ ((2 ^ (2 * ⌈J⌉₊) : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast this

def degree_bound_formula_multivariate_poly_construction (n : ℕ) : ℕ := (2 * n + 8) * (6 * n + 4) + 2 * n + 5

theorem iterated_derivation_absolute_value_bound {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G ((n + 3) ^ 2) * (2 * degree_bound_formula_multivariate_poly_construction n) ≤ G' n := by
  have g1 : n + 3 ≤ G^[3] n := hG.1.sum_le_iterate_bound 3 n
  have g2 : (n + 3) ^ 2 ≤ G^[4] n := by
    rw [sq]
    exact hG.1.entropy_subadditive g1 g1
  have eta2_over_eta3_cubed : G ((n + 3) ^ 2) ≤ G^[5] n := hG.1.iterate_bound_apply_g g2
  have analytic_zeta_polynomial_dependence_result : n + 12 ≤ G^[12] n := hG.1.sum_le_iterate_bound 12 n
  have integer_null_vector_existence_result : (n + 12) * (n + 12) ≤ G^[13] n := hG.1.entropy_subadditive analytic_zeta_polynomial_dependence_result analytic_zeta_polynomial_dependence_result
  have auxiliary_lie_divisor_coefficient_bound : (n + 12) * (n + 12) * (n + 12) ≤ G^[14] n := hG.1.entropy_subadditive integer_null_vector_existence_result (hG.1.up analytic_zeta_polynomial_dependence_result (by norm_num))
  have main_hypotheses_implication_lie_lattice_entry_bounds : 2 * degree_bound_formula_multivariate_poly_construction n ≤ G^[14] n := le_trans (by unfold degree_bound_formula_multivariate_poly_construction; nlinarith) auxiliary_lie_divisor_coefficient_bound
  have secondary_hypotheses_implication : G ((n + 3) ^ 2) * (2 * degree_bound_formula_multivariate_poly_construction n) ≤ G^[15] n := hG.1.entropy_subadditive (hG.1.up eta2_over_eta3_cubed (by norm_num)) main_hypotheses_implication_lie_lattice_entry_bounds
  exact hG.le secondary_hypotheses_implication (by norm_num)

theorem support_size_decreases (n K : ℕ) (hK : 1 ≤ K) :
    1 + ((2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) + 2 * n + 4) ≤ degree_bound_formula_multivariate_poly_construction n * K := by
  unfold degree_bound_formula_multivariate_poly_construction
  have h1 : (2 * n + 1) * (2 * K) + 2 * n + 2 ≤ (6 * n + 4) * K := by nlinarith
  have h2 : (2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) ≤ (2 * n + 8) * ((6 * n + 4) * K) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

end Bounds

end multivariate_poly_construction

open Polynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Real multivariate_poly_construction in
theorem lift_implies_diophantine_counting_height_bounds : ∀ (G G' : ℕ → ℕ) (hG : Lift G G') (zero : height_aeval_bounds G), vanishing_weight_condition G' quadratic_factorization_of_rational_function := by
  intro G G' hG zero d n J T hdn left_kernel_of_one_minus_eps hT hD
  obtain ⟨A, B, p, r, α, β, E, ⟨normalized_cross_term, coeff_is_algebraic, hB0, h_polarization, -, -⟩, h_chart_def, hαβ, hpα, prime_dvd_pow, hp, hr, -, -, -, hE, h_17⟩ := hD
  have hd : 0 < d := by omega
  have hbe : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hB0
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.coeff i).coeff j ≠
      ((C (C ((A.coeff 0).coeff B.natDegree / B.coeff B.natDegree) * B)).coeff i).coeff j := by
    by_contra! h
    exact h_chart_def _ (Polynomial.ext fun i => Polynomial.ext fun j => h i j)
  have hi : i < d := by
    by_contra hi
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), coeff_C, ite_eq_right (by omega)]
  have hj : j < n + 1 := by
    by_contra hj
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := A.coeff i) (n := j) ((coeff_is_algebraic i).trans_lt (by omega)), coeff_C]
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (h_polarization.trans_lt (by omega)), mul_zero]
    · rfl
  have hm : (A.coeff i).coeff j * B.coeff B.natDegree -
      (A.coeff 0).coeff B.natDegree * (if i = 0 then B.coeff j else 0) ≠ 0 := by
    intro h0
    refine hij ?_
    rw [coeff_C]
    split_ifs at h0 ⊢ with kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    · rw [coeff_C_mul]
      field_simp
      linear_combination h0
    · rw [mul_zero, sub_zero, mul_eq_zero] at h0
      rw [coeff_zero]
      exact h0.resolve_right hbe
  obtain ⟨u, hu⟩ := existence_of_evaluation_point_multivariate_poly_construction (E := E) (i₀ := ⟨i, hi⟩) (i₁ := ⟨0, hd⟩) (j₀ := ⟨j, hj⟩)
    (e := ⟨B.natDegree, by omega⟩) normalized_cross_term coeff_is_algebraic h_polarization hp hr hαβ hpα prime_dvd_pow h_17 hbe hm
  have hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := fun z hz i => natAbs_bound_from_exp (hT z hz i)
  have hcard : Fintype.card (variable_type_a d n) ≤ (n + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨F, _, _, v, h_j_bound_2, boolean_component_weight, h_approx_bound_10⟩ := zero ((n + 3) ^ 2) _ (variable_type_a d n) _ hcard (Nat.cast_nonneg _)
    (fun f hf => (height_of_elements hdn hz f hf).height_implies) ⟨u, hu⟩
  have hK : 1 ≤ ⌈J⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp; linarith)
  have k_j_eq_j : (⌈J⌉₊ : ℝ) ≤ 2 * J := by linarith [Nat.ceil_lt_add_one (show 0 ≤ J by linarith)]
  have hN := iterated_derivation_absolute_value_bound hG n
  have key : (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
      G' n * J := by
    have h1 : (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
        degree_bound_formula_multivariate_poly_construction n * (2 * J) := by
      have := support_size_decreases n ⌈J⌉₊ hK
      have h' : ((1 + ((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4) : ℕ) : ℝ) ≤
          ((degree_bound_formula_multivariate_poly_construction n * ⌈J⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith [(Nat.cast_nonneg (degree_bound_formula_multivariate_poly_construction n) : (0 : ℝ) ≤ _)]
    have hN' : (G ((n + 3) ^ 2) : ℝ) * (2 * degree_bound_formula_multivariate_poly_construction n) ≤ G' n := by exact_mod_cast hN
    calc (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ))
        ≤ G ((n + 3) ^ 2) * (degree_bound_formula_multivariate_poly_construction n * (2 * J)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = G ((n + 3) ^ 2) * (2 * degree_bound_formula_multivariate_poly_construction n) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hN' (by linarith)
  have h_gap_strict : G ((n + 3) ^ 2) ≤ G' n :=
    le_trans (Nat.le_mul_of_pos_right _ (by unfold degree_bound_formula_multivariate_poly_construction; omega)) hN
  refine ⟨F, _, _, ⟨h_j_bound_2.1.trans h_gap_strict, h_j_bound_2.2.trans key⟩,
    satisfaction_transfer _ ?_ (by omega) rfl v (fun x => (h_approx_bound_10 x).trans key) boolean_component_weight⟩
  simp only [logHeight₁_zero]
  positivity

end valuation_height_bounds_4.diophantine_counting_height_bounds
