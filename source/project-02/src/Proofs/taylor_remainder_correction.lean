module
public import Proofs.witt_eval_approximation
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section Taylor

variable {R : Type*} [CommRing R]

private def second_order_remainder (f : Polynomial R) (a e : R) : R :=
  f.eval (a + e) - f.eval a - f.derivative.eval a * e

private theorem second_order_remainder_difference_factorization (f : Polynomial R) (a e e' : R) :
    ∃ t : R, second_order_remainder f a e - second_order_remainder f a e' =
      (e - e') * (f.derivative.eval (a + e') - f.derivative.eval a + t * (e - e')) := by
  obtain ⟨t, ht⟩ := f.binomExpansion (a + e') (e - e')
  refine ⟨t, ?_⟩
  rw [show a + e' + (e - e') = a + e by ring] at ht
  unfold second_order_remainder
  linear_combination ht

private theorem second_order_remainder_difference_in_product_ideal (f : Polynomial R) (a : R) {I J : Ideal R} {e e' : R}
    (coroot_commutes_with_other_e : e' ∈ I) (left_kernel_of_one_minus_eps : e - e' ∈ J) (hI : e - e' ∈ I) :
    second_order_remainder f a e - second_order_remainder f a e' ∈ J * I := by
  obtain ⟨t, ht⟩ := second_order_remainder_difference_factorization f a e e'
  rw [ht]
  refine Ideal.mul_mem_mul left_kernel_of_one_minus_eps (I.add_mem ?_ (I.mul_mem_left _ hI))
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (a + e') a f.derivative
  rw [hc, add_sub_cancel_left]
  exact I.mul_mem_right _ coroot_commutes_with_other_e

private theorem second_order_remainder_in_ideal (f : Polynomial R) (a : R) {I : Ideal R} {e : R} (he : e ∈ I) :
    second_order_remainder f a e ∈ I := by
  have h := second_order_remainder_difference_in_product_ideal f a (J := I) (zero_mem I) (by rwa [sub_zero]) (by rwa [sub_zero])
  have h0 : second_order_remainder f a 0 = 0 := by simp [second_order_remainder]
  rw [h0, sub_zero] at h
  exact Ideal.mul_le_left h

private theorem second_order_remainder_as_taylor_sum (f : Polynomial R) (a e : R) :
    second_order_remainder f a e =
      ∑ n ∈ Finset.range f.natDegree, (Polynomial.taylor a f).coeff (n + 2) * e ^ (n + 2) := by
  have h := Polynomial.eval_eq_sum_range' (p := Polynomial.taylor a f) (n := f.natDegree + 2)
    (by rw [Polynomial.natDegree_taylor]; omega) e
  rw [Polynomial.taylor_eval, Finset.sum_range_succ', Finset.sum_range_succ',
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, add_comm e a] at h
  rw [second_order_remainder, h]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  ring

private def iterative_correction_sequence (f : Polynomial R) (a w y : R) : ℕ → R
  | 0 => 0
  | k + 1 => -(w * (y + second_order_remainder f a (iterative_correction_sequence f a w y k)))

variable (f : Polynomial R) (a w y : R) {I : Ideal R}

private theorem iterative_correction_in_ideal (hy : y ∈ I) (k : ℕ) : iterative_correction_sequence f a w y k ∈ I := by
  induction k with
  | zero => exact zero_mem I
  | succ k ih => exact neg_mem (I.mul_mem_left _ (add_mem hy (second_order_remainder_in_ideal f a ih)))

private theorem iterative_correction_consecutive_difference_in_ideal_power (hy : y ∈ I) (k : ℕ) :
    iterative_correction_sequence f a w y (k + 1) - iterative_correction_sequence f a w y k ∈ I ^ (k + 1) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact sub_mem (iterative_correction_in_ideal f a w y hy 1) (iterative_correction_in_ideal f a w y hy 0)
  | succ k ih =>
    have hQ := second_order_remainder_difference_in_product_ideal f a (iterative_correction_in_ideal f a w y hy k) ih
      (sub_mem (iterative_correction_in_ideal f a w y hy (k + 1)) (iterative_correction_in_ideal f a w y hy k))
    have h2 : iterative_correction_sequence f a w y (k + 2) =
        -(w * (y + second_order_remainder f a (iterative_correction_sequence f a w y (k + 1)))) := rfl
    have h1 : iterative_correction_sequence f a w y (k + 1) = -(w * (y + second_order_remainder f a (iterative_correction_sequence f a w y k))) :=
      rfl
    have key : iterative_correction_sequence f a w y (k + 2) - iterative_correction_sequence f a w y (k + 1) =
        -w * (second_order_remainder f a (iterative_correction_sequence f a w y (k + 1)) -
          second_order_remainder f a (iterative_correction_sequence f a w y k)) := by
      linear_combination h2 - h1
    rw [key, pow_succ]
    exact Ideal.mul_mem_left _ _ hQ

private theorem approximate_root_modulo_ideal_power (hy : y ∈ I) (m : ℕ) :
    f.eval (a + iterative_correction_sequence f a w y (m + 1)) - f.eval a + y ∈
      I ^ (m + 1) ⊔ Ideal.span {f.derivative.eval a * w - 1} := by
  have hQ := second_order_remainder_difference_in_product_ideal f a (iterative_correction_in_ideal f a w y hy m)
    (iterative_correction_consecutive_difference_in_ideal_power f a w y hy m)
    (sub_mem (iterative_correction_in_ideal f a w y hy (m + 1)) (iterative_correction_in_ideal f a w y hy m))
  have key : ∀ e e' : R, e' = -(w * (y + second_order_remainder f a e)) →
      f.eval (a + e') - f.eval a + y = (second_order_remainder f a e' - second_order_remainder f a e) +
        (f.derivative.eval a * w - 1) * -(y + second_order_remainder f a e) := by
    intro e e' coroot_commutes_with_other_e
    unfold second_order_remainder at coroot_commutes_with_other_e ⊢
    linear_combination f.derivative.eval a * coroot_commutes_with_other_e
  rw [key (iterative_correction_sequence f a w y m) (iterative_correction_sequence f a w y (m + 1)) rfl]
  refine add_mem (Ideal.mem_sup_left ((Ideal.mul_le_left : I ^ (m + 1) * I ≤ I ^ (m + 1)) hQ))
    (Ideal.mem_sup_right ?_)
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (f.derivative.eval a * w - 1))

end Taylor

section Weight

open scoped Pointwise

variable {ι κ : Type} [Fintype κ]

private def support_constraint_set (c : ℕ) (a b : ℤ) : Set (ι ⊕ Option κ →₀ ℕ) :=
  {m | (m (.inr none) : ℤ) + a ≤ 2 * ∑ i, (m (.inr (some i)) : ℤ) ∧
    (m.degree : ℤ) + b ≤ 2 * c * ∑ i, (m (.inr (some i)) : ℤ)}

private theorem support_constraint_set_additive (c : ℕ) (a b a' b' : ℤ) :
    support_constraint_set (ι := ι) (κ := κ) c a b + support_constraint_set (ι := ι) (κ := κ) c a' b' ⊆
      support_constraint_set c (a + a') (b + b') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  simp only [support_constraint_set, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_add,
    Finset.sum_add_distrib] at hm hm' ⊢
  constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]

private theorem support_constraint_set_monotone {c : ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b) :
    support_constraint_set (ι := ι) (κ := κ) c a b ⊆ support_constraint_set (ι := ι) (κ := κ) c a' b' :=
  fun _ hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩

variable {c : ℕ}

private theorem restrict_support_monotone {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b)
    {P : MvPolynomial (ι ⊕ Option κ) ℤ} (hP : P ∈ restrictSupport ℤ (support_constraint_set c a b)) :
    P ∈ restrictSupport ℤ (support_constraint_set c a' b') :=
  restrictSupport_mono ℤ (support_constraint_set_monotone ha hb) hP

private theorem restrict_support_mul_ball_containment_transcendence {a b a' b' : ℤ} {P Q : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (support_constraint_set c a b))
    (hQ : Q ∈ restrictSupport ℤ (support_constraint_set c a' b')) :
    P * Q ∈ restrictSupport ℤ (support_constraint_set c (a + a') (b + b')) := by
  refine restrictSupport_mono ℤ (support_constraint_set_additive c a b a' b') ?_
  rw [restrictSupport_add]
  exact Submodule.mul_mem_mul hP hQ

private theorem restrict_support_monomial {a b : ℤ} {m : ι ⊕ Option κ →₀ ℕ} (hm : m ∈ support_constraint_set c a b) :
    monomial m (1 : ℤ) ∈ restrictSupport ℤ (support_constraint_set c a b) :=
  (monomial_mem_restrictSupport ℤ).2 (Or.inl hm)

private theorem restrict_support_one : (1 : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (support_constraint_set c 0 0) :=
  restrict_support_monomial (by simp [support_constraint_set])

private theorem restrict_support_pow {a b : ℤ} {P : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (support_constraint_set c a b)) (n : ℕ) :
    P ^ n ∈ restrictSupport ℤ (support_constraint_set c (n * a) (n * b)) := by
  induction n with
  | zero => simpa using restrict_support_one
  | succ n ih =>
    rw [pow_succ]
    convert restrict_support_mul_ball_containment_transcendence ih hP using 3 <;> push_cast <;> ring

private theorem restrict_support_finset_prod {β : Type} {d : ℕ} (s : Finset β)
    (f : β → MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ i ∈ s, f i ∈ restrictSupport ℤ (support_constraint_set c 0 (-d))) :
    ∏ i ∈ s, f i ∈ restrictSupport ℤ (support_constraint_set c 0 (-(s.card * d : ℕ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using restrict_support_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    convert restrict_support_mul_ball_containment_transcendence (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 3 <;> push_cast
    ring

private theorem restrict_support_X_inr_some (i : κ) : (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (support_constraint_set c 2 (2 * c - 1)) := by
  classical
  refine restrict_support_monomial ?_
  simp [support_constraint_set, Finsupp.single_apply]

private theorem restrict_support_X_inr_none : (X (.inr none) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (support_constraint_set c (-1) (-1)) := by
  classical
  refine restrict_support_monomial ?_
  simp [support_constraint_set]

private theorem restrict_support_X_inl (l : ι) : (X (.inl l) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (support_constraint_set c 0 (-1)) := by
  classical
  refine restrict_support_monomial ?_
  simp [support_constraint_set]

private theorem restrict_support_rename {α : Type} (f : α → ι) (P : MvPolynomial α ℤ) :
    rename (fun x => (Sum.inl (f x) : ι ⊕ Option κ)) P ∈
      restrictSupport ℤ (support_constraint_set c 0 (-(P.totalDegree : ℤ))) := by
  classical
  rw [mem_restrictSupport_iff]
  intro m hm
  have frame_derivative_formula : m (.inr none) = 0 := by
    by_contra h
    have := vars_rename _ P ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
    simp at this
  have hd : m.degree ≤ P.totalDegree :=
    (le_totalDegree hm).trans (totalDegree_rename_le _ P)
  have hs : 0 ≤ ∑ i, (m (.inr (some i)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℤ) * ∑ i, (m (.inr (some i)) : ℤ) := mul_nonneg (Nat.cast_nonneg _) hs
  refine ⟨by simp [frame_derivative_formula]; linarith, ?_⟩
  have : (m.degree : ℤ) ≤ P.totalDegree := by exact_mod_cast hd
  linarith

end Weight

section approximation_condition_weighted_triple_approximation

variable {ι : Type}

private theorem eval_eq_aeval_option_equiv {T : Finset ι} (q : Polynomial (MvPolynomial T ℤ)) (x : ι) :
    eval_multivar_poly_at_point (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q =
      aeval (fun o : Option T => o.elim (X x) fun t => X t.1) ((optionEquivLeft ℤ T).symm q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_multivar_poly_at_point, map_add, Polynomial.eval₂_add] at *; rw [hp, hq]
  | monomial n r =>
    simp [eval_multivar_poly_at_point, optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, bind₁_rename,
      Function.comp_def]
    rfl

private theorem valuation_bound_ball_containment_transcendence {T : Finset ι} {b : ℕ} {q : Polynomial (MvPolynomial T ℤ)}
    (hq : bounded_univariate_poly_of_mv b q) (x : ι) :
    bounded_height_number_field_structure (4 * b + 2) (eval_multivar_poly_at_point (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q) := by
  obtain ⟨-, -, hX, -⟩ := bounded_poly_closure_properties_holds ι ι 1 1 0 0
  have h0 : bounded_height_number_field_structure (2 * b + 1) ((optionEquivLeft ℤ T).symm q) :=
    (bounded_poly_closure_properties_holds T ι b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((optionEquivLeft ℤ T).symm q) (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := (bounded_poly_closure_properties_holds (Option T) ι (2 * b + 1) 1 ((optionEquivLeft ℤ T).symm q) 0
    ).2.2.2.2.2.2.2.2.2.2.2.1 h0
    (fun o : Option T => o.elim (X x) fun t => X t.1) (fun o => by cases o <;> exact hX _)
  rw [eval_eq_aeval_option_equiv]
  convert h1 using 1
  ring

private theorem poly_height_derivative {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv (2 * g) (Polynomial.derivative q) := by
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, -, hC, -, -, hmul, -⟩ := bounded_poly_closure_properties_holds σ σ g g (q.coeff 0) (q.coeff 0)
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hC' : bounded_height_number_field_structure g ((k : MvPolynomial σ ℤ) + 1) := by
      have := hC ((k + 1 : ℕ) : ℤ) (by
        rw [Int.natAbs_natCast]
        exact hk.trans (Nat.lt_two_pow_self).le)
      simpa using this
    have := (bounded_poly_closure_properties_holds σ σ g g (q.coeff (k + 1)) ((k : MvPolynomial σ ℤ) + 1)).2.2.2.2.2.2.1
      (hq.2 _) hC'
    rwa [two_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact (bounded_poly_closure_properties_holds σ σ (2 * g) 0 0 0).2.1

end approximation_condition_weighted_triple_approximation

namespace decomposition_data_ball_containment_transcendence

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι)

private def map_relation_to_extended_vars (l : {l // l ∉ 𝒟.T}) :
    Polynomial (MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ) :=
  (𝒟.ν l).map (rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom

omit [Fintype ι] [DecidableEq ι] in
private theorem alg_hom_eval_relation (φ : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ)
    (hφ : ∀ t : 𝒟.T, φ (X t.1) = X (.inl t.1)) (q : Polynomial (MvPolynomial 𝒟.T ℤ))
    (x : MvPolynomial ι ℤ) :
    φ (eval_multivar_poly_at_point (fun t : 𝒟.T => X t.1) x q) =
      (q.map (rename fun t : 𝒟.T =>
        (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom).eval (φ x) := by
  have h : φ.comp (aeval fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) =
      rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T}) := by
    rw [comp_aeval]
    ext t
    simp [hφ]
  rw [eval_multivar_poly_at_point, Polynomial.eval_map, ← h]
  exact Polynomial.hom_eval₂ q _ φ.toRingHom x

omit [Fintype ι] [DecidableEq ι] in
private theorem rename_rel_eq_eval (l : {l // l ∉ 𝒟.T}) :
    rename Sum.inl (𝒟.rel l) = (𝒟.map_relation_to_extended_vars l).eval (X (.inl l.1)) := by
  rw [rel, alg_hom_eval_relation 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, map_relation_to_extended_vars]

private def product_except_index (l : {l // l ∉ 𝒟.T}) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  ∏ l' ∈ Finset.univ.erase l, (𝒟.map_relation_to_extended_vars l').derivative.eval (X (.inl l'.1))

private theorem derivative_eval_identity_decomposition_data_relations (l : {l // l ∉ 𝒟.T}) :
    (𝒟.map_relation_to_extended_vars l).derivative.eval (X (.inl l.1)) * 𝒟.product_except_index l = rename Sum.inl 𝒟.derivative_product := by
  rw [product_except_index, Finset.mul_prod_erase _
    (fun l' => (𝒟.map_relation_to_extended_vars l').derivative.eval (X (.inl l'.1))) (Finset.mem_univ l), derivative_product,
    map_prod]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [alg_hom_eval_relation 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, map_relation_to_extended_vars,
    Polynomial.derivative_map]

private def auxiliary_polynomial_def (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  iterative_correction_sequence (𝒟.map_relation_to_extended_vars l) (X (.inl l.1)) (X (.inr none) * 𝒟.product_except_index l)
    (X (.inr (some l))) N

private def witt_vector_right_component (N : ℕ) (i : ι) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  if h : i ∈ 𝒟.T then 0 else 𝒟.auxiliary_polynomial_def N ⟨i, h⟩

private theorem relation_vanishes_under_aeval (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    aeval (fun i => X (.inl i) + 𝒟.witt_vector_right_component N i) (𝒟.rel l) =
      (𝒟.map_relation_to_extended_vars l).eval (X (.inl l.1) + 𝒟.auxiliary_polynomial_def N l) := by
  have hc : 𝒟.witt_vector_right_component N l.1 = 𝒟.auxiliary_polynomial_def N l := by simp [witt_vector_right_component, l.2]
  rw [rel, alg_hom_eval_relation 𝒟 (aeval _) (fun t => by simp [witt_vector_right_component, t.2]), aeval_X, hc,
    map_relation_to_extended_vars]

end decomposition_data_ball_containment_transcendence

namespace decomposition_data_ball_containment_transcendence

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι)

private theorem taylor_coeff_support_bound (c : ℕ) {g : ℕ} (l : {l // l ∉ 𝒟.T})
    (hν : bounded_univariate_poly_of_mv g (𝒟.ν l)) (n : ℕ) :
    (Polynomial.taylor (X (.inl l.1)) (𝒟.map_relation_to_extended_vars l)).coeff n ∈
      restrictSupport ℤ (support_constraint_set c 0 (-(2 * g + 1 : ℕ))) := by
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun e he => ?_
  have coroot_commutes_with_other_e : e ≤ g := (Polynomial.le_natDegree_of_mem_supp e he).trans
    ((Polynomial.natDegree_hasseDeriv_le _ n).trans
      ((Nat.sub_le _ _).trans ((Polynomial.natDegree_map_le ..).trans hν.1)))
  have hc : ((𝒟.ν l).coeff (e + n)).totalDegree ≤ g := (hν.2 (e + n)).1
  rw [Polynomial.hasseDeriv_coeff, map_relation_to_extended_vars, Polynomial.coeff_map, ← nsmul_eq_mul]
  have h1 := restrict_support_monotone (c := c) (b' := -(g : ℤ)) le_rfl (by omega)
    (restrict_support_rename (κ := {l // l ∉ 𝒟.T}) (c := c) Subtype.val ((𝒟.ν l).coeff (e + n)))
  have h2 := restrict_support_pow (restrict_support_X_inl (κ := {l // l ∉ 𝒟.T}) (c := c) l.1) e
  exact restrict_support_monotone (by simp) (by push_cast; omega) (restrict_support_mul_ball_containment_transcendence (nsmul_mem h1 _) h2)

private theorem scalar_times_var_support_bound (c : ℕ) {g : ℕ} (hg : 𝒟.field_extension_data g)
    (l : {l // l ∉ 𝒟.T}) : X (.inr none) * 𝒟.product_except_index l ∈
      restrictSupport ℤ (support_constraint_set c (-1) (-1 - (g * (2 * g + 1) : ℕ))) := by
  have hcard : (Finset.univ.erase l).card ≤ g :=
    (Finset.card_erase_le.trans (Finset.card_univ.trans_le (Fintype.card_subtype_le _))).trans
      hg.card_le
  have hp := restrict_support_finset_prod (c := c) (d := 2 * g + 1) (Finset.univ.erase l)
      (fun l' => (𝒟.map_relation_to_extended_vars l').derivative.eval (X (.inl l'.1))) fun l' _ => by
    rw [← Polynomial.taylor_coeff_one]
    exact 𝒟.taylor_coeff_support_bound c l' (hg.bounded l') 1
  have hle : ((Finset.univ.erase l).card * (2 * g + 1) : ℕ) ≤ g * (2 * g + 1) :=
    Nat.mul_le_mul_right _ hcard
  refine restrict_support_monotone (by simp) ?_ (restrict_support_mul_ball_containment_transcendence restrict_support_X_inr_none hp)
  have : (((Finset.univ.erase l).card * (2 * g + 1) : ℕ) : ℤ) ≤ (g * (2 * g + 1) : ℕ) := by
    exact_mod_cast hle
  linarith

private theorem auxiliary_poly_support_bound {g : ℕ} (hg : 𝒟.field_extension_data g) (l : {l // l ∉ 𝒟.T})
    (k : ℕ) : 𝒟.auxiliary_polynomial_def k l ∈ restrictSupport ℤ
      (support_constraint_set (2 * g + 2 + g * (2 * g + 1)) 1 (2 * g + 2 + g * (2 * g + 1) : ℕ)) := by
  set c := 2 * g + 2 + g * (2 * g + 1) with hc
  induction k with
  | zero => exact zero_mem _
  | succ k ih =>
    have hy := restrict_support_monotone (c := c) (b' := 2 * c - (2 * g + 1 : ℕ)) le_rfl (by push_cast; omega)
      (restrict_support_X_inr_some (ι := ι) (c := c) l)
    have htail : second_order_remainder (𝒟.map_relation_to_extended_vars l) (X (.inl l.1)) (𝒟.auxiliary_polynomial_def k l) ∈
        restrictSupport ℤ (support_constraint_set c 2 (2 * c - (2 * g + 1 : ℕ))) := by
      rw [second_order_remainder_as_taylor_sum]
      refine Submodule.sum_mem _ fun n _ => ?_
      have hp := restrict_support_monotone (a' := 2) (b' := 2 * c) (by push_cast; omega)
        (by push_cast; nlinarith) (restrict_support_pow ih (n + 2))
      exact restrict_support_monotone (by simp) (by push_cast; omega)
        (restrict_support_mul_ball_containment_transcendence (𝒟.taylor_coeff_support_bound c l (hg.bounded l) (n + 2)) hp)
    refine neg_mem (restrict_support_monotone (by simp) ?_
      (restrict_support_mul_ball_containment_transcendence (𝒟.scalar_times_var_support_bound c hg l) (add_mem hy htail)))
    push_cast
    linarith

private theorem lift_bound_for_large_c {g : ℕ} (hg : 𝒟.field_extension_data g) {c : ℕ}
    (hc : 2 * (2 * g + 2 + g * (2 * g + 1)) ≤ c) : def_approximation_property_ball_containment_transcendence 𝒟.rel 𝒟.derivative_product c := by
  intro N
  refine ⟨𝒟.witt_vector_right_component N, fun l m hm => ?_, fun i => ?_⟩
  · unfold witt_vector_right_component at hm
    split_ifs at hm with h
    · simp at hm
    obtain ⟨h1, h2⟩ := ((mem_restrictSupport_iff ℤ).1 (𝒟.auxiliary_poly_support_bound hg ⟨l, h⟩ N)) hm
    have hx : ∑ l', m (.inl l') ≤ m.degree := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
      exact Nat.le_add_right _ _
    rw [← Nat.cast_sum] at h1 h2
    set j := ∑ i, m (.inr (some i))
    refine ⟨by omega, by omega, ?_⟩
    have hcj : 2 * (2 * g + 2 + g * (2 * g + 1)) * j ≤ c * j := Nat.mul_le_mul_right _ hc
    have h3 : (m.degree : ℤ) ≤ (2 * (2 * g + 2 + g * (2 * g + 1)) * j : ℕ) := by
      push_cast at h2 ⊢
      nlinarith
    have h4 : m.degree ≤ 2 * (2 * g + 2 + g * (2 * g + 1)) * j := by exact_mod_cast h3
    omega
  · rw [relation_vanishes_under_aeval, rename_rel_eq_eval]
    rcases N with _ | m
    · simp
    have h := approximate_root_modulo_ideal_power (𝒟.map_relation_to_extended_vars i) (X (.inl i.1)) (X (.inr none) * 𝒟.product_except_index i)
      (X (.inr (some i))) (I := Ideal.span (Set.range fun i => X (.inr (some i))))
      (Ideal.subset_span ⟨i, rfl⟩) m
    rw [mul_left_comm, 𝒟.derivative_eval_identity_decomposition_data_relations i] at h
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact h

private theorem rel_vanishes_at_4g_plus_2 {g : ℕ} (hg : 𝒟.field_extension_data g) (l : {l // l ∉ 𝒟.T}) :
    bounded_height_number_field_structure (4 * g + 2) (𝒟.rel l) :=
  valuation_bound_ball_containment_transcendence (hg.bounded l) l.1

private theorem vanishes_at_g_times_8g_plus_2 {g : ℕ} (hg : 𝒟.field_extension_data g) : bounded_height_number_field_structure (g * (8 * g + 2)) 𝒟.derivative_product := by
  have h := ((bounded_poly_closure_properties_holds ι {l // l ∉ 𝒟.T} (4 * (2 * g) + 2) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ _ fun l _ => valuation_bound_ball_containment_transcendence (poly_height_derivative (hg.bounded l)) l.1).2
  refine (bounded_poly_closure_properties_holds ι ι _ _ 𝒟.derivative_product 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hg.card_le) (by omega)

private theorem lead_vanishes_at_g_squared {g : ℕ} (hg : 𝒟.field_extension_data g) : bounded_height_number_field_structure (g * g) 𝒟.lead := by
  have h := ((bounded_poly_closure_properties_holds ι {l // l ∉ 𝒟.T} g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
    fun l _ => (bounded_poly_closure_properties_holds 𝒟.T ι g 0 (𝒟.ν l).leadingCoeff 0).2.2.2.2.2.2.2.2.2.1
      ((hg.bounded l).2 _) Subtype.val).2
  refine (bounded_poly_closure_properties_holds ι ι _ _ 𝒟.lead 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hg.card_le)

end decomposition_data_ball_containment_transcendence

private theorem lift_succ_le {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g * g + 8 * g + 4 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have fiber_product_construction : ∀ b, b ≤ G b := fun b =>
    (Nat.le_succ_of_le (Nat.le_succ b)).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have h_iterate_bound_42 : G g ≤ G' g := by
    refine le_trans ?_ (hG' g)
    rw [show 99 = 98 + 1 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
  refine le_trans ?_ ((hG g).trans h_iterate_bound_42)
  rcases g with _ | g
  · norm_num
  have h3 : (g + 1 + 2) ^ 3 ≤ (g + 1 + 2) ^ (g + 1 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 8 * (g + 1) * (g + 1) + 8 * (g + 1) + 4 ≤ (g + 1 + 2) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg g]
  exact h4.trans h3

theorem lift_preserves_relation_property_ball_containment_transcendence_2 : lift_preserves_relation_property_ball_containment_transcendence_3 := by
  intro G G' hL ι _ _ 𝒟 g hg
  have hB := lift_succ_le hL g
  refine ⟨𝒟.lift_bound_for_large_c hg (by nlinarith), fun l => ?_, ?_, ?_⟩
  · exact (bounded_poly_closure_properties_holds ι ι _ _ (𝒟.rel l) 0).1 (by nlinarith) (𝒟.rel_vanishes_at_4g_plus_2 hg l)
  · exact (bounded_poly_closure_properties_holds ι ι _ _ 𝒟.derivative_product 0).1 (by nlinarith) (𝒟.vanishes_at_g_times_8g_plus_2 hg)
  · exact (bounded_poly_closure_properties_holds ι ι _ _ 𝒟.lead 0).1 (by nlinarith) (𝒟.lead_vanishes_at_g_squared hg)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
