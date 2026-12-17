module

public import Proofs.hensel_lift_witt_vector

@[expose] public section

open Polynomial

namespace bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc

section section_name_31

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem verschiebung_coefficient_formula (c : WittVector p S) (j i : ℕ) :
    ((WittVector.verschiebung)^[j] c).coeff i = if j ≤ i then c.coeff (i - j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp [WittVector.verschiebung_coeff_zero]
    | succ i =>
      rw [WittVector.verschiebung_coeff_succ, ih]
      by_cases h : j ≤ i
      · rw [if_pos h, if_pos (by omega), Nat.add_sub_add_right]
      · rw [if_neg h, if_neg (by omega)]

theorem teichmuller_coefficient_formula_witt_vector_weighted_homogeneity_4 (t : S) (i : ℕ) :
    (WittVector.teichmuller p t).coeff i = if i = 0 then t else 0 := by
  cases i with
  | zero => simp [WittVector.teichmuller_coeff_zero]
  | succ i => simp [WittVector.teichmuller_coeff_pos p t (i + 1) (Nat.succ_pos i)]

theorem truncate_congruence_witt_vector_weighted_homogeneity_4 {x y : WittVector p S} {j : ℕ} (h : ∀ i ≤ j, x.coeff i = y.coeff i) :
    WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y := by
  apply TruncatedWittVector.ext
  intro i
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact h i (Nat.lt_succ_iff.mp i.2)

theorem truncate_coefficient_extraction {x y : WittVector p S} {j : ℕ}
    (h : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) y) : x.coeff j = y.coeff j := by
  have h' := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h'

theorem eval_truncate_congruence (g : (WittVector p S)[X]) {x y : WittVector p S} {j : ℕ}
    (h : ∀ i ≤ j, x.coeff i = y.coeff i) : (g.eval x).coeff j = (g.eval y).coeff j := by
  apply truncate_coefficient_extraction
  rw [← eval₂_at_apply, ← eval₂_at_apply, truncate_congruence_witt_vector_weighted_homogeneity_4 h]

theorem verschiebung_teichmuller_decomposition_coeff (x : WittVector p S) (t : S) (j i : ℕ) :
    (WittVector.mk p (fun k => if k < j then x.coeff k else 0) +
        (WittVector.verschiebung)^[j] (WittVector.teichmuller p t)).coeff i =
      if i < j then x.coeff i else if i = j then t else 0 := by
  rw [WittVector.coeff_add_of_disjoint]
  · rw [verschiebung_coefficient_formula, teichmuller_coefficient_formula_witt_vector_weighted_homogeneity_4, WittVector.coeff_mk]
    by_cases h : i < j
    · rw [if_pos h, if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_neg h, if_pos (by omega), zero_add]
      by_cases h' : i = j
      · rw [if_pos (by omega), if_pos h']
      · rw [if_neg (by omega), if_neg h']
  · intro k
    rw [verschiebung_coefficient_formula, WittVector.coeff_mk]
    by_cases h : k < j
    · exact Or.inr (if_neg (by omega))
    · exact Or.inl (if_neg h)

theorem witt_verschiebung_coeff (x c : WittVector p S) (j : ℕ) :
    (x + (WittVector.verschiebung)^[j] c).coeff j = x.coeff j + c.coeff 0 := by
  set y := WittVector.mk p (fun k => if k < j then x.coeff k else 0)
  set V := (WittVector.verschiebung : WittVector p S →+ WittVector p S)
  have hx : WittVector.truncate (j + 1) x =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j))) := by
    apply truncate_congruence_witt_vector_weighted_homogeneity_4
    intro i hi
    rw [verschiebung_teichmuller_decomposition_coeff]
    by_cases h : i < j
    · rw [if_pos h]
    · rw [if_neg h, if_pos (by omega), show i = j by omega]
  have hV : ∀ c : WittVector p S, WittVector.truncate (j + 1) (V^[j] c) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (c.coeff 0))) := by
    intro c
    apply truncate_congruence_witt_vector_weighted_homogeneity_4
    intro i hi
    rw [verschiebung_coefficient_formula, verschiebung_coefficient_formula]
    by_cases h : j ≤ i
    · rw [if_pos h, if_pos h, show i - j = 0 by omega, WittVector.teichmuller_coeff_zero]
    · rw [if_neg h, if_neg h]
  have hs : WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j) +
      WittVector.teichmuller p (c.coeff 0))) =
      WittVector.truncate (j + 1) (V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [hV, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  have pred_trace : WittVector.truncate (j + 1) (x + V^[j] c) =
      WittVector.truncate (j + 1) (y + V^[j] (WittVector.teichmuller p (x.coeff j + c.coeff 0))) := by
    rw [map_add, hx, hV c, map_add, add_assoc, ← map_add (WittVector.truncate (j + 1)),
      ← iterate_map_add, hs, ← map_add]
  rw [truncate_coefficient_extraction pred_trace, verschiebung_teichmuller_decomposition_coeff, if_neg (lt_irrefl j), if_pos rfl]

theorem verschiebung_frobenius_multiplication (x w : WittVector p S) (j : ℕ) :
    (WittVector.verschiebung)^[j] x * w =
      (WittVector.verschiebung)^[j] (x * (WittVector.frobenius)^[j] w) := by
  induction j generalizing x w with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, ih,
      ← Function.iterate_succ_apply (⇑WittVector.frobenius), Function.iterate_succ_apply' (⇑WittVector.verschiebung)]

theorem frobenius_iterated_coeff_zero [CharP S p] (w : WittVector p S) (j : ℕ) :
    ((WittVector.frobenius)^[j] w).coeff 0 = w.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eval_coeff_decomposition [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j = (g.eval (WittVector.mk p fun i => if i < j then θ.coeff i else 0)).coeff j +
      θ.coeff j * ((derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0)) ^ p ^ j := by
  set y := WittVector.mk p fun i => if i < j then θ.coeff i else 0 with hy
  set h := (WittVector.verschiebung)^[j] (WittVector.teichmuller p (θ.coeff j)) with hh
  have h1 : (g.eval θ).coeff j = (g.eval (y + h)).coeff j := by
    apply eval_truncate_congruence
    intro i hi
    rw [hy, hh, verschiebung_teichmuller_decomposition_coeff]
    by_cases hij : i < j
    · rw [if_pos hij]
    · rw [if_neg hij, if_pos (by omega), show i = j by omega]
  obtain ⟨k, hk⟩ := binomExpansion g y h
  have hV : (derivative g).eval y * h + k * h ^ 2 = (WittVector.verschiebung)^[j]
      (WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] ((derivative g).eval y) +
        WittVector.teichmuller p (θ.coeff j) * (WittVector.frobenius)^[j] (h * k)) := by
    rw [iterate_map_add, ← verschiebung_frobenius_multiplication, ← verschiebung_frobenius_multiplication]
    ring
  have height_bound_with_discriminant_height_and_lattice_definitions : h.coeff 0 = 0 := by
    rw [hh, verschiebung_coefficient_formula, if_neg (by omega)]
  have hd : ((derivative g).eval y).coeff 0 = (derivative (g.map WittVector.constantCoeff)).eval (θ.coeff 0) := by
    rw [← WittVector.constantCoeff_apply, ← eval₂_at_apply, derivative_map, eval_map,
      WittVector.constantCoeff_apply, hy, WittVector.coeff_mk, if_pos hj]
  rw [h1, hk, add_assoc, hV, witt_verschiebung_coeff, WittVector.add_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
    frobenius_iterated_coeff_zero, frobenius_iterated_coeff_zero, WittVector.mul_coeff_zero, height_bound_with_discriminant_height_and_lattice_definitions, zero_mul, hd,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero, add_zero]

end section_name_31


section Weights

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

theorem witt_polynomial_weighted_homogeneous_preimage {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have ideal_restriction_norm_bound : IsWeightedHomogeneous w (∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr ideal_restriction_norm_bound)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

def two_weight_function (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2

omit [Fact p.Prime] in
theorem wittPolynomial_rename_weighted_homog (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (two_weight_function p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (two_weight_function p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (two_weight_function p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [two_weight_function]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']

theorem wittAdd_isWeightedHomogeneous (δ n : ℕ) :
    IsWeightedHomogeneous (two_weight_function p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine witt_polynomial_weighted_homogeneous_preimage p (two_weight_function p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := wittPolynomial_rename_weighted_homog p δ δ 0 n
    have h1 := wittPolynomial_rename_weighted_homog p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1

theorem wittMul_isWeightedHomogeneous (δ ε n : ℕ) :
    IsWeightedHomogeneous (two_weight_function p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine witt_polynomial_weighted_homogeneous_preimage p (two_weight_function p δ ε) (δ + ε) (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := wittPolynomial_rename_weighted_homog p δ ε 0 n
    have h1 := wittPolynomial_rename_weighted_homog p δ ε 1 n
    rw [if_pos rfl] at h0
    rw [if_neg (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1

theorem total_degree_bound_under_aeval {τ σ k : Type} [CommRing k] (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ k)
    (w : τ → ℕ) {D : ℕ} (hF : IsWeightedHomogeneous w F D) (hf : ∀ v, (f v).totalDegree ≤ w v) :
    (aeval f F).totalDegree ≤ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial σ k), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * w i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = D := by
        rw [← hF (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]

variable {p} {σ k : Type} [CommRing k]

def wittVector_degree_bound (δ : ℕ) (x : WittVector p (MvPolynomial σ k)) : Prop := ∀ i, (x.coeff i).totalDegree ≤ δ * p ^ i

omit [Fact p.Prime] in
theorem wittVector_degree_bound.mono {δ δ' : ℕ} {x : WittVector p (MvPolynomial σ k)} (h : wittVector_degree_bound δ x) (hδ : δ ≤ δ') :
    wittVector_degree_bound δ' x :=
  fun i => (h i).trans (Nat.mul_le_mul_right _ hδ)

theorem wittVector_degree_bound.add {δ : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : wittVector_degree_bound δ x) (hy : wittVector_degree_bound δ y) :
    wittVector_degree_bound δ (x + y) := by
  intro i
  rw [WittVector.add_coeff]
  refine total_degree_bound_under_aeval _ _ (two_weight_function p δ δ) (wittAdd_isWeightedHomogeneous p δ i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [two_weight_function] using hx l
  · simpa [two_weight_function] using hy l

theorem wittVector_degree_bound.mul {δ ε : ℕ} {x y : WittVector p (MvPolynomial σ k)} (hx : wittVector_degree_bound δ x) (hy : wittVector_degree_bound ε y) :
    wittVector_degree_bound (δ + ε) (x * y) := by
  intro i
  rw [WittVector.mul_coeff]
  refine total_degree_bound_under_aeval _ _ (two_weight_function p δ ε) (wittMul_isWeightedHomogeneous p δ ε i) ?_
  rintro ⟨b, l⟩
  fin_cases b
  · simpa [two_weight_function] using hx l
  · simpa [two_weight_function] using hy l

theorem wittVector_zero_degree_bound : wittVector_degree_bound 0 (0 : WittVector p (MvPolynomial σ k)) := by
  intro i
  simp [WittVector.zero_coeff]

theorem wittVector_one_degree_bound : wittVector_degree_bound 0 (1 : WittVector p (MvPolynomial σ k)) := by
  intro i
  cases i with
  | zero => simp [WittVector.one_coeff_zero]
  | succ i => simp

theorem wittVector_degree_bound.pow {δ : ℕ} {x : WittVector p (MvPolynomial σ k)} (hx : wittVector_degree_bound δ x) (m : ℕ) :
    wittVector_degree_bound (m * δ) (x ^ m) := by
  induction m with
  | zero => simpa using wittVector_one_degree_bound
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hx

theorem wittVector_degree_bound_finset_sum {ι : Type} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ k)) {δ : ℕ}
    (hx : ∀ l ∈ s, wittVector_degree_bound δ (x l)) : wittVector_degree_bound δ (∑ l ∈ s, x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_zero_degree_bound.mono (Nat.zero_le δ)
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (hx l (Finset.mem_insert_self l s)).add (ih fun l' hl' => hx l' (Finset.mem_insert_of_mem hl'))

end Weights


section Universal

variable (p : ℕ) [Fact p.Prime] (r n : ℕ)

noncomputable def witt_gen_coeff (l : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if h : l < r ∧ i < n then MvPolynomial.X (some (some (⟨l, h.1⟩, ⟨i, h.2⟩))) else 0

noncomputable def witt_char_poly : (WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)))[X] :=
  X ^ r + ∑ l ∈ Finset.range r, C (witt_gen_coeff p r n l) * X ^ l

noncomputable def extend_polynomial : ℕ → MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)
  | 0 => MvPolynomial.X (some none)
  | j + 1 => -MvPolynomial.X none ^ p ^ (j + 1) *
      ((witt_char_poly p r n).eval (WittVector.mk p fun i => if i < j + 1 then extend_polynomial i else 0)).coeff (j + 1)
termination_by j => j
decreasing_by all_goals assumption

noncomputable def witt_truncation (j : ℕ) : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p)) :=
  WittVector.mk p fun i => if i < j then extend_polynomial p r n i else 0

theorem witt_recursive_succ_unfold (j : ℕ) :
    extend_polynomial p r n (j + 1) = -MvPolynomial.X none ^ p ^ (j + 1) *
      ((witt_char_poly p r n).eval (witt_truncation p r n (j + 1))).coeff (j + 1) := by
  rw [extend_polynomial, witt_truncation]

theorem witt_gen_is_integral (l : ℕ) : wittVector_degree_bound 1 (witt_gen_coeff p r n l) := by
  intro i
  rw [witt_gen_coeff, WittVector.coeff_mk]
  split_ifs
  · rw [MvPolynomial.totalDegree_X, one_mul]
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  · simp

theorem witt_eval_preserves_integrality {B : ℕ} {y : WittVector p (MvPolynomial (Option (Option (Fin r × Fin n))) (ZMod p))}
    (hy : wittVector_degree_bound B y) : wittVector_degree_bound (r * B + 1) ((witt_char_poly p r n).eval y) := by
  rw [witt_char_poly, eval_add, eval_pow, eval_X, eval_finset_sum]
  refine ((hy.pow r).mono (Nat.le_succ _)).add (wittVector_degree_bound_finset_sum _ _ fun l hl => ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X]
  refine ((witt_gen_is_integral p r n l).mul (hy.pow l)).mono ?_
  have := Finset.mem_range.mp hl
  have : l * B ≤ r * B := Nat.mul_le_mul_right _ this.le
  omega

theorem witt_recursive_degree_bound (j : ℕ) : (extend_polynomial p r n j).totalDegree ≤ (2 * r + 2) ^ (j + 1) * p ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero =>
    rw [extend_polynomial, MvPolynomial.totalDegree_X]
    simp
  | succ j =>
    set B := (2 * r + 2) ^ (j + 1) with hB
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hT : wittVector_degree_bound B (witt_truncation p r n (j + 1)) := by
      intro i
      rw [witt_truncation, WittVector.coeff_mk]
      split_ifs with hi
      · refine (ih i hi).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp
    have hc := witt_eval_preserves_integrality p r n hT (j + 1)
    rw [witt_recursive_succ_unfold, neg_mul, MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    have v_le_bound_expr : r * B + 2 ≤ (2 * r + 2) * B := by nlinarith
    calc p ^ (j + 1) + (((witt_char_poly p r n).eval (witt_truncation p r n (j + 1))).coeff (j + 1)).totalDegree
        ≤ p ^ (j + 1) + (r * B + 1) * p ^ (j + 1) := Nat.add_le_add_left hc _
      _ = (r * B + 2) * p ^ (j + 1) := by ring
      _ ≤ (2 * r + 2) * B * p ^ (j + 1) := Nat.mul_le_mul_right _ v_le_bound_expr
      _ = (2 * r + 2) ^ (j + 1 + 1) * p ^ (j + 1) := by rw [hB, pow_succ]; ring

end Universal


section Lift

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem witt_coeff_formula {S : Type} [CommRing S] [Algebra (ZMod p) S] [CharP S p]
    (g : (WittVector p S)[X]) (a u : S) (Θ : WittVector p S) (hg : g.Monic) (hr : g.natDegree = r)
    (hu : u * (derivative (g.map WittVector.constantCoeff)).eval a = 1) (ha : Θ.coeff 0 = a)
    (ratio_le_sum_cross : ∀ j < n, (g.eval Θ).coeff j = 0) (j : ℕ) (hj : j < n) :
    Θ.coeff j = MvPolynomial.aeval (fun o : Option (Option (Fin r × Fin n)) =>
        o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) (extend_polynomial p r n j) := by
  set φ := MvPolynomial.aeval (R := ZMod p) (fun o : Option (Option (Fin r × Fin n)) =>
    o.elim u fun o' => o'.elim a fun li => (g.coeff li.1).coeff li.2) with hφ
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero => simp [hφ, extend_polynomial, ha]
  | succ j =>
    set y := WittVector.mk p fun i => if i < j + 1 then Θ.coeff i else 0 with hy
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : WittVector.map φ.toRingHom (witt_truncation p r n (j + 1)) = y := by
      apply WittVector.ext
      intro i
      rw [WittVector.map_coeff, witt_truncation, WittVector.coeff_mk, hy, WittVector.coeff_mk]
      split_ifs with hi
      · exact (ih i hi (by omega)).symm
      · exact map_zero _
    have h_sum_eq_6 : ∀ l ∈ Finset.range r, WittVector.truncate (j + 2) (WittVector.map φ.toRingHom (witt_gen_coeff p r n l)) =
        WittVector.truncate (j + 2) (g.coeff l) := by
      intro l hl
      apply truncate_congruence_witt_vector_weighted_homogeneity_4
      intro i hi
      rw [WittVector.map_coeff, witt_gen_coeff, WittVector.coeff_mk, dif_pos ⟨Finset.mem_range.mp hl, by omega⟩]
      simp [hφ]
    have hU : (witt_char_poly p r n).map (WittVector.map φ.toRingHom) =
        X ^ r + ∑ l ∈ Finset.range r, C (WittVector.map φ.toRingHom (witt_gen_coeff p r n l)) * X ^ l := by
      simp [witt_char_poly, Polynomial.map_sum]
    have hgs := hg.as_sum
    rw [hr] at hgs
    have pred_trace : WittVector.truncate (j + 2) (((witt_char_poly p r n).map (WittVector.map φ.toRingHom)).eval y) =
        WittVector.truncate (j + 2) (g.eval y) := by
      rw [hU, hgs]
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, map_add, map_pow, map_sum, map_mul]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by rw [h_sum_eq_6 l hl]
    have hG : φ (((witt_char_poly p r n).eval (witt_truncation p r n (j + 1))).coeff (j + 1)) = (g.eval y).coeff (j + 1) := by
      change φ.toRingHom _ = _
      rw [← WittVector.map_coeff, ← eval₂_at_apply, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← eval_map]
      exact truncate_coefficient_extraction pred_trace
    have construction_bound := eval_coeff_decomposition g Θ (j := j + 1) (Nat.succ_pos j)
    rw [ratio_le_sum_cross (j + 1) hj, ha] at construction_bound
    have hq : u ^ p ^ (j + 1) * ((derivative (g.map WittVector.constantCoeff)).eval a) ^ p ^ (j + 1) = 1 := by
      rw [← mul_pow, hu, one_pow]
    rw [witt_recursive_succ_unfold, map_mul, map_neg, map_pow, hG]
    have hX : φ (MvPolynomial.X none) = u := by simp [hφ]
    rw [hX]
    linear_combination (-u ^ p ^ (j + 1)) * construction_bound - Θ.coeff (j + 1) * hq

end Lift

theorem explicit_polynomial_formula_for_hensel_lift_witt_vector_weighted_homogeneity_4_3 : explicit_polynomial_formula_for_hensel_lift_witt_vector_weighted_homogeneity_4_2 := by
  intro p _ r n
  refine ⟨extend_polynomial p r n, witt_recursive_degree_bound p r n, ?_⟩
  intro S _ _ g a u Θ hg hr hu ha ratio_le_sum_cross j hj
  cases subsingleton_or_nontrivial S with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ZMod p) S).injective p
    exact witt_coeff_formula g a u Θ hg hr hu ha ratio_le_sum_cross j hj

end bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc
