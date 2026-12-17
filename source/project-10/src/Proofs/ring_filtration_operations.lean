module
public import Proofs.left_mul_trace_charpoly
public import Proofs.bounded_model_framework
public import Proofs.polynomial_l1_norm_height

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial

structure filtration_structure_local_embedding_approximation (B : Type) [CommRing B] where
  F : ℕ → B → Prop
  mono : ∀ {a b x}, F a x → a ≤ b → F b x
  one : F 0 1
  neg : ∀ {a x}, F a x → F a (-x)
  mul : ∀ {a b x y}, F a x → F b y → F (a + b) (x * y)
  sum : ∀ {ι : Type} (s : Finset ι) (x : ι → B) {a c : ℕ}, s.card ≤ 2 ^ c → (∀ i ∈ s, F a (x i)) → F (a + c) (∑ i ∈ s, x i)

namespace filtration_structure_local_embedding_approximation
variable {B : Type} [CommRing B] (Φ : filtration_structure_local_embedding_approximation B) {a b : ℕ} {x y : B}

theorem zero_2 (a : ℕ) : Φ.F a 0 := by
  simpa using Φ.sum (∅ : Finset Unit) (fun _ => 0) (a := a) (c := 0) (by simp) (by simp)

theorem one' (a : ℕ) : Φ.F a 1 := Φ.mono Φ.one a.zero_le

theorem column_sum_bound {ι : Type} (s : Finset ι) (x : ι → B) {c : ℕ} (hs : s.card ≤ c + 1) (h : ∀ i ∈ s, Φ.F a (x i)) :
    Φ.F (a + c) (∑ i ∈ s, x i) := Φ.sum s x (hs.trans Nat.lt_two_pow_self) h

theorem sub_2 (hx : Φ.F a x) (hy : Φ.F a y) : Φ.F (a + 1) (x - y) := by
  have := Φ.column_sum_bound (c := 1) (a := a) Finset.univ ![x, -y] (by simp) fun i _ => by
    fin_cases i
    exacts [hx, Φ.neg hy]
  simpa [sub_eq_add_neg] using this

theorem finset_prod_x {ι : Type} (s : Finset ι) (x : ι → B) {c : ℕ} (hs : s.card ≤ c) (h : ∀ i ∈ s, Φ.F a (x i)) :
    Φ.F (c * a) (∏ i ∈ s, x i) := by
  classical
  refine Φ.mono ?_ (Nat.mul_le_mul_right a hs)
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact Φ.mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow (hx : Φ.F a x) {k c : ℕ} (hk : k ≤ c) : Φ.F (c * a) (x ^ k) := by
  simpa using Φ.finset_prod_x (Finset.range k) (fun _ => x) (by simpa using hk) fun _ _ => hx

theorem filtration_nat_plus_one (k : ℕ) : Φ.F k ((k : B) + 1) := by
  simpa using Φ.column_sum_bound (c := k) (Finset.range (k + 1)) (fun _ => 1) (by simp) fun _ _ => Φ.one

theorem det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n B) {d : ℕ} (hd : Fintype.card n ≤ d)
    (h : ∀ i j, Φ.F a (M i j)) : Φ.F (d * a + d * d) M.det := by
  rw [Matrix.det_apply]
  refine Φ.sum _ _ ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm, pow_mul]
    exact (Nat.factorial_le hd).trans (d.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d))
  · have := Φ.finset_prod_x Finset.univ (fun i => M (σ i) i) hd fun i _ => h _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rwa [one_smul]
    · rw [Units.neg_smul, one_smul]
      exact Φ.neg this

theorem filtration_poly_mul_coeff {q r : B[X]} {s t : ℕ} (hd : q.natDegree ≤ a) (hq : ∀ k, Φ.F s (q.coeff k)) (hr : ∀ k, Φ.F t (r.coeff k))
    (k : ℕ) : Φ.F (s + t + a) ((q * r).coeff k) := by
  rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd), Finset.sum_mul, finset_sum_coeff]
  refine Φ.column_sum_bound _ _ (by simp) fun i _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  refine Φ.mul (hq i) ?_
  split_ifs
  exacts [hr _, Φ.zero_2 _]

def lift_finsupp_to_mvpolynomial : filtration_structure_local_embedding_approximation B[X] where
  F a q := q.natDegree ≤ a ∧ ∀ k, Φ.F (a * a) (q.coeff k)
  mono h hab := ⟨h.1.trans hab, fun k => Φ.mono (h.2 k) (Nat.mul_le_mul hab hab)⟩
  one := ⟨by simp, fun k => by
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, Φ.zero_2 _]⟩
  neg h := ⟨(natDegree_neg _).trans_le h.1, fun k => by
    rw [coeff_neg]
    exact Φ.neg (h.2 k)⟩
  mul {a b q r} hq hr := ⟨natDegree_mul_le.trans (Nat.add_le_add hq.1 hr.1), fun k => by
    rcases le_total a b with h | h
    · exact Φ.mono (Φ.filtration_poly_mul_coeff hq.1 hq.2 hr.2 k) (by nlinarith [Nat.le_mul_self a, Nat.mul_le_mul_left a h])
    · rw [mul_comm q]
      exact Φ.mono (Φ.filtration_poly_mul_coeff hr.1 hr.2 hq.2 k) (by nlinarith [Nat.le_mul_self b, Nat.mul_le_mul_left b h])⟩
  sum s q a c hs h := ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1.trans (Nat.le_add_right _ _), fun k => by
    rw [finset_sum_coeff]
    exact Φ.mono (Φ.sum s _ hs fun i hi => (h i hi).2 k) (by nlinarith [Nat.le_mul_self c, Nat.zero_le (a * c)])⟩

variable {q r m : B[X]}

theorem filtration_constant_poly (hx : Φ.F (a * a) x) : Φ.lift_finsupp_to_mvpolynomial.F a (C x) := ⟨by simp, fun k => by
  rw [coeff_C]
  split_ifs
  exacts [hx, Φ.zero_2 _]⟩

theorem filter_comp_of_filter (hx : Φ.F a x) : Φ.lift_finsupp_to_mvpolynomial.F a (C x) := Φ.filtration_constant_poly (Φ.mono hx (Nat.le_mul_self a))

theorem filter_one_X : Φ.lift_finsupp_to_mvpolynomial.F 1 (X : B[X]) := ⟨natDegree_X_le, fun k => by
  rw [coeff_X]
  split_ifs
  exacts [Φ.one' _, Φ.zero_2 _]⟩

theorem filter_comp (hq : Φ.lift_finsupp_to_mvpolynomial.F a q) (hr : Φ.lift_finsupp_to_mvpolynomial.F b r) : Φ.lift_finsupp_to_mvpolynomial.F (a + a * b + a) (q.comp r) := by
  rw [comp, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq.1)]
  exact Φ.lift_finsupp_to_mvpolynomial.column_sum_bound _ _ (by simp) fun i hi =>
    Φ.lift_finsupp_to_mvpolynomial.mul (Φ.filtration_constant_poly (hq.2 i)) (Φ.lift_finsupp_to_mvpolynomial.pow hr (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))

theorem filter_derivative (hq : Φ.lift_finsupp_to_mvpolynomial.F a q) : Φ.lift_finsupp_to_mvpolynomial.F (a + 1) (derivative q) := by
  refine ⟨(natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt k a with h | h
  · exact Φ.mono (Φ.mul (hq.2 _) (Φ.filtration_nat_plus_one k)) (by nlinarith)
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact Φ.zero_2 _

theorem filter_divX (hq : Φ.lift_finsupp_to_mvpolynomial.F a q) : Φ.lift_finsupp_to_mvpolynomial.F a (divX q) :=
  ⟨natDegree_divX_le.trans hq.1, fun k => by
    rw [coeff_divX]
    exact hq.2 _⟩

theorem filter_modByMonic_coeff (hm : m.Monic) {e : ℕ} (he : ∀ k, Φ.F e (m.coeff k)) (j : ℕ) :
    ∀ (q : B[X]) (s : ℕ), (∀ k, m.natDegree + j ≤ k → q.coeff k = 0) → (∀ k, Φ.F s (q.coeff k)) →
      ∀ k, Φ.F (s + j * (e + 1)) ((q %ₘ m).coeff k) := by
  induction j with
  | zero =>
    intro q s h0 hq k
    rcases subsingleton_or_nontrivial B with _ | _
    · rw [Subsingleton.elim ((q %ₘ m).coeff k) 0]
      exact Φ.zero_2 _
    · rw [(modByMonic_eq_self_iff hm).2 (by rwa [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero])]
      exact Φ.mono (hq k) (Nat.le_add_right _ _)
  | succ j ih =>
    intro q s h0 hq k
    rw [modByMonic_eq_of_dvd_sub hm (p₂ := q - C (q.coeff (m.natDegree + j)) * (m * X ^ j))
      (by rw [sub_sub_cancel]; exact (dvd_mul_right m _).mul_left _)]
    refine Φ.mono (ih _ (s + e + 1) (fun i hi => ?_) (fun i => ?_) k) (le_of_eq (by ring))
    · rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega)]
      rcases hi.eq_or_lt with rfl | h
      · rw [Nat.add_sub_cancel, hm.coeff_natDegree, mul_one, sub_self]
      · rw [h0 i (by omega), coeff_eq_zero_of_natDegree_lt (p := m) (by omega), mul_zero, sub_zero]
    · rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow']
      refine Φ.sub_2 (Φ.mono (hq i) (Nat.le_add_right _ _)) (Φ.mul (hq _) ?_)
      split_ifs
      exacts [he _, Φ.zero_2 _]

def aux_bound_one (b : ℕ) : ℕ := b * b + b * (b * b + 1)
def aux_bound_two (b : ℕ) : ℕ := b * (aux_bound_one b + 1 + 1) + b * b + (aux_bound_one b + b)

theorem filter_matrix_poly_entry (hm : m.Monic) (h₁ : Φ.lift_finsupp_to_mvpolynomial.F b m) (h₂ : Φ.lift_finsupp_to_mvpolynomial.F b q) (i j) :
    Φ.F (aux_bound_one b) (left_mul_matrix_adjoin_root hm q i j) := by
  have e : left_mul_matrix_adjoin_root hm q i j = ((q * X ^ (j : ℕ)) %ₘ m).coeff i := by
    rw [left_mul_matrix_adjoin_root, Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X,
      ← AdjoinRoot.modByMonicHom_mk hm, map_mul (AdjoinRoot.mk m), map_pow (AdjoinRoot.mk m)]
    rfl
  have hj : (j : ℕ) < m.natDegree := j.2
  rw [e]
  refine Φ.filter_modByMonic_coeff hm h₁.2 b _ _ (fun k hk => ?_) (fun k => ?_) _ <;> rw [coeff_mul_X_pow']
  · rw [if_pos (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by have := h₂.1; omega)
  · split_ifs
    exacts [h₂.2 _, Φ.zero_2 _]

theorem filter_matrix_poly_trace (hm : m.Monic) (h₁ : Φ.lift_finsupp_to_mvpolynomial.F b m) (h₂ : Φ.lift_finsupp_to_mvpolynomial.F b q) : Φ.F (aux_bound_two b) (left_mul_matrix_adjoin_root hm q).trace :=
  Φ.mono (Φ.column_sum_bound (c := b) _ _ ((Fintype.card_fin _).trans_le (h₁.1.trans b.le_succ))
    fun i _ => Φ.filter_matrix_poly_entry hm h₁ h₂ i i) (Nat.le_add_left _ _)

theorem filter_matrix_poly_charpoly (hm : m.Monic) (h₁ : Φ.lift_finsupp_to_mvpolynomial.F b m) (h₂ : Φ.lift_finsupp_to_mvpolynomial.F b q) :
    Φ.lift_finsupp_to_mvpolynomial.F (aux_bound_two b) (left_mul_matrix_adjoin_root hm q).charpoly := by
  refine Φ.lift_finsupp_to_mvpolynomial.mono (Φ.lift_finsupp_to_mvpolynomial.det _ ((Fintype.card_fin _).trans_le h₁.1) fun i j => ?_) (Nat.le_add_right _ _)
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine Φ.lift_finsupp_to_mvpolynomial.sub_2 ?_ (Φ.lift_finsupp_to_mvpolynomial.mono (Φ.filter_comp_of_filter (Φ.filter_matrix_poly_entry hm h₁ h₂ i j)) (Nat.le_succ _))
  split_ifs
  exacts [Φ.lift_finsupp_to_mvpolynomial.mono Φ.filter_one_X (Nat.le_add_left _ _), Φ.lift_finsupp_to_mvpolynomial.zero_2 _]

variable {D : B} {e : ℕ}

def adjoin_inverse_eval (hD : Φ.F e D) : filtration_structure_local_embedding_approximation (Localization.Away D) where
  F a x := ∃ y, Φ.F (a * (e + 1)) y ∧ algebraMap B _ (D ^ a) * x = algebraMap B _ y
  mono := by
    rintro a b x ⟨y, hy, h⟩ hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact ⟨D ^ c * y, Φ.mono (Φ.mul (Φ.pow hD le_rfl) hy) (by nlinarith),
      by rw [map_mul, ← h, ← mul_assoc, ← map_mul, ← pow_add, add_comm]⟩
  one := ⟨1, Φ.one' _, by simp⟩
  neg := by
    rintro a x ⟨y, hy, h⟩
    exact ⟨-y, Φ.neg hy, by rw [mul_neg, h, map_neg]⟩
  mul := by
    rintro a b x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y * y', Φ.mono (Φ.mul hy hy') (le_of_eq (by ring)),
      by rw [pow_add, map_mul, map_mul, ← h, ← h', mul_mul_mul_comm]⟩
  sum := by
    intro ι s x a c hs h
    choose! y hy h using h
    refine ⟨D ^ c * ∑ i ∈ s, y i, Φ.mono (Φ.mul (Φ.pow hD le_rfl) (Φ.sum s y hs hy)) (le_of_eq (by ring)), ?_⟩
    rw [add_comm, pow_add, map_mul, map_mul, mul_assoc, Finset.mul_sum, map_sum, Finset.sum_congr rfl h]

theorem away_filter_algebraMap (hD : Φ.F e D) (hx : Φ.F a x) : (Φ.adjoin_inverse_eval hD).F a (algebraMap B _ x) :=
  ⟨D ^ a * x, Φ.mul (Φ.pow hD le_rfl) hx, (map_mul _ _ _).symm⟩

theorem away_filter_poly_map (hD : Φ.F e D) (hq : Φ.lift_finsupp_to_mvpolynomial.F a q) : (Φ.adjoin_inverse_eval hD).lift_finsupp_to_mvpolynomial.F a (q.map (algebraMap B _)) :=
  ⟨natDegree_map_le.trans hq.1, fun k => by
    rw [coeff_map]
    exact Φ.away_filter_algebraMap hD (hq.2 k)⟩

theorem away_filter_inverse (hD : Φ.F e D) (h : D = x * y) (hy : Φ.F e y) :
    (Φ.adjoin_inverse_eval hD).F 1 (Ring.inverse (algebraMap B (Localization.Away D) x)) := by
  have e₁ : algebraMap B (Localization.Away D) D = algebraMap B _ y * algebraMap B _ x := by
    rw [← map_mul, mul_comm, ← h]
  have hu : IsUnit (algebraMap B (Localization.Away D) x) :=
    isUnit_of_mul_isUnit_right (e₁ ▸ IsLocalization.Away.algebraMap_isUnit D)
  exact ⟨y, Φ.mono hy (by omega), by rw [pow_one, e₁, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]⟩

end filtration_structure_local_embedding_approximation

open algebraic_height_bounds_4 in
def mv_polynomial_total_degree_filter (σ : Type) : filtration_structure_local_embedding_approximation (MvPolynomial σ ℤ) where
  F a P := bounded_model_framework.main_estimates_and_descent a P
  mono h hab := ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩
  one := ⟨by simp, nat_abs_sum_one_algebraic_height_bounds_5.le⟩
  neg h := ⟨(MvPolynomial.totalDegree_neg _).trans_le h.1, (nat_abs_sum_neg_algebraic_height_bounds_5 _).trans_le h.2⟩
  mul h h' := ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h.1 h'.1),
    (nat_abs_sum_mul_le_algebraic_height_bounds_5 _ _).trans ((Nat.mul_le_mul h.2 h'.2).trans_eq (pow_add _ _ _).symm)⟩
  sum s x a c hs h := ⟨MvPolynomial.totalDegree_finsetSum_le fun i hi => (h i hi).1.trans (Nat.le_add_right _ _),
    (nat_abs_sum_finset_sum_le_algebraic_height_bounds_5 s x).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2).trans
      ((Nat.mul_le_mul_right _ hs).trans_eq (by rw [pow_add, mul_comm])))⟩

theorem mv_poly_locally_global_degree_bound {σ : Type} {a : ℕ} {q : (MvPolynomial σ ℤ)[X]} (h : bounded_model_framework.poly_of_mv_poly_bounded_bounded_model_framework a q) : (mv_polynomial_total_degree_filter σ).lift_finsupp_to_mvpolynomial.F a q :=
  ⟨h.1, fun k => (mv_polynomial_total_degree_filter σ).mono (h.2 k) (Nat.le_mul_self a)⟩

end bounded_height_framework.height_bound_implications.Loc
