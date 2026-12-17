import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration
open Polynomial Pointwise
open scoped Classical

variable {A B ι : Type} [CommRing A] [CommRing B]
def T (S : Finset A) : ℕ → Finset A
  | 0 => S ∪ {0, 1, -1}
  | k + 1 => (T S k + T S k) ∪ T S k * T S k
variable {S : Finset A} {S' : Finset B} {j k l : ℕ} {x y : A}
theorem add (a : x ∈ T S k) (b : y ∈ T S k) : x + y ∈ T S (k + 1) := Finset.mem_union_left _ (Finset.add_mem_add a b)
theorem mul (a : x ∈ T S k) (b : y ∈ T S k) : x * y ∈ T S (k + 1) := Finset.mem_union_right _ (Finset.mul_mem_mul a b)
theorem zero_2 : 0 ∈ T S k := by
  induction k with
  | zero => simp [T]
  | succ k ih => simpa using add ih ih
theorem mono (a : x ∈ T S k) (h : k ≤ l) : x ∈ T S l := by
  induction h with
  | refl => exact a
  | step _ ih => simpa using add ih zero_2
theorem pair_def (a : x ∈ S) : x ∈ T S k := mono (Finset.mem_union_left _ a) k.zero_le
theorem one_2 : 1 ∈ T S k := mono (k := 0) (by simp [T]) k.zero_le
theorem neg_one_mem : -1 ∈ T S k := mono (k := 0) (by simp [T]) k.zero_le
theorem growth_bound_finset_sum {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ∈ T S k) : ∑ i ∈ s, f i ∈ T S (k + s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact zero_2
  | cons a s n ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (mono (h a (by simp)) (k.le_add_right _)) (ih fun i m => h i (by simp [m]))
theorem finset_prod_x {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, f i ∈ T S k) : ∏ i ∈ s, f i ∈ T S (k + s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact one_2
  | cons a s n ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (mono (h a (by simp)) (k.le_add_right _)) (ih fun i m => h i (by simp [m]))
theorem pow (a : x ∈ T S k) (n : ℕ) : x ^ n ∈ T S (k + n) := by simpa using finset_prod_x (s := .range n) fun _ _ => a
theorem ite_one_zero {P : ℕ → A → Prop} (a : ∀ x ∈ S, P 0 x) (b : P 0 0 ∧ P 0 1 ∧ P 0 (-1))
    (c : ∀ k x y, P k x → P k y → P (k + 1) (x + y) ∧ P (k + 1) (x * y)) (k : ℕ) : ∀ x ∈ T S k, P k x := by
  induction k with
  | zero =>
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rintro x (h | rfl | rfl | rfl)
    exacts [a x h, b.1, b.2.1, b.2.2]
  | succ k ih =>
    simp only [T, Finset.mem_union, Finset.mem_add, Finset.mem_mul]
    rintro _ (⟨x, p, y, q, rfl⟩ | ⟨x, p, y, q, rfl⟩)
    exacts [(c k x y (ih x p) (ih y q)).1, (c k x y (ih x p) (ih y q)).2]
theorem push (φ : A →+* B) (h : ∀ x ∈ S, φ x ∈ T S' j) (a : x ∈ T S k) : φ x ∈ T S' (j + k) :=
  ite_one_zero (P := fun k x => φ x ∈ T S' (j + k)) h (by simp [zero_2, one_2, neg_one_mem])
    (fun _ _ _ p q => ⟨map_add φ _ _ ▸ add p q, map_mul φ _ _ ▸ mul p q⟩) k x a
theorem pull (φ : B →+* A) (h : ∀ x ∈ S, ∃ y ∈ S', φ y = x) (a : x ∈ T S k) : ∃ y ∈ T S' k, φ y = x :=
  ite_one_zero (P := fun k x => ∃ y ∈ T S' k, φ y = x) (fun x m => (h x m).imp fun _ e => ⟨pair_def e.1, e.2⟩)
    ⟨⟨0, zero_2, by simp⟩, ⟨1, one_2, by simp⟩, -1, neg_one_mem, by simp⟩
    (by rintro k _ _ ⟨x, p, rfl⟩ ⟨y, q, rfl⟩; exact ⟨⟨_, add p q, map_add _ _ _⟩, _, mul p q, map_mul _ _ _⟩) k x a
theorem det {m : ℕ} {M : Matrix (Fin m) (Fin m) A} (h : ∀ i j, M i j ∈ T S k) : M.det ∈ T S (k + m + 1 + m.factorial) := by
  simpa [Matrix.det_apply', Fintype.card_perm] using growth_bound_finset_sum (s := .univ) fun (σ : Equiv.Perm (Fin m)) _ => mul
    (x := ((Equiv.Perm.sign σ : ℤ) : A)) (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e, one_2, neg_one_mem])
    (finset_prod_x (s := .univ) fun i _ => h (σ i) i)
abbrev F (S : Finset A) (k : ℕ) : Finset A[X] := T (insert X (S.image C)) k
theorem co {f : A[X]} (h : f ∈ F S k) : f.natDegree ≤ 2 ^ k ∧ ∀ i, f.coeff i ∈ T S (5 ^ k) := by
  have c : ∀ x ∈ T S 1, (C x).natDegree ≤ 2 ^ 0 ∧ ∀ i, (C x).coeff i ∈ T S (5 ^ 0) := fun x m =>
    ⟨by simp, fun i => by rw [coeff_C]; split_ifs; exacts [m, zero_2]⟩
  refine ite_one_zero (P := fun k f => f.natDegree ≤ 2 ^ k ∧ ∀ i, f.coeff i ∈ T S (5 ^ k)) (Finset.forall_mem_insert _ _ _ |>.2
    ⟨⟨natDegree_X_le, fun i => by rw [coeff_X]; split_ifs; exacts [one_2, zero_2]⟩, Finset.forall_mem_image.2 fun x m => c x (pair_def m)⟩)
    ⟨by simpa using c 0 zero_2, c 1 one_2, by simpa using c _ neg_one_mem⟩ (fun k f g p q => ?_) k f h
  have := Nat.pow_le_pow_left (show 2 ≤ 5 by omega) k
  have := Nat.one_le_two_pow (n := k)
  have d := natDegree_mul_le.trans (add_le_add p.1 q.1)
  refine ⟨⟨natDegree_add_le_of_degree_le (by omega) (by omega), fun i => coeff_add f g i ▸ mono (add (p.2 i) (q.2 i)) (by omega)⟩,
    by omega, fun i => (le_or_gt i (2 ^ k + 2 ^ k)).elim (fun l => ?_) fun l => coeff_eq_zero_of_natDegree_lt (d.trans_lt l) ▸ zero_2⟩
  exact coeff_mul f g i ▸ mono (growth_bound_finset_sum fun a _ => mul (p.2 _) (q.2 _)) (by rw [Finset.Nat.card_antidiagonal]; omega)
theorem var_in_poly_filtration : X ∈ F S k := pair_def (Finset.mem_insert_self _ _)
theorem const_in_poly_filtration (a : x ∈ S) : C x ∈ F S k := pair_def (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ a))
theorem ev (a : x ∈ T (insert y S) k) : ∃ f ∈ F S k, f.eval y = x := pull (evalRingHom y) (Finset.forall_mem_insert _ _ _ |>.2
  ⟨⟨X, Finset.mem_insert_self _ _, eval_X⟩, fun x m => ⟨C x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m), eval_C⟩⟩) a
theorem sub_2 {U : Finset A} (h : S ⊆ U) (a : x ∈ T S k) : x ∈ T U k := by simpa using push (j := 0) (.id A) (fun x m => pair_def (h m)) a
theorem project_2 {f g : A[X]} (a : f ∈ F S k) (b : g ∈ F S k) {m : ℕ} (l : m ≤ 2 ^ k) :
    f.resultant g m (2 ^ k) ∈ T S (5 ^ k + 2 * 2 ^ k + 1 + (2 * 2 ^ k).factorial) := mono (det (k := 5 ^ k) fun i j => by
      induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs
      exacts [(co b).2 _, zero_2, (co a).2 _, zero_2]) (add_le_add (by omega) (Nat.factorial_le (by omega)))

variable {Γ Γ' K : Type} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ'] [Field K]
section
variable (w : Valuation A Γ) (w' : Valuation A Γ')
def span_relation_weighted_sum_generators (f : A[X]) (y : A) : Prop := ∀ k, w (f.coeff k * y ^ k) ≤ w (f.eval y)
def good_function_structure_probabilistic_independence_bounds (U : Finset A) : Prop := ∀ x ∈ U, ∀ y ∈ U, (w x ≤ w y ↔ w' x ≤ w' y)
def main_sieve_estimate (U : Finset A) (η : A) : Prop := w η ≠ 0 ∧ w' η ≠ 0 ∧ ∀ x ∈ U, ∀ y ∈ U, (w (x * η) ≤ w y ↔ w' (x * η) ≤ w' y) ∧
  (w y ≤ w (x * η) ↔ w' y ≤ w' (x * η))
variable {w w'} {f g : A[X]}
theorem good_function_structure_probabilistic_independence_bounds.mono (h : good_function_structure_probabilistic_independence_bounds w w' (T S l)) (a : k ≤ l) : good_function_structure_probabilistic_independence_bounds w w' (T S k) := fun x p y q => h x (iterated_sumset_valuation_filtration.mono p a) y (iterated_sumset_valuation_filtration.mono q a)
theorem span_relation_weighted_sum_generators.mul (a : span_relation_weighted_sum_generators w f y) (b : span_relation_weighted_sum_generators w g y) : span_relation_weighted_sum_generators w (f * g) y := fun k => by
  rw [coeff_mul, Finset.sum_mul, eval_mul, map_mul]
  refine w.map_sum_le fun i m => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, pow_add, mul_mul_mul_comm, map_mul]
  exact mul_le_mul' (a _) (b _)
theorem newton_polygon_const : span_relation_weighted_sum_generators w (C x) y := fun k => by rw [coeff_C]; split_ifs with h <;> simp [h]
theorem val_le_of_le_val_sub (h : w y ≤ w (y - x)) : span_relation_weighted_sum_generators w (X - C x) y := fun k => by
  rcases k with _ | _ | k
  · simpa using w.map_sub_le h le_rfl
  · simpa using h
  · simp [coeff_X]
theorem max_valuation (f : A[X]) (y : A) : ∃ l ≤ f.natDegree, w (f.eval y) ≤ w (f.coeff l * y ^ l) := by
  obtain ⟨l, a, b⟩ := (Finset.range (f.natDegree + 1)).exists_max_image (fun l => w (f.coeff l * y ^ l)) (by simp)
  exact ⟨l, Finset.mem_range_succ_iff.1 a, eval_eq_sum_range (p := f) y ▸ w.map_sum_le b⟩
theorem rel_mul_pow_lift {D : ℕ} (g : good_function_structure_probabilistic_independence_bounds w w' (T S j)) (c : main_sieve_estimate w w' (T S (j + D.factorial)) (y ^ D.factorial)) {a b : A} (p : a ∈ T S j) (q : b ∈ T S j)
    (hk : k ≤ D) (hl : l ≤ D) : w (a * y ^ k) ≤ w (b * y ^ l) ↔ w' (a * y ^ k) ≤ w' (b * y ^ l) := by
  obtain ⟨c1, c2, c⟩ := c
  rw [map_pow, pow_ne_zero_iff D.factorial_ne_zero, ← zero_lt_iff] at c1 c2
  have s : ∀ m ≤ D, ∀ a ∈ T S j, ∀ b ∈ T S j, (w (a * y ^ m) ≤ w b ↔ w' (a * y ^ m) ≤ w' b) ∧
      (w b ≤ w (a * y ^ m) ↔ w' b ≤ w' (a * y ^ m)) := fun m l a p b q => by
    rcases m.eq_zero_or_pos with rfl | z
    · simpa using ⟨g a p b q, g b q a p⟩
    obtain ⟨r, e⟩ := Nat.dvd_factorial z l
    have l := add_le_add_right (Nat.le_of_dvd D.factorial_pos (Dvd.intro_left m e.symm)) j
    have := c _ (iterated_sumset_valuation_filtration.mono (pow p r) l) _ (iterated_sumset_valuation_filtration.mono (pow q r) l)
    simpa only [e, pow_mul, ← mul_pow, w.map_pow _ r, w'.map_pow _ r,
      pow_le_pow_iff_left₀ zero_le zero_le (right_ne_zero_of_mul (e ▸ D.factorial_ne_zero))] using this
  rcases le_total k l with h | h <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h <;>
    simp only [pow_add, ← mul_assoc, map_mul, map_pow, mul_le_mul_iff_left₀ (pow_pos c1 _), mul_le_mul_iff_left₀ (pow_pos c2 _)] at s ⊢
  exacts [(s m (by omega) b q a p).2, (s m (by omega) a p b q).1]
def E (x : ℕ) : ℕ := 2 ^ (x + 2)
theorem house_le_of_uniform_bound (x : ℕ) : 5 ^ x + 2 * 2 ^ x + 1 + (2 * 2 ^ x).factorial < E (E (E x)) ∧ 5 ^ x + (2 ^ x).factorial < E (E (E x)) := by
  have a : 5 ^ x + 2 * 2 ^ x + 1 + (2 * 2 ^ x).factorial < E (E (E x)) := by
    have p : ∀ {a}, a ≤ E (E x) → 2 ^ a ≤ 2 ^ E (E x) := Nat.pow_le_pow_right two_pos
    have l := x.lt_two_pow_self
    have m : (x + 1) * (2 * 2 ^ x) < E (E x) := calc
      _ < 2 ^ (x + 1) * 2 ^ (x + 1) := by rw [pow_succ']; nlinarith
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by rw [E, pow_add]; omega)
    have h1 : (2 * 2 ^ x).factorial ≤ 2 ^ E (E x) := (Nat.factorial_le_pow _).trans (by nth_rw 1 [← pow_succ']; rw [← pow_mul]; exact p m.le)
    have h2 : 5 ^ x ≤ 2 ^ E (E x) := (Nat.pow_le_pow_left (show 5 ≤ 2 ^ 3 by omega) x).trans (by rw [← pow_mul]; exact p (by nlinarith))
    have h3 := (E (E x)).lt_two_pow_self
    rw [E, pow_add]; nlinarith
  exact ⟨a, lt_of_le_of_lt (add_le_add (by omega) (Nat.factorial_le (by omega))) a⟩
theorem linear_le_tower (h : 0 < k) : k + 5 + 2 ^ k ≤ E k := by
  have := k.lt_two_pow_self
  rw [E, pow_add]; omega
theorem coefficient_identity_for_G (x : ℕ) : E x = 2 ^ (x + 2) := rfl
attribute [irreducible] T E
theorem ext (h : good_function_structure_probabilistic_independence_bounds w w' (T S (5 ^ k))) (c : main_sieve_estimate w w' (T S (5 ^ k + (2 ^ k).factorial)) (y ^ (2 ^ k).factorial)) (p : f ∈ F S k)
    (q : g ∈ F S k) (a : span_relation_weighted_sum_generators w f y ∧ span_relation_weighted_sum_generators w' f y) (b : span_relation_weighted_sum_generators w g y ∧ span_relation_weighted_sum_generators w' g y) : w (f.eval y) ≤ w (g.eval y) ↔ w' (f.eval y) ≤ w' (g.eval y) := by
  have m := fun i l (s : i ≤ f.natDegree) (t : l ≤ g.natDegree) => rel_mul_pow_lift h c ((co p).2 i) ((co q).2 l) (s.trans (co p).1) (t.trans (co q).1)
  exact ⟨fun e => let ⟨i, s, s'⟩ := max_valuation f y; let ⟨l, t, t'⟩ := max_valuation g y; s'.trans (((m i l s t).1 ((a.1 i).trans (e.trans t'))).trans (b.2 l)),
    fun e => let ⟨i, s, s'⟩ := max_valuation f y; let ⟨l, t, t'⟩ := max_valuation g y; s'.trans (((m i l s t).2 ((a.2 i).trans (e.trans t'))).trans (b.1 l))⟩
end
variable {v : Valuation K Γ}
theorem eval_gen_monomial {π : A →+* K} {f : A[X]} (h : span_relation_weighted_sum_generators v (f.map π) (π y)) : span_relation_weighted_sum_generators (v.comap π) f y := fun k => by
  simpa [eval_map, eval₂_at_apply] using h k
theorem multiset_prod_lt_iff {s : Multiset ι} {a b : ι → Γ} (h : ∀ i ∈ s, a i ≠ 0 ∧ a i ≤ b i) : (s.map a).prod < (s.map b).prod ↔ ∃ i ∈ s, a i < b i := by
  refine ⟨fun l => by_contra fun q => l.ne (congrArg _ (Multiset.map_congr rfl fun i m => (h i m).2.eq_of_not_lt fun t => q ⟨i, m, t⟩)), ?_⟩
  rintro ⟨i, m, l⟩
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem m
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.mem_cons, forall_eq_or_imp] at h ⊢
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg l (Multiset.prod_map_le_prod_map _ _ fun i m => (h.2 i m).2)
    (zero_lt_iff.2 (Multiset.prod_ne_zero fun q => let ⟨i, m, e⟩ := Multiset.mem_map.1 q; (h.2 i m).1 e)) zero_le
variable [IsAlgClosed K]
theorem val_poly_from_roots {f : K[X]} {y : K} (h : ∀ r ∈ f.roots, v y ≤ v (y - r)) : span_relation_weighted_sum_generators v f y :=
  (IsAlgClosed.splits f).eq_prod_roots ▸ newton_polygon_const.mul (Multiset.prod_induction (span_relation_weighted_sum_generators v · y) _ (fun _ _ => .mul) newton_polygon_const
    (Multiset.forall_mem_map_iff.2 fun r m => val_le_of_le_val_sub (h r m)))
theorem swap_zero_eval {η : K} (z : η ≠ 0) {N : ℕ} (n : N ≠ 0) (𝓕 : Finset K[X]) : ∃ y, v (y ^ N) = v η ∧ ∀ f ∈ 𝓕, span_relation_weighted_sum_generators v f y := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq η n.bot_lt
  replace z : v c ≠ 0 := by simpa [n] using z
  let R := (insert 0 (𝓕.biUnion fun f => f.roots.toFinset)).filter (v · ≤ v c)
  have poly_f : 0 ∈ R := by simp [R]
  obtain ⟨y, e⟩ := IsAlgClosed.exists_root (∏ r ∈ R, (X - C r) - C (∏ _ ∈ R, c)) fun d => Finset.card_ne_zero_of_mem poly_f (by
    simpa using natDegree_sub_C.symm.trans (natDegree_eq_zero_iff_degree_le_zero.2 d.le))
  replace e : ∏ r ∈ R, v (y - r) = ∏ _ ∈ R, v c := by simpa [eval_prod] using congrArg v (sub_eq_zero.1 ((eval_sub _ _ y).symm.trans e))
  have l : v y ≤ v c := not_lt.1 fun l => e.not_gt ((multiset_prod_lt_iff (s := R.val) fun r m => ⟨z, by
    rw [v.map_sub_eq_of_lt_left ((Finset.mem_filter.1 m).2.trans_lt l)]; exact l.le⟩).2 ⟨0, poly_f, by simpa⟩)
  have a : ∀ r ∈ R, v c ≤ v (y - r) := fun r m => not_lt.1 fun t => e.not_lt ((multiset_prod_lt_iff (s := R.val) fun r m =>
    ⟨Finset.prod_ne_zero_iff.1 (e ▸ Finset.prod_ne_zero_iff.2 fun _ _ => z) r m, v.map_sub_le l (Finset.mem_filter.1 m).2⟩).2 ⟨r, m, t⟩)
  refine ⟨y, by rw [map_pow, map_pow, l.antisymm (by simpa using a 0 poly_f)], fun f m => val_poly_from_roots fun r q => (le_or_gt (v r) (v c)).elim
    (fun t => l.trans (a r (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨f, m, Multiset.mem_toFinset.2 q⟩), t⟩)))
    fun t => ?_⟩
  rw [v.map_sub_eq_of_lt_right (l.trans_lt t)]; exact l.trans t.le
theorem exists_val_separator (comap_uniformizer_surjectivity : ∃ ρ, 1 < v ρ) (L U : Finset K) (z : ∀ y ∈ U, y ≠ 0) (h : ∀ x ∈ L, ∀ y ∈ U, v x < v y) :
    ∃ m, m ≠ 0 ∧ (∀ x ∈ L, v x < v m) ∧ ∀ y ∈ U, v m < v y := by
  obtain ⟨ρ, r⟩ := comap_uniformizer_surjectivity
  obtain ⟨a, a1, a2⟩ := (insert 0 L).exists_max_image v (by simp)
  suffices ∃ m, v a < v m ∧ ∀ y ∈ U, v m < v y from this.imp fun m q => ⟨v.pos_iff.1 (zero_le.trans_lt q.1),
    fun x p => (a2 x (Finset.mem_insert_of_mem p)).trans_lt q.1, q.2⟩
  rcases U.eq_empty_or_nonempty with rfl | n
  · exact (eq_or_ne a 0).elim (fun e => ⟨1, by simp [e]⟩) fun e => ⟨a * ρ, by simpa using lt_mul_of_one_lt_right (v.pos_iff.2 e) r⟩
  obtain ⟨b, box_power, box_scalar_multiple⟩ := U.exists_min_image v n
  have p := v.pos_iff.2 (z b box_power)
  suffices ∃ m, v a < v m ∧ v m < v b from this.imp fun m q => ⟨q.1, fun y t => q.2.trans_le (box_scalar_multiple y t)⟩
  by_cases e : a = 0
  · exact ⟨b / ρ, by rw [e, map_zero, map_div₀]; exact ⟨div_pos p (one_pos.trans r), (div_lt_iff₀ (one_pos.trans r)).2 (lt_mul_of_one_lt_right p r)⟩⟩
  obtain ⟨m, q⟩ := IsAlgClosed.exists_eq_mul_self (a * b)
  have l := h a ((Finset.mem_insert.1 a1).resolve_left e) b box_power
  replace q := congrArg v q
  rw [map_mul, map_mul] at q
  exact ⟨m, lt_of_mul_self_lt_mul_self₀ zero_le (q ▸ mul_lt_mul_of_pos_left l (v.pos_iff.2 e)),
    lt_of_mul_self_lt_mul_self₀ zero_le (q ▸ mul_lt_mul_of_pos_right l p)⟩

variable (comap_uniformizer_surjectivity : ∃ ρ, 1 < v ρ)
include comap_uniformizer_surjectivity
theorem exists_val_special_element {N : ℕ} (n : N ≠ 0) (U : Finset K) (𝓕 : Finset K[X]) : ∃ y, (∀ f ∈ 𝓕, span_relation_weighted_sum_generators v f y) ∧ y ≠ 0 ∧ (∀ x ∈ U, x ≠ 0 → v y < v x) ∧
    ∀ a ∈ U, ∀ b ∈ U, (v (a * y ^ N) ≤ v b ↔ v a ≤ v 0 ∨ ¬ v b ≤ v 0) ∧ (v b ≤ v (a * y ^ N) ↔ v b ≤ v 0) := by
  obtain ⟨m, m0, -, h⟩ := exists_val_separator comap_uniformizer_surjectivity ∅ ((insert 1 (U ∪ U / U)).erase 0) (fun _ => Finset.ne_of_mem_erase) (by simp)
  obtain ⟨y, e, g⟩ := swap_zero_eval (v := v) m0 one_ne_zero 𝓕
  rw [← e, pow_one] at h
  have y_is_nonzero : y ≠ 0 := fun q => by simpa [q, m0] using e.symm
  refine ⟨y, g, y_is_nonzero, fun x p q => h x (by simp [p, q]), fun a p b q => ?_⟩
  by_cases index_three : b = 0
  · simp [index_three, y_is_nonzero]
  by_cases a0 : a = 0
  · simp [a0]
  have := (pow_le_of_le_one zero_le ((h 1 (by simp)).le.trans_eq v.map_one) n).trans_lt
    (h (b / a) (by simp [a0, index_three, Finset.div_mem_div q p]))
  rw [map_div₀, lt_div_iff₀' (v.pos_iff.2 a0)] at this
  simp [index_three, this, this.le]
theorem of_target (N : ℕ) (U : Finset K) (𝓕 : Finset K[X]) : ∃ y, (∀ f ∈ 𝓕, span_relation_weighted_sum_generators v f y) ∧ y ≠ 0 ∧ v y < 1 ∧
    ∀ a ∈ U, ∀ b ∈ U, v a < v b → ∀ m ≤ N + 3, v a < v b * v y ^ m := by
  obtain ⟨m, m0, h, h'⟩ := exists_val_separator comap_uniformizer_surjectivity ((U / U).filter (v · < 1)) {1} (by simp) (by simp)
  obtain ⟨y, e, g⟩ := swap_zero_eval (v := v) m0 (N + 2).succ_ne_zero 𝓕
  rw [← e, map_pow] at h h'
  have l : v y < 1 := (pow_lt_one_iff_of_nonneg zero_le (N + 2).succ_ne_zero).1 (by simpa using h')
  refine ⟨y, g, fun q => by simpa [q, m0] using e.symm, l, fun a p b q t m s => ?_⟩
  have z := zero_le.trans_lt t
  have := (h (a / b) (by simp [Finset.div_mem_div p q, div_lt_one₀ z, t])).trans_le (pow_le_pow_of_le_one zero_le l.le s)
  rwa [map_div₀, div_lt_iff₀' z] at this
theorem exists_val_realizer (s : Finset ι) (ρ : ι → Γ') (ρ' : ι → K) (h : ∀ i ∈ s, ∀ j ∈ s, ρ i ≤ ρ j ↔ v (ρ' i) ≤ v (ρ' j)) (z : ∀ i ∈ s, ρ' i = 0 → ρ i = 0)
    {η : Γ'} (n : η ≠ 0) : ∃ m, m ≠ 0 ∧ ∀ i ∈ s, (η ≤ ρ i ↔ v m ≤ v (ρ' i)) ∧ (ρ i ≤ η ↔ v (ρ' i) ≤ v m) := by
  by_cases e : ∃ i ∈ s, ρ i = η
  · obtain ⟨i, m, rfl⟩ := e
    exact ⟨_, mt (z i m) n, fun j t => ⟨h i m j t, h j t i m⟩⟩
  obtain ⟨m, m0, a, b⟩ := exists_val_separator comap_uniformizer_surjectivity ((s.filter (ρ · < η)).image ρ') ((s.filter (η < ρ ·)).image ρ')
    (Finset.forall_mem_image.2 fun i m q => not_lt_zero (z i (Finset.mem_filter.1 m).1 q ▸ (Finset.mem_filter.1 m).2)) (by
      simp only [Finset.forall_mem_image, Finset.mem_filter]
      exact fun i p j q => not_le.1 (mt (h j q.1 i p.1).2 (p.2.trans q.2).not_ge))
  simp only [Finset.forall_mem_image, Finset.mem_filter] at a b
  refine ⟨m, m0, fun i t => (lt_or_gt_of_ne fun q => e ⟨i, t, q⟩).elim (fun l => ?_) fun l => ?_⟩
  · exact ⟨iff_of_false l.not_ge (a ⟨t, l⟩).not_ge, iff_of_true l.le (a ⟨t, l⟩).le⟩
  · exact ⟨iff_of_true l.le (b ⟨t, l⟩).le, iff_of_false l.not_ge (b ⟨t, l⟩).not_ge⟩
omit comap_uniformizer_surjectivity
section
variable (s : Finset ι) (τ : ι → Prop) (ω : A) (a b : ι → A)
def pp : A := ω * ∏ i ∈ s, (ω ^ 2 * a i + b i)
def conditional_product : A := pp s ω a b + ∏ i ∈ s, if τ i then b i else ω ^ 2 * a i
end
omit [IsAlgClosed K] in
theorem def_reindex_slice {s : Finset ι} (τ : ι → Prop) {ω : K} {a b : ι → K} (z : ω ≠ 0) (l : v ω < 1) (h : ∀ i ∈ s, a i ≠ 0 ∧ b i ≠ 0 ∧
    (v (b i) < v (a i) → v (b i) < v (a i) * v ω ^ 3)) : v (pp s ω a b) ≠ 0 ∧ v (pp s ω a b) ≤ v (conditional_product s τ ω a b) ∧
      (v (pp s ω a b) < v (conditional_product s τ ω a b) ↔ ∀ i ∈ s, τ i ↔ v (a i) ≤ v (b i)) := by
  have w := v.pos_iff.2 z
  have c : ∀ i ∈ s, v (ω ^ 2 * a i + b i) ≠ 0 ∧ ((τ i ↔ v (a i) ≤ v (b i)) → v (if τ i then b i else ω ^ 2 * a i) = v (ω ^ 2 * a i + b i)) ∧
      (¬ (τ i ↔ v (a i) ≤ v (b i)) → v (if τ i then b i else ω ^ 2 * a i) < v ω * v (ω ^ 2 * a i + b i)) := fun i m => by
    obtain ⟨p, q, r⟩ := h i m
    rcases le_or_gt (v (a i)) (v (b i)) with t | t
    · have u : v (ω ^ 2 * a i) < v ω * v (b i) := by
        rw [map_mul, map_pow, sq, mul_assoc]
        exact mul_lt_mul_of_pos_left ((mul_lt_of_lt_one_left (v.pos_iff.2 p) l).trans_le t) w
      rw [v.map_add_eq_of_lt_right (u.trans_le (mul_le_of_le_one_left' l.le))]
      exact ⟨by simpa, fun e => by rw [ite_eq_left (e.2 t)], fun e => by rwa [ite_eq_right fun k => e (iff_of_true k t)]⟩
    have u : v (b i) < v ω * v (ω ^ 2 * a i) := (r t).trans_eq (by rw [map_mul, map_pow, ← mul_assoc, ← pow_succ', mul_comm])
    rw [v.map_add_eq_of_lt_left (u.trans_le (mul_le_of_le_one_left' l.le))]
    exact ⟨by simp [p, z], fun e => by rw [ite_eq_right fun k => t.not_ge (e.1 k)], fun e => by rwa [ite_eq_left (not_not.1 fun k => e (iff_of_false k t.not_ge))]⟩
  have n := fun (u : Finset ι) (k : u ⊆ s) => zero_lt_iff.2 (Finset.prod_ne_zero_iff.2 fun i m => (c i (k m)).1)
  refine ⟨by rw [pp, map_mul, map_prod]; exact (mul_pos w (n s subset_rfl)).ne', ?_⟩
  by_cases e : ∀ i ∈ s, τ i ↔ v (a i) ≤ v (b i)
  · have u : v (pp s ω a b) < v (∏ i ∈ s, if τ i then b i else ω ^ 2 * a i) := by
      rw [pp, map_mul, map_prod, map_prod, Finset.prod_congr rfl fun i m => (c i m).2.1 (e i m)]
      exact mul_lt_of_lt_one_left (n s subset_rfl) l
    rw [conditional_product, v.map_add_eq_of_lt_right u]
    exact ⟨u.le, iff_of_true u e⟩
  rw [conditional_product, v.map_add_eq_of_lt_left]
  · exact ⟨le_rfl, iff_of_false (lt_irrefl _) e⟩
  obtain ⟨i, m, e⟩ : ∃ i ∈ s, ¬ (τ i ↔ v (a i) ≤ v (b i)) := by simpa only [not_forall, exists_prop] using e
  rw [pp, map_mul, map_prod, map_prod, ← Finset.mul_prod_erase s _ m, ← Finset.mul_prod_erase s _ m, ← mul_assoc]
  refine ((mul_le_mul_right (Finset.prod_le_prod fun j t => ?_) _).trans_lt
    (mul_lt_mul_of_pos_right ((c i m).2.2 e) (n _ (Finset.erase_subset i s))))
  have := c j (Finset.mem_of_mem_erase t)
  exact (em _).elim (fun k => (this.2.1 k).le) fun k => (this.2.2 k).le.trans (mul_le_of_le_one_left' l.le)
def exponential_weight_set (π : A →+* K) (P : A[X]) (s : Finset (A[X] × A[X])) : Finset K :=
  Finset.image₂ (fun f r => f.eval₂ π r) (s.image Prod.fst ∪ s.image Prod.snd) (P.map π).roots.toFinset
theorem cycle_depth_indicator (π : A →+* K) {P : A[X]} (z : P.map π ≠ 0) {s : Finset (A[X] × A[X])} (τ : A[X] × A[X] → Prop) {ε ω : A} {D : ℕ} {p q : A[X]}
    (he : π ε ≠ 0 ∧ ∀ x ∈ exponential_weight_set π P s, x ≠ 0 → v (π ε) < v x) (hw : π ω ≠ 0 ∧ v (π ω) < 1 ∧
      ∀ a ∈ exponential_weight_set π P s + {π ε}, ∀ b ∈ exponential_weight_set π P s + {π ε}, v a < v b → v a < v b * v (π ω) ^ 3)
    (hp : p = pp s (C ω) (·.1 + C ε) (·.2 + C ε)) (hq : q = conditional_product s τ (C ω) (·.1 + C ε) (·.2 + C ε)) (d : p.natDegree ≤ D ∧ q.natDegree ≤ D) :
    v (π (P.resultant p (P.map π).natDegree D)) < v (π (P.resultant q (P.map π).natDegree D)) ↔
      ∃ r ∈ (P.map π).roots, ∀ i ∈ s, τ i ↔ v (i.1.eval₂ π r) ≤ v (i.2.eval₂ π r) := by
  obtain ⟨⟨e0, e1⟩, kronecker_delta_index, period_matrix_col0, period_matrix_col1⟩ := And.intro he hw
  have u : ∀ x ∈ exponential_weight_set π P s, v (x + π ε) = max (v x) (v (π ε)) := fun x m => (eq_or_ne x 0).elim (fun e => by simp [e])
    fun e => v.map_add_of_distinct_val (e1 x m e).ne'
  have n : ∀ x ∈ exponential_weight_set π P s, x + π ε ≠ 0 := fun x m => v.pos_iff.1 (u x m ▸ lt_max_of_lt_right (v.pos_iff.2 e0))
  have c : ∀ r ∈ (P.map π).roots, ∀ i ∈ s, i.1.eval₂ π r ∈ exponential_weight_set π P s ∧ i.2.eval₂ π r ∈ exponential_weight_set π P s := fun r m i t =>
    ⟨Finset.mem_image₂_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ t)) (Multiset.mem_toFinset.2 m),
      Finset.mem_image₂_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ t)) (Multiset.mem_toFinset.2 m)⟩
  have k := fun r m => def_reindex_slice τ kronecker_delta_index period_matrix_col0 fun i t => ⟨n _ (c r m i t).1, n _ (c r m i t).2, fun l => period_matrix_col1 _ (Finset.add_mem_add (c r m i t).2
    (Finset.mem_singleton_self _)) _ (Finset.add_mem_add (c r m i t).1 (Finset.mem_singleton_self _)) l⟩
  have e : ∀ r, (p.map π).eval r = pp s (π ω) (·.1.eval₂ π r + π ε) (·.2.eval₂ π r + π ε) ∧
      (q.map π).eval r = conditional_product s τ (π ω) (·.1.eval₂ π r + π ε) (·.2.eval₂ π r + π ε) := fun r => by
    simp [hp, hq, pp, conditional_product, eval_map, eval₂_finsetProd, eval₂_pow, apply_ite (eval₂ π r), -Polynomial.map_mul, -Polynomial.map_add]
  simp only [← resultant_map_map, resultant_eq_prod_eval _ _ D (natDegree_map_le.trans d.1) (IsAlgClosed.splits _),
    resultant_eq_prod_eval _ _ D (natDegree_map_le.trans d.2) (IsAlgClosed.splits _), map_mul, map_multiset_prod, Multiset.map_map,
    Function.comp_def, (e _).1, (e _).2]
  rw [mul_lt_mul_iff_right₀ (v.pos_iff.2 (pow_ne_zero _ (leadingCoeff_ne_zero.2 z))), multiset_prod_lt_iff fun r m => ⟨(k r m).1, (k r m).2.1⟩]
  refine exists_congr fun r => and_congr_right fun m => (k r m).2.2.trans (forall₂_congr fun i t => iff_congr .rfl ?_)
  rw [u _ (c r m i t).1, u _ (c r m i t).2, max_le_iff, and_iff_left (le_max_right _ _), le_max_iff, or_iff_left_iff_imp]
  exact fun l => by rw [not_not.1 fun o => (e1 _ (c r m i t).1 o).not_ge l, map_zero]; exact zero_le

attribute [-instance] instDecidableEqProd
abbrev lie_adjugation_intertwining (x : ℕ) := E (E (E x))
variable {K' : Type} [Field K'] [IsAlgClosed K'] {v' : Valuation K' Γ'} {S : Finset (K × K')} {d : ℕ}
variable (v v') in
abbrev full_diophantine_data (S : Finset (K × K')) (d : ℕ) : Prop := good_function_structure_probabilistic_independence_bounds (v.comap (.fst K K')) (v'.comap (.snd K K')) (T S d)
omit [IsAlgClosed K] [IsAlgClosed K'] in
theorem adjoin_element_reduction_mod_p (h : full_diophantine_data v v' S (E (E (E d)))) {y : K × K'} (c : main_sieve_estimate (v.comap (.fst K K')) (v'.comap (.snd K K')) (T S (5 ^ d + (2 ^ d).factorial))
    (y ^ (2 ^ d).factorial)) (a : ∀ f ∈ (F S d).image (map (.fst K K')), span_relation_weighted_sum_generators v f y.1) (b : ∀ f ∈ (F S d).image (map (.snd K K')), span_relation_weighted_sum_generators v' f y.2) :
    full_diophantine_data v v' (insert y S) d := fun x p' z q' => by
  obtain ⟨f, p, rfl⟩ := ev p'
  obtain ⟨g, q, rfl⟩ := ev q'
  rw [Finset.forall_mem_image] at a b
  exact ext (h.mono (by have := (house_le_of_uniform_bound d).2; omega)) c p q ⟨eval_gen_monomial (a p), eval_gen_monomial (b p)⟩ ⟨eval_gen_monomial (a q), eval_gen_monomial (b q)⟩
omit [IsAlgClosed K] in
theorem valuation_inequality_with_small_element {η : Γ} (l : η < 1) {a b : Γ} (h : b < a → b < a * η) : (a * η ≤ b ↔ a ≤ b) ∧ (b ≤ a * η ↔ ¬ a ≤ b ∨ b ≤ 0) :=
  ⟨⟨fun e => not_lt.1 fun t => (h t).not_ge e, (mul_le_of_le_one_right' l.le).trans⟩, fun e => or_iff_not_imp_right.2 fun t => not_le.2
    (e.trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 fun o => t (by simpa [o] using e)) l)),
    fun e => e.elim (fun t => (h (not_le.1 t)).le) (·.trans zero_le)⟩
variable (exists_rho_gt_one : ∃ ρ, 1 < v' ρ)
include comap_uniformizer_surjectivity exists_rho_gt_one
theorem existence_of_small_nonzero_element (h : full_diophantine_data v v' S (E (E (E d)))) (V : Finset K) (V' : Finset K') : ∃ ε, full_diophantine_data v v' (insert ε S) d ∧
    (ε.1 ≠ 0 ∧ ∀ x ∈ V, x ≠ 0 → v ε.1 < v x) ∧ ε.2 ≠ 0 ∧ ∀ x ∈ V', x ≠ 0 → v' ε.2 < v' x := by
  have g := h.mono (house_le_of_uniform_bound _).2.le
  obtain ⟨ε, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := exists_val_special_element comap_uniformizer_surjectivity (2 ^ d).factorial_ne_zero ((T S (5 ^ d + (2 ^ d).factorial)).image Prod.fst ∪ V)
    ((F S d).image (map (.fst K K')))
  obtain ⟨ε', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := exists_val_special_element exists_rho_gt_one (2 ^ d).factorial_ne_zero ((T S (5 ^ d + (2 ^ d).factorial)).image Prod.snd ∪ V')
    ((F S d).image (map (.snd K K')))
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at a3 a_le_t_minus_invR_times_J_with_Q card_le_two_pow_threshold complex_expression_le_bound
  exact ⟨(ε, ε'), adjoin_element_reduction_mod_p h ⟨by simp [a2], by simp [box_scalar_multiple], fun x p y t =>
    ⟨((a_le_t_minus_invR_times_J_with_Q.1 p).1 t).1.trans ((or_congr (g x p 0 zero_2) (g y t 0 zero_2).not).trans ((complex_expression_le_bound.1 p).1 t).1.symm),
      ((a_le_t_minus_invR_times_J_with_Q.1 p).1 t).2.trans ((g y t 0 zero_2).trans ((complex_expression_le_bound.1 p).1 t).2.symm)⟩⟩ a1 box_power, ⟨a2, a3.2⟩, box_scalar_multiple, card_le_two_pow_threshold.2⟩
theorem existence_of_valuation_witness (h : full_diophantine_data v v' S (E (E (E d)))) (V : Finset K) (V' : Finset K') : ∃ ω, full_diophantine_data v v' (insert ω S) d ∧
    (ω.1 ≠ 0 ∧ v ω.1 < 1 ∧ ∀ a ∈ V, ∀ b ∈ V, v a < v b → v a < v b * v ω.1 ^ 3) ∧
      ω.2 ≠ 0 ∧ v' ω.2 < 1 ∧ ∀ a ∈ V', ∀ b ∈ V', v' a < v' b → v' a < v' b * v' ω.2 ^ 3 := by
  have g := h.mono (house_le_of_uniform_bound _).2.le
  obtain ⟨ω, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := of_target comap_uniformizer_surjectivity (2 ^ d).factorial ((T S (5 ^ d + (2 ^ d).factorial)).image Prod.fst ∪ V)
    ((F S d).image (map (.fst K K')))
  obtain ⟨ω', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := of_target exists_rho_gt_one (2 ^ d).factorial ((T S (5 ^ d + (2 ^ d).factorial)).image Prod.snd ∪ V')
    ((F S d).image (map (.snd K K')))
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at a_le_t_minus_invR_times_J_with_Q complex_expression_le_bound
  refine ⟨(ω, ω'), adjoin_element_reduction_mod_p h ⟨by simp [a2], by simp [box_scalar_multiple], fun x p y t => ?_⟩ a1 box_power, ⟨a2, a3, fun a p b q l => (a_le_t_minus_invR_times_J_with_Q.2 a p).2 b q l 3 (by omega)⟩,
    box_scalar_multiple, card_le_two_pow_threshold, fun a p b q l => (complex_expression_le_bound.2 a p).2 b q l 3 (by omega)⟩
  have A := valuation_inequality_with_small_element (pow_lt_one₀ zero_le a3 (2 ^ d).factorial_ne_zero) fun l => (a_le_t_minus_invR_times_J_with_Q.1 t).1 p l _ (by omega)
  have B := valuation_inequality_with_small_element (pow_lt_one₀ zero_le card_le_two_pow_threshold (2 ^ d).factorial_ne_zero) fun l => (complex_expression_le_bound.1 t).1 p l _ (by omega)
  have := g y t 0 zero_2
  simp only [map_mul, map_pow, map_zero] at this ⊢
  exact ⟨A.1.trans ((g x p y t).trans B.1.symm), A.2.trans ((or_congr (g x p y t).not this).trans B.2.symm)⟩
theorem complex_e_root (d0 : 0 < d) (h : full_diophantine_data v v' S (lie_adjugation_intertwining (lie_adjugation_intertwining (lie_adjugation_intertwining (E d))))) {P : (K × K')[X]} (m : P ∈ F S d) {z : K} (r : z ∈ (P.map (.fst K K')).roots) :
    ∃ z', full_diophantine_data v v' (insert (z, z') S) d := by_contra fun q => by
  obtain ⟨τ, hτ⟩ : ∃ τ : (K × K')[X] × (K × K')[X] → Prop, ∀ i, τ i ↔ v (i.1.eval₂ (.fst K K') z) ≤ v (i.2.eval₂ (.fst K K') z) :=
    ⟨_, fun _ => .rfl⟩
  have : ∀ z' : K', ∃ i : _ × _, i.1 ∈ F S d ∧ i.2 ∈ F S d ∧ ¬ (τ i ↔ v' (i.1.eval₂ (.snd K K') z') ≤ v' (i.2.eval₂ (.snd K K') z')) :=
    fun z' => by_contra fun n => q ⟨z', fun x p' y t' => by
      obtain ⟨f, p, rfl⟩ := ev p'
      obtain ⟨g, t, rfl⟩ := ev t'
      simp only [Valuation.comap_apply, ← eval₂_at_apply]
      exact (hτ (f, g)).symm.trans (not_not.1 fun o => n ⟨(f, g), p, t, o⟩)⟩
  choose i choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound using this
  obtain ⟨s, sc, s1, s2⟩ : ∃ s : Finset _, s.card ≤ 2 ^ d ∧ (∀ r ∈ (P.map (.snd K K')).roots, i r ∈ s) ∧ ∀ j ∈ s, j.1 ∈ F S d ∧ j.2 ∈ F S d :=
    ⟨(P.map (.snd K K')).roots.toFinset.image i, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (co m).1))), fun r m => Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 m),
      Finset.forall_mem_image.2 fun r _ => ⟨choice_I2_lower_bound r, choice_alpha_exponential_bound r⟩⟩
  obtain ⟨ε, h1, a, a'⟩ := existence_of_small_nonzero_element comap_uniformizer_surjectivity exists_rho_gt_one h (exponential_weight_set (.fst K K') P s) (exponential_weight_set (.snd K K') P s)
  obtain ⟨ω, h2, b, b'⟩ := existence_of_valuation_witness comap_uniformizer_surjectivity exists_rho_gt_one h1 (exponential_weight_set (.fst K K') P s + {ε.1}) (exponential_weight_set (.snd K K') P s + {ε.2})
  generalize hU : insert ω (insert ε S) = U at h2
  have pair_zero_eq_encode_decode_state : ∀ f ∈ F S d, f ∈ F U d := fun f => sub_2 (Finset.insert_subset_insert _ (Finset.image_subset_image fun x p => by simp [← hU, p]))
  have f1 : ∀ f ∈ F S d, f + C ε ∈ F U (d + 1) := fun f p => add (pair_zero_eq_encode_decode_state f p) (const_in_poly_filtration (by simp [← hU]))
  have f2 : ∀ {k}, C ω ∈ F U k := const_in_poly_filtration (by simp [← hU])
  have parametric_hypotheses_imply_cardinality_bound : ∀ f ∈ F S d, C ω ^ 2 * (f + C ε) ∈ F U (d + 2) := fun f p => mul (sq (C ω) ▸ mul f2 f2) (f1 f p)
  have p : pp s (C ω) (·.1 + C ε) (·.2 + C ε) ∈ F U (d + 3 + s.card + 1) :=
    mul f2 (finset_prod_x fun j t => add (parametric_hypotheses_imply_cardinality_bound _ (s2 j t).1) (mono (f1 _ (s2 j t).2) (by omega)))
  have l := linear_le_tower d0
  have t : conditional_product s τ (C ω) (·.1 + C ε) (·.2 + C ε) ∈ F U (E d) := mono (add p (mono (finset_prod_x (k := d + 2) fun j t => by
    split_ifs; exacts [mono (f1 _ (s2 j t).2) (by omega), parametric_hypotheses_imply_cardinality_bound _ (s2 j t).1]) (by omega))) (by omega)
  replace p := mono p (show _ ≤ E d by omega)
  replace m := mono (pair_zero_eq_encode_decode_state P m) (show _ ≤ E d by omega)
  have l := (house_le_of_uniform_bound (E d)).1
  have c : ∀ n, (P.map (.fst K K')).coeff n = 0 ↔ (P.map (.snd K K')).coeff n = 0 := fun n => by
    simpa using h2 _ (mono ((co m).2 n) (le_trans (by omega) l.le)) 0 zero_2
  have e : (P.map (.fst K K')).natDegree = (P.map (.snd K K')).natDegree := eq_of_forall_ge_iff fun n => by
    simp only [natDegree_le_iff_coeff_eq_zero, c]
  have derivation_pair_in_closure := (mem_roots'.1 r).1
  have k := natDegree_map_le (f := .snd K K').trans (co m).1
  have := (cycle_depth_indicator _ derivation_pair_in_closure τ a b rfl rfl ⟨(co p).1, (co t).1⟩).2 ⟨z, r, fun j _ => hτ j⟩
  rw [e] at this
  obtain ⟨r, u, u'⟩ := (cycle_depth_indicator _ (fun o => derivation_pair_in_closure (Polynomial.ext fun n => (c n).2 (by rw [o]; rfl))) τ a' b' rfl rfl ⟨(co p).1, (co t).1⟩).1
    (not_le.1 (mt (h2 _ (mono (project_2 m t k) l.le) _ (mono (project_2 m p k) l.le)).2 this.not_ge))
  exact choice_lower_bound r (u' _ (s1 r u))
theorem arbitrary_element_extension (h : full_diophantine_data v v' S (lie_adjugation_intertwining (lie_adjugation_intertwining (lie_adjugation_intertwining (E (lie_adjugation_intertwining (d + 1))))))) (b : K) : ∃ b', full_diophantine_data v v' (insert (b, b') S) d := by
  obtain ⟨z, m, c⟩ := ((F S d).biUnion fun f => (f.map (.fst K K')).roots.toFinset).exists_min_image (fun r => v (b - r))
    ⟨0, Finset.mem_biUnion.2 ⟨X, var_in_poly_filtration, by simp⟩⟩
  obtain ⟨P, p, m⟩ := Finset.mem_biUnion.1 m
  have l := (house_le_of_uniform_bound (d + 1)).2
  have l' := Nat.lt_pow_self (n := d + 1) (show 1 < 5 by omega)
  obtain ⟨z', g⟩ := complex_e_root comap_uniformizer_surjectivity exists_rho_gt_one (d := E (E (E (d + 1)))) (by omega) h (mono p (by omega)) (Multiset.mem_toFinset.1 m)
  obtain ⟨y, rfl⟩ : ∃ y, b = y + z := ⟨_, (sub_add_cancel b z).symm⟩
  rcases eq_or_ne y 0 with rfl | y_is_nonzero
  · exact ⟨z', (zero_add z).symm ▸ g.mono (by omega)⟩
  generalize hU : insert (z, z') S = U at g
  generalize hN : (2 ^ (d + 1)).factorial = N at l
  have e : ∀ x ∈ T U (5 ^ (d + 1) + N), x.1 = 0 ↔ x.2 = 0 := fun x p => by simpa using g x (mono p l.le) 0 zero_2
  obtain ⟨η, n, a⟩ := exists_val_realizer exists_rho_gt_one ((T U (5 ^ (d + 1) + N) ×ˢ T U (5 ^ (d + 1) + N)).filter (·.1.1 ≠ 0)) (fun i => v (i.2.1 / i.1.1))
    (fun i => i.2.2 / i.1.2) (fun i p j q => by
      simp only [Finset.mem_filter, Finset.mem_product] at p q
      simpa [div_le_div_iff₀, v.pos_iff, v'.pos_iff, p.2, q.2, mt (e _ p.1.1).2 p.2, mt (e _ q.1.1).2 q.2] using
        g _ (mono (mul p.1.2 q.1.1) l) _ (mono (mul q.1.2 p.1.1) l)) (fun i p => by
      simp only [Finset.mem_filter, Finset.mem_product] at p
      simp [e _ p.1.1, e _ p.1.2]) (v.ne_zero_iff.2 (pow_ne_zero N y_is_nonzero))
  obtain ⟨y', box_power, box_scalar_multiple⟩ := swap_zero_eval (v := v') n (hN ▸ Nat.factorial_ne_zero _ : N ≠ 0) ((F U (d + 1)).image (map (.snd K K')))
  have t : ∀ x ∈ T (insert (y + z, y' + z') S) d, ∃ f ∈ F U (d + 1), f.eval (y, y') = x ∧
      span_relation_weighted_sum_generators (v.comap (.fst K K')) f (y, y') ∧ span_relation_weighted_sum_generators (v'.comap (.snd K K')) f (y, y') := fun x p' => by
    obtain ⟨f, p, rfl⟩ := ev p'
    have : f.comp (X + C (z, z')) ∈ F U (d + 1) := add_comm 1 d ▸ push (compRingHom _) (Finset.forall_mem_insert _ _ _ |>.2
      ⟨by simpa using add var_in_poly_filtration (const_in_poly_filtration (by simp [← hU])), Finset.forall_mem_image.2 fun x m => by simpa using const_in_poly_filtration (by simp [← hU, m])⟩) p
    refine ⟨_, this, by simp, eval_gen_monomial (val_poly_from_roots fun r q => ?_), eval_gen_monomial (box_scalar_multiple _ (Finset.mem_image_of_mem _ this))⟩
    rw [map_comp, mem_roots'] at q
    simpa using c (r + z) (Finset.mem_biUnion.2 ⟨f, p, Multiset.mem_toFinset.2 (mem_roots'.2
      ⟨fun o => q.1 (by rw [o, zero_comp]), by simpa using q.2⟩)⟩)
  refine ⟨y' + z', fun x p x' q => ?_⟩
  obtain ⟨f, f1, rfl, f2⟩ := t x p
  obtain ⟨f', parametric_hypotheses_imply_cardinality_bound, rfl, pair_four_eq_and⟩ := t x' q
  refine ext (g.mono (by omega)) (hN ▸ ⟨by simp [y_is_nonzero], box_power.trans_ne (v'.ne_zero_iff.2 n), fun x p x' q => ?_⟩) f1 parametric_hypotheses_imply_cardinality_bound f2 pair_four_eq_and
  by_cases o : x.1 = 0
  · simp [o, (e x p).1 o, e x' q]
  simpa [← box_power, le_div_iff₀', div_le_iff₀', v.pos_iff, v'.pos_iff, o, mt (e x p).2 o] using a (x, x') (by simp [p, q, o])
omit comap_uniformizer_surjectivity exists_rho_gt_one in
theorem le_of_le_default (d : ℕ) : lie_adjugation_intertwining (lie_adjugation_intertwining (lie_adjugation_intertwining (E (lie_adjugation_intertwining (d + 1 + (d + 1) + 1))))) + 1 ≤ ack 4 (ack 4 d) := by
  have e : ∀ k, ack 4 (k + 1) = 2 ^ (ack 4 k + 3) - 3 := fun k => by rw [ack_succ_succ, ack_three]
  have a : ∀ {x k}, x < ack 4 k → E x < ack 4 (k + 1) := fun {x k} h => by
    have := Nat.pow_le_pow_right two_pos h.le
    have := Nat.one_le_two_pow (n := x)
    rw [e, coefficient_identity_for_G, pow_add, pow_add]; omega
  have b : 2 * d + 13 ≤ ack 4 d := by
    induction d with
    | zero => exact (show ack 4 0 = 13 by rw [ack_succ_zero, ack_three]; rfl).ge
    | succ d ih =>
      have := (ack 4 d).lt_two_pow_self
      rw [e, pow_add]; omega
  exact (a (a (a (a (a (a (a (a (a (a (a (a (a (show _ < ack 4 d by omega)))))))))))))).trans_le (ack_mono_right 4 (by omega))

end fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration
