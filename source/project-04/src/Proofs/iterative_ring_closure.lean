import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.arithmetical_definability
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def epsilon_closure : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => epsilon_closure k S ∪ image2 (· + ·) (epsilon_closure k S) (epsilon_closure k S) ∪ image2 (· * ·) (epsilon_closure k S) (epsilon_closure k S) ∪ (- ·) '' epsilon_closure k S ∪ (·⁻¹) '' epsilon_closure k S
theorem up (h : a ∈ epsilon_closure j S) (l : j ≤ k := by omega) : a ∈ epsilon_closure k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem linear_bound_13b_plus_1 : 0 ∈ epsilon_closure k S := up (j := 0) (.inl rfl)
theorem computable_add_self : 1 ∈ epsilon_closure k S := up (j := 0) (.inr (.inl rfl))
theorem pair_def (h : a ∈ S) : a ∈ epsilon_closure k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ epsilon_closure k S) (q : b ∈ epsilon_closure k S) : a + b ∈ epsilon_closure (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ epsilon_closure k S) (q : b ∈ epsilon_closure k S) : a * b ∈ epsilon_closure (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem rel_neg_x (p : a ∈ epsilon_closure k S) : -a ∈ epsilon_closure (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem inv_2 (p : a ∈ epsilon_closure k S) : a⁻¹ ∈ epsilon_closure (k + 1) S := .inr ⟨a, p, rfl⟩
theorem sub_2 (p : a ∈ epsilon_closure k S) (q : b ∈ epsilon_closure k S) : a - b ∈ epsilon_closure (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (rel_neg_x q)
theorem limit_height_le_a (h : S ⊆ epsilon_closure j S') : epsilon_closure k S ⊆ epsilon_closure (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [linear_bound_13b_plus_1, computable_add_self, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), rel_neg_x (t p), inv_2 (t p)]
theorem mulSet_mono (h : S ⊆ S') : epsilon_closure k S ⊆ epsilon_closure k S' := fun _ a => up (limit_height_le_a (j := 0) (fun _ b => pair_def (h b)) a)
theorem mulSet_finite (h : S.Finite) : (epsilon_closure k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem growth_bound_finset_sum {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ epsilon_closure k S) : ∑ i ∈ s, x i ∈ epsilon_closure (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact linear_bound_13b_plus_1
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem finset_prod_x {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ epsilon_closure k S) : ∏ i ∈ s, x i ∈ epsilon_closure (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact computable_add_self
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ epsilon_closure k S) (n : ℕ) : a ^ n ∈ epsilon_closure (k + n) S := by simpa using finset_prod_x (s := .range n) fun _ _ => h
theorem equiv_refl_nat (n : ℕ) : (n : A) ∈ epsilon_closure n S := by simpa using growth_bound_finset_sum (k := 0) (S := S) (s := .range n) fun _ _ => computable_add_self
omit [Inv A] in
def poly_bounded_coeff_valuation_eval_degree_root_set (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem poly_bounded_coeff_valuation_eval_degree_root_set.mono (h : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem poly_bounded_coeff_valuation_eval_degree_root_set.fin (h : S.Finite) : (poly_bounded_coeff_valuation_eval_degree_root_set d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace poly_bounded_coeff_valuation_eval_degree_root_set
theorem up (h : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set e (epsilon_closure k S) := mono h (fun _ a => arithmetical_definability.up a l') l
theorem rel_mul_pow_lift (h : a ∈ epsilon_closure k S) (l : i ≤ d := by omega) : monomial i a ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, linear_bound_13b_plus_1]⟩
theorem C (h : a ∈ epsilon_closure k S) : C a ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S) := rel_mul_pow_lift h
theorem zero_2 : (0 : A[X]) ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S) := ⟨Nat.zero_le _, fun _ => linear_bound_13b_plus_1⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S) := rel_mul_pow_lift computable_add_self
variable (p : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S))
include p
theorem add (q : g ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S)) : f + g ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ arithmetical_definability.add (p.2 i) (q.2 i)⟩
theorem rel_neg_x : -f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ arithmetical_definability.rel_neg_x (p.2 i)⟩
theorem sub_2 (q : g ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S)) : f - g ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (rel_neg_x q)
theorem const_mul_mem_succ (h : a ∈ epsilon_closure k S) : Polynomial.C a * f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ arithmetical_definability.mul h (p.2 i)⟩
theorem mul (q : g ∈ poly_bounded_coeff_valuation_eval_degree_root_set e (epsilon_closure k S)) : f * g ∈ poly_bounded_coeff_valuation_eval_degree_root_set (d + e) (epsilon_closure (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact arithmetical_definability.up (growth_bound_finset_sum fun x _ => arithmetical_definability.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact linear_bound_13b_plus_1⟩
theorem shift_deriv : derivative f ∈ poly_bounded_coeff_valuation_eval_degree_root_set (d - 1) (epsilon_closure (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact arithmetical_definability.mul (arithmetical_definability.up (p.2 _)) (arithmetical_definability.up (equiv_refl_nat _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact linear_bound_13b_plus_1⟩
theorem ev (h : a ∈ epsilon_closure k S) : f.eval a ∈ epsilon_closure (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact arithmetical_definability.up (growth_bound_finset_sum (k := k + d + 1) fun i m => arithmetical_definability.mul (arithmetical_definability.up (p.2 i)) (arithmetical_definability.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem linear_map_preserves_reduction (q : g ∈ poly_bounded_coeff_valuation_eval_degree_root_set 1 (epsilon_closure k S)) : f.comp g ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (arithmetical_definability.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem log_level_div [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S) → f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S) → f.degree < n →
    ∃ q ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + 4 * n) S), ∃ r ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, zero_2, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, zero_2, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact arithmetical_definability.sub_2 (arithmetical_definability.up (p.2 i)) (arithmetical_definability.mul (p.2 _) (by split_ifs; exacts [a.2 _, linear_bound_13b_plus_1]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (rel_mul_pow_lift (arithmetical_definability.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end poly_bounded_coeff_valuation_eval_degree_root_set
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.inv_2 (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.pad_with_N (h : Z S) (p : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.inv_2 (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem eval_fst_map (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem eval_snd_map (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure filtration_structure_valuation_eval_degree_root_set {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem filtration_structure_valuation_eval_degree_root_set.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : filtration_structure_valuation_eval_degree_root_set G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem fraction_ring_exists {G : ℕ → Set (K × K')} (g : filtration_structure_valuation_eval_degree_root_set G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ epsilon_closure k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have primrec_snd_unpair : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (primrec_snd_unpair a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := t _ a
    · exact ⟨p, primrec_snd_unpair a1, q, primrec_snd_unpair a2, a3, a_le_t_minus_invR_times_J_with_Q⟩
    · obtain ⟨p', box_power, q', box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 box_scalar_multiple)).2.2 _ (m box_power a2)).1, _, (g.st _ _ (m a2 box_scalar_multiple)).1, a3.mul card_le_two_pow_threshold, by rw [← a_le_t_minus_invR_times_J_with_Q, ← complex_expression_le_bound]; ring⟩
    · obtain ⟨p', box_power, q', box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 box_power)).1, _, (g.st _ _ (m a2 box_scalar_multiple)).1, a3.mul card_le_two_pow_threshold, by rw [← a_le_t_minus_invR_times_J_with_Q, ← complex_expression_le_bound]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, primrec_snd_unpair a2, a3, by rw [← a_le_t_minus_invR_times_J_with_Q]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, primrec_snd_unpair a1, q, primrec_snd_unpair a2, a3, by rw [a3.mul_left_eq_zero.1 a_le_t_minus_invR_times_J_with_Q]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.inv_2 (primrec_snd_unpair a1) o)
    refine ⟨q, primrec_snd_unpair a2, p, primrec_snd_unpair a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (a_le_t_minus_invR_times_J_with_Q ▸ this))
    rw [← a_le_t_minus_invR_times_J_with_Q]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure respects_quadratic_scaling (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def valid_encoding_structure_conditional_midpoint_protocol (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → valid_encoding_structure_conditional_midpoint_protocol r r' (epsilon_closure (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', valid_encoding_structure_conditional_midpoint_protocol r r' (eval (b, b') '' poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem valid_encoding_structure_conditional_midpoint_protocol.mono (h : valid_encoding_structure_conditional_midpoint_protocol r r' S') (s : S ⊆ S') : valid_encoding_structure_conditional_midpoint_protocol r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : respects_quadratic_scaling r) (ρ' : respects_quadratic_scaling r')
include ρ ρ'
theorem valid_encoding_structure_conditional_midpoint_protocol.z (h : valid_encoding_structure_conditional_midpoint_protocol r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem valid_encoding_structure_conditional_midpoint_protocol.fraction_ring_exists {G : ℕ → Set (K × K')} (g : filtration_structure_valuation_eval_degree_root_set G) (s : S ⊆ G 0) (h : valid_encoding_structure_conditional_midpoint_protocol r r' (G (2 * k + 2))) : valid_encoding_structure_conditional_midpoint_protocol r r' (epsilon_closure k S) := fun u a v b => by
  have t := arithmetical_definability.fraction_ring_exists g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, box_power, q', box_scalar_multiple, card_le_two_pow_threshold, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m box_scalar_multiple box_scalar_multiple)) _ (m (m box_power box_scalar_multiple) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul card_le_two_pow_threshold)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem valid_encoding_structure_conditional_midpoint_protocol.adjoin_elem {β : K × K'} (h : valid_encoding_structure_conditional_midpoint_protocol r r' (eval β '' poly_bounded_coeff_valuation_eval_degree_root_set (2 ^ (2 * k + 2)) (epsilon_closure (8 ^ (2 * k + 2)) S))) : valid_encoding_structure_conditional_midpoint_protocol r r' (epsilon_closure k (insert β S)) := by
  refine valid_encoding_structure_conditional_midpoint_protocol.fraction_ring_exists ρ ρ' (G := fun j => eval β '' poly_bounded_coeff_valuation_eval_degree_root_set (2 ^ j) (epsilon_closure (8 ^ j) S)) ⟨⟨⟨_, poly_bounded_coeff_valuation_eval_degree_root_set.C linear_bound_13b_plus_1, eval_C⟩, _, poly_bounded_coeff_valuation_eval_degree_root_set.C computable_add_self, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, poly_bounded_coeff_valuation_eval_degree_root_set.up p, rfl⟩, ⟨_, poly_bounded_coeff_valuation_eval_degree_root_set.up (poly_bounded_coeff_valuation_eval_degree_root_set.rel_neg_x p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, poly_bounded_coeff_valuation_eval_degree_root_set.up (poly_bounded_coeff_valuation_eval_degree_root_set.add p q), eval_add⟩, _, poly_bounded_coeff_valuation_eval_degree_root_set.up (poly_bounded_coeff_valuation_eval_degree_root_set.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, poly_bounded_coeff_valuation_eval_degree_root_set.X, eval_X⟩, ⟨_, poly_bounded_coeff_valuation_eval_degree_root_set.C (pair_def a), eval_C⟩]
end
end fast_growing_bounds_algebraic.arithmetical_definability
