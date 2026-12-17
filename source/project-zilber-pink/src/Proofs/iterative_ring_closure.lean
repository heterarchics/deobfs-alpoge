import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.arithmetical_definability
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def definable_x : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => definable_x k S ∪ image2 (· + ·) (definable_x k S) (definable_x k S) ∪ image2 (· * ·) (definable_x k S) (definable_x k S) ∪ (- ·) '' definable_x k S ∪ (·⁻¹) '' definable_x k S
theorem up (h : a ∈ definable_x j S) (l : j ≤ k := by omega) : a ∈ definable_x k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem c_i_nonzero : 0 ∈ definable_x k S := up (j := 0) (.inl rfl)
theorem main_result_step_two : 1 ∈ definable_x k S := up (j := 0) (.inr (.inl rfl))
theorem lift_to_extended_index (h : a ∈ S) : a ∈ definable_x k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ definable_x k S) (q : b ∈ definable_x k S) : a + b ∈ definable_x (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ definable_x k S) (q : b ∈ definable_x k S) : a * b ∈ definable_x (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem neg_2 (p : a ∈ definable_x k S) : -a ∈ definable_x (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem action_preserves_membership (p : a ∈ definable_x k S) : a⁻¹ ∈ definable_x (k + 1) S := .inr ⟨a, p, rfl⟩
theorem sub_2 (p : a ∈ definable_x k S) (q : b ∈ definable_x k S) : a - b ∈ definable_x (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (neg_2 q)
theorem limit_height_le_a (h : S ⊆ definable_x j S') : definable_x k S ⊆ definable_x (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [c_i_nonzero, main_result_step_two, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), neg_2 (t p), action_preserves_membership (t p)]
theorem mulSet_mono (h : S ⊆ S') : definable_x k S ⊆ definable_x k S' := fun _ a => up (limit_height_le_a (j := 0) (fun _ b => lift_to_extended_index (h b)) a)
theorem mulSet_finite (h : S.Finite) : (definable_x k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ definable_x k S) : ∑ i ∈ s, x i ∈ definable_x (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact c_i_nonzero
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem height_prod_le {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ definable_x k S) : ∏ i ∈ s, x i ∈ definable_x (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact main_result_step_two
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ definable_x k S) (n : ℕ) : a ^ n ∈ definable_x (k + n) S := by simpa using height_prod_le (s := .range n) fun _ _ => h
theorem lift_compat_map_eq (n : ℕ) : (n : A) ∈ definable_x n S := by simpa using height_sum_le_bounded_arithmetic_instances_3 (k := 0) (S := S) (s := .range n) fun _ _ => main_result_step_two
omit [Inv A] in
def is_mvpolynomial_family (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem is_mvpolynomial_family.mono (h : f ∈ is_mvpolynomial_family d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ is_mvpolynomial_family e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem is_mvpolynomial_family.fin (h : S.Finite) : (is_mvpolynomial_family d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace is_mvpolynomial_family
theorem up (h : f ∈ is_mvpolynomial_family d (definable_x j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ is_mvpolynomial_family e (definable_x k S) := mono h (fun _ a => arithmetical_definability.up a l') l
theorem monomial_two_var (h : a ∈ definable_x k S) (l : i ≤ d := by omega) : monomial i a ∈ is_mvpolynomial_family d (definable_x k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, c_i_nonzero]⟩
theorem C (h : a ∈ definable_x k S) : C a ∈ is_mvpolynomial_family d (definable_x k S) := monomial_two_var h
theorem integrable_zero_2 : (0 : A[X]) ∈ is_mvpolynomial_family d (definable_x k S) := ⟨Nat.zero_le _, fun _ => c_i_nonzero⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ is_mvpolynomial_family d (definable_x k S) := monomial_two_var main_result_step_two
variable (p : f ∈ is_mvpolynomial_family d (definable_x k S))
include p
theorem add (q : g ∈ is_mvpolynomial_family d (definable_x k S)) : f + g ∈ is_mvpolynomial_family d (definable_x (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ arithmetical_definability.add (p.2 i) (q.2 i)⟩
theorem neg_2 : -f ∈ is_mvpolynomial_family d (definable_x (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ arithmetical_definability.neg_2 (p.2 i)⟩
theorem sub_2 (q : g ∈ is_mvpolynomial_family d (definable_x k S)) : f - g ∈ is_mvpolynomial_family d (definable_x (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (neg_2 q)
theorem monotone_sub (h : a ∈ definable_x k S) : Polynomial.C a * f ∈ is_mvpolynomial_family d (definable_x (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ arithmetical_definability.mul h (p.2 i)⟩
theorem mul (q : g ∈ is_mvpolynomial_family e (definable_x k S)) : f * g ∈ is_mvpolynomial_family (d + e) (definable_x (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact arithmetical_definability.up (height_sum_le_bounded_arithmetic_instances_3 fun x _ => arithmetical_definability.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact c_i_nonzero⟩
theorem shift_deriv : derivative f ∈ is_mvpolynomial_family (d - 1) (definable_x (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact arithmetical_definability.mul (arithmetical_definability.up (p.2 _)) (arithmetical_definability.up (lift_compat_map_eq _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact c_i_nonzero⟩
theorem ev (h : a ∈ definable_x k S) : f.eval a ∈ definable_x (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact arithmetical_definability.up (height_sum_le_bounded_arithmetic_instances_3 (k := k + d + 1) fun i m => arithmetical_definability.mul (arithmetical_definability.up (p.2 i)) (arithmetical_definability.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem linear_combination_of_evaluations (q : g ∈ is_mvpolynomial_family 1 (definable_x k S)) : f.comp g ∈ is_mvpolynomial_family d (definable_x (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (arithmetical_definability.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem bounded_div_instance [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ is_mvpolynomial_family d (definable_x k S) → f ∈ is_mvpolynomial_family d (definable_x k S) → f.degree < n →
    ∃ q ∈ is_mvpolynomial_family d (definable_x (k + 4 * n) S), ∃ r ∈ is_mvpolynomial_family d (definable_x (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, integrable_zero_2, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, integrable_zero_2, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact arithmetical_definability.sub_2 (arithmetical_definability.up (p.2 i)) (arithmetical_definability.mul (p.2 _) (by split_ifs; exacts [a.2 _, c_i_nonzero]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (monomial_two_var (arithmetical_definability.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end is_mvpolynomial_family
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.action_preserves_membership (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.Z_make_monic (h : Z S) (p : f ∈ is_mvpolynomial_family d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.action_preserves_membership (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem eval_fst_map (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem eval_snd_map (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure filtration_structure_valuation_eval_degree_root_set {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem filtration_structure_valuation_eval_degree_root_set.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : filtration_structure_valuation_eval_degree_root_set G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem uniform_ratio_holds {G : ℕ → Set (K × K')} (g : filtration_structure_valuation_eval_degree_root_set G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ definable_x k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have double_submodule_via_product : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (double_submodule_via_product a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := t _ a
    · exact ⟨p, double_submodule_via_product a1, q, double_submodule_via_product a2, a3, a_le_t_minus_invR_times_J_with_Q⟩
    · obtain ⟨p', bound_iterated, q', k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 k_leq_R_bound)).2.2 _ (m bound_iterated a2)).1, _, (g.st _ _ (m a2 k_leq_R_bound)).1, a3.mul card_le_two_pow_T, by rw [← a_le_t_minus_invR_times_J_with_Q, ← block_matrix_assembly]; ring⟩
    · obtain ⟨p', bound_iterated, q', k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 bound_iterated)).1, _, (g.st _ _ (m a2 k_leq_R_bound)).1, a3.mul card_le_two_pow_T, by rw [← a_le_t_minus_invR_times_J_with_Q, ← block_matrix_assembly]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, double_submodule_via_product a2, a3, by rw [← a_le_t_minus_invR_times_J_with_Q]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, double_submodule_via_product a1, q, double_submodule_via_product a2, a3, by rw [a3.mul_left_eq_zero.1 a_le_t_minus_invR_times_J_with_Q]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.action_preserves_membership (double_submodule_via_product a1) o)
    refine ⟨q, double_submodule_via_product a2, p, double_submodule_via_product a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (a_le_t_minus_invR_times_J_with_Q ▸ this))
    rw [← a_le_t_minus_invR_times_J_with_Q]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure respects_quadratic_scaling (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def base_change_data (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → base_change_data r r' (definable_x (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', base_change_data r r' (eval (b, b') '' is_mvpolynomial_family d (definable_x 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem base_change_data.mono (h : base_change_data r r' S') (s : S ⊆ S') : base_change_data r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : respects_quadratic_scaling r) (ρ' : respects_quadratic_scaling r')
include ρ ρ'
theorem base_change_data.z (h : base_change_data r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem base_change_data.uniform_ratio_holds {G : ℕ → Set (K × K')} (g : filtration_structure_valuation_eval_degree_root_set G) (s : S ⊆ G 0) (h : base_change_data r r' (G (2 * k + 2))) : base_change_data r r' (definable_x k S) := fun u a v b => by
  have t := arithmetical_definability.uniform_ratio_holds g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, bound_iterated, q', k_leq_R_bound, card_le_two_pow_T, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m k_leq_R_bound k_leq_R_bound)) _ (m (m bound_iterated k_leq_R_bound) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul card_le_two_pow_T)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem base_change_data.triple_iteration_growth {β : K × K'} (h : base_change_data r r' (eval β '' is_mvpolynomial_family (2 ^ (2 * k + 2)) (definable_x (8 ^ (2 * k + 2)) S))) : base_change_data r r' (definable_x k (insert β S)) := by
  refine base_change_data.uniform_ratio_holds ρ ρ' (G := fun j => eval β '' is_mvpolynomial_family (2 ^ j) (definable_x (8 ^ j) S)) ⟨⟨⟨_, is_mvpolynomial_family.C c_i_nonzero, eval_C⟩, _, is_mvpolynomial_family.C main_result_step_two, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, is_mvpolynomial_family.up p, rfl⟩, ⟨_, is_mvpolynomial_family.up (is_mvpolynomial_family.neg_2 p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, is_mvpolynomial_family.up (is_mvpolynomial_family.add p q), eval_add⟩, _, is_mvpolynomial_family.up (is_mvpolynomial_family.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, is_mvpolynomial_family.X, eval_X⟩, ⟨_, is_mvpolynomial_family.C (lift_to_extended_index a), eval_C⟩]
end
end fast_growing_bounds_algebraic.arithmetical_definability
