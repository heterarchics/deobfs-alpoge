import Mathlib
set_option autoImplicit false

namespace formal_provable_type_class_framework.primitive_recursive_closure_properties
open Filter

def good_basis_data (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∃ (b : ℕ → ℕ) (p : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel p ∧
  ∀ e t u, (∀ a < b e, t a ↔ u / 2 ^ a % 2 = 1) → (P e t ↔ p e u)

variable {P Q : ℕ → (ℕ → Prop) → Prop} {f : ℕ → ℕ}

theorem pow_two_is_primrec : Primrec fun a : ℕ => 2 ^ a := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .id

theorem good_basis_data.le_of_le_R (hf : Primrec f) : good_basis_data fun e t => t (f e) :=
  ⟨fun e => f e + 1, fun e u => u / 2 ^ f e % 2 = 1, Primrec.succ.comp hf, Primrec.eq.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp .snd (pow_two_is_primrec.comp (hf.comp .fst))) (.const 2)) (.const 1), fun _ _ _ h => h _ (Nat.lt_succ_self _)⟩

theorem good_basis_data.holds_for_neg : good_basis_data P → good_basis_data fun e t => ¬ P e t
  | ⟨b, p, hb, hp, h⟩ => ⟨b, fun e u => ¬ p e u, hb, PrimrecPred.not hp, fun e t u k => not_congr (h e t u k)⟩

theorem good_basis_data.holds_for_and : good_basis_data P → good_basis_data Q → good_basis_data fun e t => P e t ∧ Q e t
  | ⟨b, p, hb, hp, h⟩, ⟨b', p', hb', hp', h'⟩ => ⟨fun e => b e + b' e, fun e u => p e u ∧ p' e u, Primrec.nat_add.comp hb hb',
    PrimrecPred.and hp hp', fun e t u k => and_congr (h e t u fun a l => k a (Nat.lt_add_right _ l))
      (h' e t u fun a l => k a (Nat.lt_add_left _ l))⟩

theorem good_basis_data.comp (hf : Primrec f) : good_basis_data P → good_basis_data fun e t => P (f e) t
  | ⟨b, p, hb, hp, h⟩ => ⟨fun e => b (f e), fun e u => p (f e) u, hb.comp hf, hp.comp (hf.comp .fst) .snd, fun e => h (f e)⟩

theorem good_basis_data.congr (h : good_basis_data P) (e : ∀ e t, P e t ↔ Q e t) : good_basis_data Q :=
  (funext fun a => funext fun t => propext (e a t) : P = Q) ▸ h

theorem good_basis_data.holds_for_imp (h : good_basis_data P) (h' : good_basis_data Q) : good_basis_data fun e t => P e t → Q e t :=
  (h.holds_for_and h'.holds_for_neg).holds_for_neg.congr fun _ _ => by tauto

theorem good_basis_data.iff (h : good_basis_data P) (h' : good_basis_data Q) : good_basis_data fun e t => P e t ↔ Q e t :=
  ((h.holds_for_imp h').holds_for_and (h'.holds_for_imp h)).congr fun _ _ => iff_iff_implies_and_implies.symm

theorem good_basis_data.true : good_basis_data fun _ _ => True := ((good_basis_data.le_of_le_R .id).holds_for_imp (good_basis_data.le_of_le_R .id)).congr fun _ _ => by simp

theorem good_basis_data.bounded_search (h : good_basis_data P) (H : ∀ k t, ∃ e, ¬ P (Nat.pair k e) t) :
    ∃ G : ℕ → ℕ, Computable G ∧ ∀ k t, ∃ e ≤ G k, ¬ P (Nat.pair k e) t := by
  classical
  obtain ⟨b, p, hb, hp, h⟩ := h
  let R : ℕ → ℕ → Prop := fun k n => ∀ u < 2 ^ n, ∃ e < n, b (Nat.pair k e) ≤ n ∧ ¬ p (Nat.pair k e) u
  have h1 : PrimrecRel fun (e : ℕ) (y : ℕ × ℕ × ℕ) => b (Nat.pair y.2.1 e) ≤ y.2.2 ∧ ¬ p (Nat.pair y.2.1 e) y.1 :=
    have a : Primrec fun x : ℕ × ℕ × ℕ × ℕ => Nat.pair x.2.2.1 x.1 :=
      Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst
    PrimrecPred.and (Primrec.nat_le.comp (hb.comp a) (Primrec.snd.comp (Primrec.snd.comp .snd)))
      (PrimrecPred.not (hp.comp a (Primrec.fst.comp .snd)))
  have h2 : PrimrecRel fun (u : ℕ) (y : ℕ × ℕ) => ∃ e < y.2, b (Nat.pair y.1 e) ≤ y.2 ∧ ¬ p (Nat.pair y.1 e) u :=
    (h1.exists_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp .snd)) .id).of_eq fun _ => by simp
  have h3 : PrimrecPred fun y : ℕ × ℕ => R y.1 y.2 := 
    (h2.forall_mem_list.comp (Primrec.list_range.comp (pow_two_is_primrec.comp .snd)) .id).of_eq fun _ => by simp [R]
  have ex : ∀ k, ∃ n, R k n := fun k => by
    by_contra kernel_nonzero
    simp only [R, not_exists, not_forall, not_and, not_not] at kernel_nonzero
    choose u _ hu using kernel_nonzero
    obtain ⟨e, he⟩ := H k fun a => ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
    have e1 : ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ Set.Iio (b (Nat.pair k e)),
        ((∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1) ↔ u n / 2 ^ a % 2 = 1) :=
      (eventually_all_finite (Set.finite_Iio _)).2 fun a _ => by
        by_cases c : ∀ᶠ n in hyperfilter ℕ, u n / 2 ^ a % 2 = 1
        · exact c.mono fun n h => iff_of_true c h
        · exact (Ultrafilter.eventually_not.2 c).mono fun n h => iff_of_false c h
    obtain ⟨n, n1, real_combined_power_bound, degree_triple⟩ := (e1.and (Nat.hyperfilter_le_atTop
      ((eventually_gt_atTop e).and (eventually_ge_atTop (b (Nat.pair k e)))))).exists
    exact he ((h _ _ _ n1).2 (hu n e real_combined_power_bound degree_triple))
  refine ⟨fun k => Nat.find (ex k), Computable.find h3.computablePred ex, fun k t => ?_⟩
  obtain ⟨e, e1, e2, phi_preserves_sum_condition⟩ := Nat.find_spec (ex k) (Nat.ofBits fun a : Fin (Nat.find (ex k)) => decide (t a))
    (Nat.ofBits_lt_two_pow _)
  refine ⟨e, e1.le, fun c => phi_preserves_sum_condition ((h _ _ _ fun a l => ?_).1 c)⟩
  have := Nat.testBit_ofBits_lt (fun a : Fin (Nat.find (ex k)) => decide (t a)) a (l.trans_le e2)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
  exact this.symm

def iterate_unpair_fst (e i : ℕ) : ℕ := ((fun e : ℕ => e.unpair.2)^[i] e).unpair.1
theorem iterate_unpair_fst_succ (e i : ℕ) : iterate_unpair_fst e (i + 1) = iterate_unpair_fst e.unpair.2 i := rfl
@[simp] theorem iterate_unpair_fst_zero_pair (x e : ℕ) : iterate_unpair_fst (Nat.pair x e) 0 = x := by simp [iterate_unpair_fst]
@[simp] theorem iterate_unpair_fst_succ_pair (x e i : ℕ) : iterate_unpair_fst (Nat.pair x e) (i + 1) = iterate_unpair_fst e i := by rw [iterate_unpair_fst_succ, Nat.unpair_pair]
theorem iterate_unpair_fst_le (e i : ℕ) : iterate_unpair_fst e i ≤ e := by
  induction i generalizing e with
  | zero => exact Nat.unpair_left_le e
  | succ i ih => exact (ih _).trans (Nat.unpair_right_le e)
theorem primrec_unpair_snd_primitive_recursive_closure_properties : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp .unpair
theorem primrec_iterate_unpair_fst (i : ℕ) : Primrec fun e => iterate_unpair_fst e i := by
  induction i with
  | zero => exact Primrec.fst.comp .unpair
  | succ i ih => exact ih.comp primrec_unpair_snd_primitive_recursive_closure_properties

variable {U : Type}
abbrev diagonal_structure (U : Type) : Type := ((ℕ → U) → U) × (U → U → Prop)
def val (D : ℕ → diagonal_structure U) (B : U) : ℕ → U
  | 0 => B
  | n + 1 => (D n.unpair.1).1 fun i => val D B (iterate_unpair_fst n.unpair.2 i)
decreasing_by exact Nat.lt_succ_of_le ((iterate_unpair_fst_le _ _).trans (Nat.unpair_right_le _))
def function_pullback_morphism (c e : ℕ) : ℕ := Nat.pair c e + 1
def rule_pair_triple (c x y : ℕ) : ℕ := Nat.pair c (Nat.pair x y)
def closure_relation_check (D : ℕ → diagonal_structure U) (B : U) (a : ℕ) : Prop := (D a.unpair.1).2 (val D B a.unpair.2.unpair.1) (val D B a.unpair.2.unpair.2)
theorem val_zero_eq_zero_cost_monotonicity_and_valuation_properties (D : ℕ → diagonal_structure U) (B : U) : val D B 0 = B := by rw [val]
theorem closure_val_rule_succ {D : ℕ → diagonal_structure U} {c : ℕ} {y : diagonal_structure U} (h : D c = y) (B : U) (e : ℕ) :
    val D B (function_pullback_morphism c e) = y.1 fun i => val D B (iterate_unpair_fst e i) := by rw [function_pullback_morphism, val, Nat.unpair_pair, h]
theorem closure_relation_iff {D : ℕ → diagonal_structure U} {c : ℕ} {y : diagonal_structure U} (h : D c = y) (B : U) (x x' : ℕ) :
    closure_relation_check D B (rule_pair_triple c x x') ↔ y.2 (val D B x) (val D B x') := by simp only [closure_relation_check, rule_pair_triple, Nat.unpair_pair, h]
theorem primrec_rule_code_succ (c : ℕ) (hf : Primrec f) : Primrec fun e => function_pullback_morphism c (f e) := Primrec.succ.comp (Primrec₂.natPair.comp (.const c) hf)
theorem primrec_rule_pair_triple {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun e => Nat.pair (f e) (Nat.pair (g e) 0) :=
  Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hg (.const 0))
theorem good_basis_data.rule_pair_triple (c : ℕ) {g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : good_basis_data fun e t => t (rule_pair_triple c (f e) (g e)) :=
  .le_of_le_R (Primrec₂.natPair.comp (.const c) (Primrec₂.natPair.comp hf hg))

def density_condition_good_points_density (C : (diagonal_structure U → ℕ) → (ℕ → Prop) → Prop) (C₀ : (diagonal_structure U → ℕ) → (ℕ → diagonal_structure U) → U → Prop) : Prop :=
  ∃ S : Set (diagonal_structure U), S.Finite ∧ ∀ c, ∃ P, good_basis_data P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ D B, (∀ y ∈ S, D (c y) = y) → (∀ e, P e (closure_relation_check D B)) ∧ C₀ c D B
variable {C C' : (diagonal_structure U → ℕ) → (ℕ → Prop) → Prop} {C₀ C₀' : (diagonal_structure U → ℕ) → (ℕ → diagonal_structure U) → U → Prop}
theorem density_condition_good_points_density.mono (h : density_condition_good_points_density C C₀) (i : ∀ c t, C c t → C' c t) (i₀ : ∀ c D B, C₀ c D B → C₀' c D B) : density_condition_good_points_density C' C₀' :=
  h.imp fun _ h => ⟨h.1, fun c => (h.2 c).imp fun _ h => ⟨h.1, fun t k => i c t (h.2.1 t k), fun D B k =>
    ⟨(h.2.2 D B k).1, i₀ c D B (h.2.2 D B k).2⟩⟩⟩
theorem density_condition_good_points_density.holds_for_and : density_condition_good_points_density C C₀ → density_condition_good_points_density C' C₀' → density_condition_good_points_density (fun c t => C c t ∧ C' c t) fun c D B => C₀ c D B ∧ C₀' c D B
  | ⟨S, f, h⟩, ⟨S', f', h'⟩ => ⟨S ∪ S', f.union f', fun c =>
    let ⟨_, a, b, d⟩ := h c
    let ⟨_, a', b', d'⟩ := h' c
    ⟨_, a.holds_for_and a', fun t k => ⟨b t fun e => (k e).1, b' t fun e => (k e).2⟩, fun D B k =>
      have r := d D B fun y m => k y (.inl m)
      have r' := d' D B fun y m => k y (.inr m)
      ⟨fun e => ⟨r.1 e, r'.1 e⟩, r.2, r'.2⟩⟩⟩
theorem density_condition_good_points_density.sym (y : diagonal_structure U) : density_condition_good_points_density (fun _ _ => True) fun c D _ => D (c y) = y :=
  ⟨{y}, Set.finite_singleton y, fun _ => ⟨_, .true, fun _ _ => trivial, fun _ _ k => ⟨fun _ => trivial, k y rfl⟩⟩⟩
theorem density_condition_good_points_density.triv (h : ∀ c t, C c t) (h₀ : ∀ c D B, C₀ c D B) : density_condition_good_points_density C C₀ :=
  ⟨∅, Set.finite_empty, fun c => ⟨_, .true, fun t _ => h c t, fun D B _ => ⟨fun _ => trivial, h₀ c D B⟩⟩⟩
theorem density_condition_good_points_density.embed_single_coord (h : density_condition_good_points_density C C₀) {A : (diagonal_structure U → ℕ) → ℕ → (ℕ → Prop) → Prop} (g : ∀ c, good_basis_data (A c))
    (s : ∀ c D B, C₀ c D B → ∀ e, A c e (closure_relation_check D B)) : density_condition_good_points_density (fun c t => C c t ∧ ∀ e, A c e t) C₀ :=
  h.imp fun _ h => ⟨h.1, fun c =>
    let ⟨_, a, b, d⟩ := h.2 c
    ⟨_, a.holds_for_and (g c), fun t k => ⟨b t fun e => (k e).1, fun e => (k e).2⟩, fun D B k =>
      ⟨fun e => ⟨(d D B k).1 e, s c D B (d D B k).2 e⟩, (d D B k).2⟩⟩⟩
theorem density_condition_good_points_density.preimage_2 [Nonempty U] (h : density_condition_good_points_density C C₀) : ∃ c D P, good_basis_data P ∧ (∀ t, (∀ e, P e t) → C c t) ∧
    ∀ B, (∀ e, P e (closure_relation_check D B)) ∧ C₀ c D B := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨D, hD⟩ := Set.countable_iff_exists_subset_range.1 f.countable
  obtain ⟨P, a, b, d⟩ := h (Function.invFun D)
  exact ⟨_, D, P, a, b, fun B => d D B fun y m => Function.invFun_eq (hD m)⟩

theorem quot_out_respects_relation {β : Type} {r : ℕ → ℕ → Prop} (h : ℕ → β) (H : ∀ x y, r x y → h x = h y) (x : ℕ) :
    h (Quot.mk r x).out = h x := congrArg (Quot.lift h H) (Quot.out_eq (Quot.mk r x))
theorem universal_from_pairing {A : ℕ → ℕ → ℕ → Prop} (h : ∀ e, A (iterate_unpair_fst e 0) (iterate_unpair_fst e 1) (iterate_unpair_fst e 2)) (x y z : ℕ) : A x y z := by
  simpa using h (Nat.pair x (Nat.pair y (Nat.pair z 0)))
end formal_provable_type_class_framework.primitive_recursive_closure_properties
