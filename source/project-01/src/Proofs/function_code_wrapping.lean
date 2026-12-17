import Proofs.provable_type_class
import Proofs.primitive_recursive_closure_3
set_option autoImplicit false

namespace formal_provable_type_class_framework.primitive_recursive_closure_properties
open Classical
noncomputable section
variable {σ : Type} {analytic_chart_data_structure : σ → Type} [∀ s, Nonempty (analytic_chart_data_structure s)]

def set_at_index {s : σ} (a : analytic_chart_data_structure s) : ∀ s, analytic_chart_data_structure s := Function.update (fun _ => Classical.ofNonempty) s a
theorem set_at_index_eval {s : σ} (a : analytic_chart_data_structure s) : set_at_index a s = a := Function.update_self _ _ _
def wrap_function_as_code {s : σ} (F : (ℕ → ∀ s, analytic_chart_data_structure s) → analytic_chart_data_structure s) : diagonal_structure (∀ s, analytic_chart_data_structure s) := (fun w => set_at_index (F w), fun _ _ => True)
omit [∀ s, Nonempty (analytic_chart_data_structure s)] in
def wrap_relation_as_code {a b : σ} (r : analytic_chart_data_structure a → analytic_chart_data_structure b → Prop) : diagonal_structure (∀ s, analytic_chart_data_structure s) := (fun w => w 0, fun u v => r (u a) (v b))
theorem eval_function_code {D : ℕ → diagonal_structure (∀ s, analytic_chart_data_structure s)} {c : ℕ} {s : σ} {F : (ℕ → ∀ s, analytic_chart_data_structure s) → analytic_chart_data_structure s} (h : D c = wrap_function_as_code F) (B) (e : ℕ) :
    val D B (function_pullback_morphism c e) s = F fun i => val D B (iterate_unpair_fst e i) := (congrFun (closure_val_rule_succ h B e) s).trans (set_at_index_eval _)
def build_context_list (M : type_class analytic_chart_data_structure) : ∀ Γ : List σ, (ℕ → ∀ s, M.T s) → good_structure_bilinear_form_shift_operator M Γ
  | [], _ => ()
  | s :: Γ, w => (w 0 s, build_context_list M Γ fun i => w (i + 1))
def equality_code_index (c : diagonal_structure (∀ s, analytic_chart_data_structure s) → ℕ) (s : σ) : ℕ := c (wrap_relation_as_code fun x y : analytic_chart_data_structure s => x = y)
def wrap_binary_function_as_code {a b s : σ} (f : analytic_chart_data_structure a → analytic_chart_data_structure b → analytic_chart_data_structure s) : diagonal_structure (∀ s, analytic_chart_data_structure s) := wrap_function_as_code fun w => f (w 0 a) (w 1 b)
def pair_code_index (n x y : ℕ) : ℕ := function_pullback_morphism n (Nat.pair x (Nat.pair y 0))
theorem eval_binary_function_code {D : ℕ → diagonal_structure (∀ s, analytic_chart_data_structure s)} {c : ℕ} {a b s : σ} {f : analytic_chart_data_structure a → analytic_chart_data_structure b → analytic_chart_data_structure s} (h : D c = wrap_binary_function_as_code f) (B) (x y : ℕ) :
    val D B (pair_code_index c x y) s = f (val D B x a) (val D B y b) := (eval_function_code h B _).trans (by simp)
def noetherian_condition (c : diagonal_structure (∀ s, analytic_chart_data_structure s) → ℕ) (t : ℕ → Prop) : type_class analytic_chart_data_structure where
  T s := Quot fun x y => t (rule_pair_triple (equality_code_index c s) x y)
  ap f x y := Quot.mk _ (pair_code_index (c (wrap_binary_function_as_code f)) x.out y.out)
  bound_card_product_function_space a := Quot.mk _ (function_pullback_morphism (c (wrap_function_as_code fun _ => a)) 0)
  range_x_subset_elim_x_y r x y := t (rule_pair_triple (c (wrap_relation_as_code r)) x.out y.out)
def mk (c : diagonal_structure (∀ s, analytic_chart_data_structure s) → ℕ) (t : ℕ → Prop) (x : ℕ) (s : σ) : (noetherian_condition c t).T s := Quot.mk _ x
def weighted_finsupp_sum_def (c : diagonal_structure (∀ s, analytic_chart_data_structure s) → ℕ) (t : ℕ → Prop) (Γ : List σ) (e : ℕ) : good_structure_bilinear_form_shift_operator (noetherian_condition c t) Γ := build_context_list _ Γ fun i => mk c t (iterate_unpair_fst e i)
def mu_prime_at_base (D : ℕ → diagonal_structure (∀ s, analytic_chart_data_structure s)) (B : ∀ s, analytic_chart_data_structure s) (Γ : List σ) (e : ℕ) : good_structure_bilinear_form_shift_operator (trivial_type_class analytic_chart_data_structure) Γ :=
  build_context_list (trivial_type_class analytic_chart_data_structure) Γ fun i => val D B (iterate_unpair_fst e i)
theorem decode_cons_model (c : diagonal_structure (∀ s, analytic_chart_data_structure s) → ℕ) (t) (s Γ) (x e : ℕ) : weighted_finsupp_sum_def c t (s :: Γ) (Nat.pair x e) = (mk c t x s, weighted_finsupp_sum_def c t Γ e) := by
  show (mk c t (iterate_unpair_fst (Nat.pair x e) 0) s, weighted_finsupp_sum_def c t Γ (Nat.pair x e).unpair.2) = _
  rw [iterate_unpair_fst_zero_pair, Nat.unpair_pair]
omit [∀ s, Nonempty (analytic_chart_data_structure s)] in
theorem decode_cons_valuation (D : ℕ → diagonal_structure (∀ s, analytic_chart_data_structure s)) (B) (s Γ) (x e : ℕ) : mu_prime_at_base D B (s :: Γ) (Nat.pair x e) = (val D B x s, mu_prime_at_base D B Γ e) := by
  show (val D B (iterate_unpair_fst (Nat.pair x e) 0) s, mu_prime_at_base D B Γ (Nat.pair x e).unpair.2) = _
  rw [iterate_unpair_fst_zero_pair, Nat.unpair_pair]

omit [∀ s, Nonempty (analytic_chart_data_structure s)] in
theorem eq_iff_val_eq_for_type (s : σ) : density_condition_good_points_density (U := ∀ s, analytic_chart_data_structure s) (fun _ _ => True) fun c D B => ∀ x y, closure_relation_check D B (rule_pair_triple (equality_code_index c s) x y) ↔ val D B x s = val D B y s :=
  (density_condition_good_points_density.sym _).mono (fun _ _ h => h) fun _ _ B h => closure_relation_iff h B

theorem function_ap_iff_val_commutes {a b s : σ} (f : analytic_chart_data_structure a → analytic_chart_data_structure b → analytic_chart_data_structure s) :
    density_condition_good_points_density (fun c t => ∀ x y, (noetherian_condition c t).ap f (mk c t x a) (mk c t y b) = mk c t (pair_code_index (c (wrap_binary_function_as_code f)) x y) s)
      fun c D B => ∀ x y, val D B (pair_code_index (c (wrap_binary_function_as_code f)) x y) s = f (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Primrec fun e => pair_code_index n (iterate_unpair_fst e i) (iterate_unpair_fst e j) := fun n i j => primrec_rule_code_succ n (primrec_rule_pair_triple (primrec_iterate_unpair_fst i) (primrec_iterate_unpair_fst j))
  refine ((((density_condition_good_points_density.sym (wrap_binary_function_as_code f)).holds_for_and ((eq_iff_val_eq_for_type a).holds_for_and ((eq_iff_val_eq_for_type b).holds_for_and (eq_iff_val_eq_for_type s)))).embed_single_coord
    (fun c => (good_basis_data.rule_pair_triple (equality_code_index c a) (primrec_iterate_unpair_fst 0) (primrec_iterate_unpair_fst 1)).holds_for_imp (good_basis_data.rule_pair_triple (equality_code_index c s) (p (c (wrap_binary_function_as_code f)) 0 2) (p (c (wrap_binary_function_as_code f)) 1 2)))
    fun c D B h e k => ?_).embed_single_coord
    (fun c => (good_basis_data.rule_pair_triple (equality_code_index c b) (primrec_iterate_unpair_fst 0) (primrec_iterate_unpair_fst 1)).holds_for_imp (good_basis_data.rule_pair_triple (equality_code_index c s) (p (c (wrap_binary_function_as_code f)) 2 0) (p (c (wrap_binary_function_as_code f)) 2 1)))
    fun c D B h e k => ?_).mono (fun c t h x y => ?_) fun c D B h => eval_binary_function_code h.1 B
  · exact (h.2.2.2 _ _).2 (by rw [eval_binary_function_code h.1, eval_binary_function_code h.1, (h.2.1 _ _).1 k])
  · exact (h.2.2.2 _ _).2 (by rw [eval_binary_function_code h.1, eval_binary_function_code h.1, (h.2.2.1 _ _).1 k])
  · have h1 := universal_from_pairing (A := fun x x' y => t (rule_pair_triple (equality_code_index c a) x x') → t (rule_pair_triple (equality_code_index c s) (pair_code_index (c (wrap_binary_function_as_code f)) x y) (pair_code_index (c (wrap_binary_function_as_code f)) x' y))) h.1.2
    have h2 := universal_from_pairing (A := fun y y' x => t (rule_pair_triple (equality_code_index c b) y y') → t (rule_pair_triple (equality_code_index c s) (pair_code_index (c (wrap_binary_function_as_code f)) x y) (pair_code_index (c (wrap_binary_function_as_code f)) x y'))) h.2
    exact (quot_out_respects_relation (fun x => mk c t (pair_code_index (c (wrap_binary_function_as_code f)) x (Quot.out (mk c t y b))) s) (fun x x' k => Quot.sound (h1 x x' _ k)) x).trans
      (quot_out_respects_relation (fun y => mk c t (pair_code_index (c (wrap_binary_function_as_code f)) x y) s) (fun y y' k => Quot.sound (h2 y y' x k)) y)

theorem relation_iff_val_holds {a b : σ} (r : analytic_chart_data_structure a → analytic_chart_data_structure b → Prop) :
    density_condition_good_points_density (fun c t => ∀ x y, (noetherian_condition c t).range_x_subset_elim_x_y r (mk c t x a) (mk c t y b) ↔ t (rule_pair_triple (c (wrap_relation_as_code r)) x y))
      fun c D B => ∀ x y, closure_relation_check D B (rule_pair_triple (c (wrap_relation_as_code r)) x y) ↔ r (val D B x a) (val D B y b) := by
  have p : ∀ n i j, good_basis_data fun e t => t (rule_pair_triple n (iterate_unpair_fst e i) (iterate_unpair_fst e j)) := fun n i j => .rule_pair_triple n (primrec_iterate_unpair_fst i) (primrec_iterate_unpair_fst j)
  have q : density_condition_good_points_density (U := ∀ s, analytic_chart_data_structure s) (fun _ _ => True) fun c D B => ∀ x y, closure_relation_check D B (rule_pair_triple (c (wrap_relation_as_code r)) x y) ↔ r (val D B x a) (val D B y b) :=
    (density_condition_good_points_density.sym _).mono (fun _ _ h => h) fun _ _ B h => closure_relation_iff h B
  refine (((q.holds_for_and ((eq_iff_val_eq_for_type a).holds_for_and (eq_iff_val_eq_for_type b))).embed_single_coord
    (fun c => (p (equality_code_index c a) 0 1).holds_for_imp ((p (c (wrap_relation_as_code r)) 0 2).iff (p (c (wrap_relation_as_code r)) 1 2))) fun c D B h e k => ?_).embed_single_coord
    (fun c => (p (equality_code_index c b) 0 1).holds_for_imp ((p (c (wrap_relation_as_code r)) 2 0).iff (p (c (wrap_relation_as_code r)) 2 1))) fun c D B h e k => ?_).mono
    (fun c t h x y => ?_) fun c D B h => h.1
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.1 _ _).1 k]) (h.1 _ _).symm)
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.2 _ _).1 k]) (h.1 _ _).symm)
  · have h1 := universal_from_pairing (A := fun x x' y => t (rule_pair_triple (equality_code_index c a) x x') → (t (rule_pair_triple (c (wrap_relation_as_code r)) x y) ↔ t (rule_pair_triple (c (wrap_relation_as_code r)) x' y))) h.1.2
    have h2 := universal_from_pairing (A := fun y y' x => t (rule_pair_triple (equality_code_index c b) y y') → (t (rule_pair_triple (c (wrap_relation_as_code r)) x y) ↔ t (rule_pair_triple (c (wrap_relation_as_code r)) x y'))) h.2
    exact iff_of_eq ((quot_out_respects_relation (fun x => t (rule_pair_triple (c (wrap_relation_as_code r)) x (Quot.out (mk c t y b)))) (fun x x' k => propext (h1 x x' _ k)) x).trans
      (quot_out_respects_relation (fun y => t (rule_pair_triple (c (wrap_relation_as_code r)) x y)) (fun y y' k => propext (h2 y y' x k)) y))

theorem eq_iff_val_eq_x (s : σ) : density_condition_good_points_density (U := ∀ s, analytic_chart_data_structure s) (fun c t => ∀ x y, mk c t x s = mk c t y s ↔ t (rule_pair_triple (equality_code_index c s) x y))
    fun c D B => ∀ x y, closure_relation_check D B (rule_pair_triple (equality_code_index c s) x y) ↔ val D B x s = val D B y s :=
  ((relation_iff_val_holds fun x y : analytic_chart_data_structure s => x = y).embed_single_coord (fun c => good_basis_data.rule_pair_triple (equality_code_index c s) .id .id) fun _ _ _ h _ => (h _ _).2 rfl).mono
    (fun _ _ h x y => ⟨fun e => (h.1 x y).1 (by rw [e]; exact (h.1 y y).2 (h.2 y)), fun k => Quot.sound k⟩) fun _ _ _ h => h

theorem constant_function_val_recovers {s : σ} (a : analytic_chart_data_structure s) : density_condition_good_points_density (U := ∀ s, analytic_chart_data_structure s) (fun _ _ => True) fun c D B => val D B (function_pullback_morphism (c (wrap_function_as_code fun _ => a)) 0) s = a :=
  (density_condition_good_points_density.sym _).mono (fun _ _ h => h) fun _ _ B h => eval_function_code h B 0

theorem enumeration_realization {Γ : List σ} {s : σ} {τ : ∀ M : type_class analytic_chart_data_structure, good_structure_bilinear_form_shift_operator M Γ → M.T s} (h : bounded_degree_condition_witness_weighted_valuation Γ s τ) : ∃ f : (diagonal_structure (∀ s, analytic_chart_data_structure s) → ℕ) → ℕ → ℕ,
    (∀ c, Primrec (f c)) ∧ density_condition_good_points_density (fun c t => ∀ e, τ (noetherian_condition c t) (weighted_finsupp_sum_def c t Γ e) = mk c t (f c e) s)
      fun c D B => ∀ e, τ (trivial_type_class analytic_chart_data_structure) (mu_prime_at_base D B Γ e) = val D B (f c e) s := by
  induction h with
  | hd Γ s => exact ⟨fun _ e => iterate_unpair_fst e 0, fun _ => primrec_iterate_unpair_fst 0, .triv (fun _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  | drop_prefix_x s' _ ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨fun c e => f c e.unpair.2, fun c => (a c).comp primrec_unpair_snd_primitive_recursive_closure_properties,
      b.mono (fun _ _ h e => h e.unpair.2) fun _ _ _ h e => h e.unpair.2⟩
  | bound_card_product_function_space Γ s a => exact ⟨fun c _ => function_pullback_morphism (c (wrap_function_as_code fun _ => a)) 0, fun _ => .const _,
      (constant_function_val_recovers a).mono (fun _ _ _ _ => rfl) fun _ _ _ h _ => h.symm⟩
  | ap g _ _ ih ih' =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := ih'
    exact ⟨fun c e => pair_code_index (c (wrap_binary_function_as_code g)) (f c e) (f' c e), fun c => primrec_rule_code_succ _ (primrec_rule_pair_triple (a c) (a' c)),
      ((b.holds_for_and b').holds_for_and (function_ap_iff_val_commutes g)).mono (fun c t h e => (congrArg₂ ((noetherian_condition c t).ap g) (h.1.1 e) (h.1.2 e)).trans (h.2 _ _))
        fun _ _ _ h e => (congrArg₂ g (h.1.1 e) (h.1.2 e)).trans (h.2 _ _).symm⟩

theorem predicate_enumeration_realization {Γ : List σ} {φ : ∀ M : type_class analytic_chart_data_structure, good_structure_bilinear_form_shift_operator M Γ → Prop} (h : formula_in_context Γ φ) : ∃ P : (diagonal_structure (∀ s, analytic_chart_data_structure s) → ℕ) → ℕ → (ℕ → Prop) → Prop,
    (∀ c, good_basis_data (P c)) ∧ density_condition_good_points_density (fun c t => ∀ e, φ (noetherian_condition c t) (weighted_finsupp_sum_def c t Γ e) ↔ P c e t)
      fun c D B => ∀ e, φ (trivial_type_class analytic_chart_data_structure) (mu_prime_at_base D B Γ e) ↔ P c e (closure_relation_check D B) := by
  induction h with
  | @eq Γ s _ _ h h' =>
    obtain ⟨f, a, b⟩ := enumeration_realization h
    obtain ⟨f', a', b'⟩ := enumeration_realization h'
    exact ⟨fun c e t => t (rule_pair_triple (equality_code_index c s) (f c e) (f' c e)), fun c => .rule_pair_triple _ (a c) (a' c),
      ((b.holds_for_and b').holds_for_and (eq_iff_val_eq_x s)).mono (fun c t h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | range_x_subset_elim_x_y r h h' =>
    obtain ⟨f, a, b⟩ := enumeration_realization h
    obtain ⟨f', a', b'⟩ := enumeration_realization h'
    exact ⟨fun c e t => t (rule_pair_triple (c (wrap_relation_as_code r)) (f c e) (f' c e)), fun c => .rule_pair_triple _ (a c) (a' c),
      ((b.holds_for_and b').holds_for_and (relation_iff_val_holds r)).mono
        (fun c t h e => (iff_of_eq (congrArg₂ ((noetherian_condition c t).range_x_subset_elim_x_y r) (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ r (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | not _ ih =>
    obtain ⟨P, a, b⟩ := ih
    exact ⟨fun c e t => ¬ P c e t, fun c => (a c).holds_for_neg, b.mono (fun _ _ h e => not_congr (h e)) fun _ _ _ h e => not_congr (h e)⟩
  | and _ _ ih ih' =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨P', a', b'⟩ := ih'
    exact ⟨fun c e t => P c e t ∧ P' c e t, fun c => (a c).holds_for_and (a' c),
      (b.holds_for_and b').mono (fun _ _ h e => and_congr (h.1 e) (h.2 e)) fun _ _ _ h e => and_congr (h.1 e) (h.2 e)⟩
  | @all Γ s φ _ ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨F, hF⟩ : ∃ F : (ℕ → ∀ s, analytic_chart_data_structure s) → analytic_chart_data_structure s, ∀ w, φ (trivial_type_class analytic_chart_data_structure) (F w, build_context_list (trivial_type_class analytic_chart_data_structure) Γ w) → ∀ x : analytic_chart_data_structure s, φ (trivial_type_class analytic_chart_data_structure) (x, build_context_list (trivial_type_class analytic_chart_data_structure) Γ w) :=
      ⟨fun w => epsilon fun x : analytic_chart_data_structure s => ¬ φ (trivial_type_class analytic_chart_data_structure) (x, build_context_list (trivial_type_class analytic_chart_data_structure) Γ w), fun w h x => by_contra fun n =>
        epsilon_spec (p := fun x : analytic_chart_data_structure s => ¬ φ (trivial_type_class analytic_chart_data_structure) (x, build_context_list (trivial_type_class analytic_chart_data_structure) Γ w)) ⟨x, n⟩ h⟩
    have g : ∀ c, good_basis_data fun e t => P c (Nat.pair (function_pullback_morphism (c (wrap_function_as_code F)) e) e) t := fun c =>
      (a c).comp (Primrec₂.natPair.comp (primrec_rule_code_succ _ .id) .id)
    have k : ∀ c D B, ((∀ e, φ (trivial_type_class analytic_chart_data_structure) (mu_prime_at_base D B (s :: Γ) e) ↔ P c e (closure_relation_check D B)) ∧ D (c (wrap_function_as_code F)) = wrap_function_as_code F) →
        ∀ e, (∀ x : analytic_chart_data_structure s, φ (trivial_type_class analytic_chart_data_structure) (x, mu_prime_at_base D B Γ e)) ↔ P c (Nat.pair (function_pullback_morphism (c (wrap_function_as_code F)) e) e) (closure_relation_check D B) := fun c D B h e => by
      rw [← h.1, decode_cons_valuation, eval_function_code h.2]
      exact ⟨fun h => h _, hF _⟩
    refine ⟨_, g, ((b.holds_for_and (density_condition_good_points_density.sym (wrap_function_as_code F))).embed_single_coord (fun c => ((g c).comp primrec_unpair_snd_primitive_recursive_closure_properties).holds_for_imp (a c))
      fun c D B h e m => (h.1 e).1 ((k c D B h _).2 m _)).mono (fun c t h e => ⟨fun m => (h.1.1 _).1 ?_, fun m x => ?_⟩) k⟩
    · rw [decode_cons_model]; exact m _
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      have := (h.1.1 _).2 (h.2 (Nat.pair x e) (by rw [Nat.unpair_pair]; exact m))
      rw [decode_cons_model] at this
      exact this
end
end formal_provable_type_class_framework.primitive_recursive_closure_properties

namespace formal_provable_type_class_framework
open primitive_recursive_closure_properties
theorem computable_bound_existence_established : computable_bound_existence_formal_provable_type_class_framework := by
  rintro σ analytic_chart_data_structure _ n z sc lt option_condition ⟨φ, hφ, h0, H⟩
  obtain ⟨P, a, b⟩ := predicate_enumeration_realization hφ
  obtain ⟨c, D, A, g, h1, h2⟩ := ((b.holds_for_and ((function_ap_iff_val_commutes sc).holds_for_and (constant_function_val_recovers z))).holds_for_and ((relation_iff_val_holds lt).holds_for_and (relation_iff_val_holds option_condition))).preimage_2
  let nm : ℕ → ℕ := fun k => (fun x => pair_code_index (c (wrap_binary_function_as_code sc)) x x)^[k] (function_pullback_morphism (c (wrap_function_as_code fun _ => z)) 0)
  have sum_of_coefficients : Primrec nm := Primrec.nat_iterate (h := fun (_ : ℕ) x => pair_code_index (c (wrap_binary_function_as_code sc)) x x) .id (.const _)
    ((primrec_rule_code_succ _ (primrec_rule_pair_triple .id .id)).comp .snd)
  obtain ⟨G, hG, h⟩ := (((g.comp primrec_unpair_snd_primitive_recursive_closure_properties).holds_for_and ((a c).comp (.const 0))).holds_for_and ((good_basis_data.rule_pair_triple (c (wrap_relation_as_code lt)) (sum_of_coefficients.comp primrec_unpair_snd_primitive_recursive_closure_properties) (.const 0)).holds_for_and
    (good_basis_data.rule_pair_triple (c (wrap_relation_as_code option_condition)) (sum_of_coefficients.comp (primrec_iterate_unpair_fst 0)) (.const 0)))).bounded_search fun k t => by
      by_contra kernel_nonzero
      simp only [not_exists, not_not, Nat.unpair_pair, iterate_unpair_fst_zero_pair] at kernel_nonzero
      obtain ⟨⟨r1, r2, -⟩, real_inequality_convexity, zmod4_eval_ring_hom⟩ := h1 t fun e => (kernel_nonzero e).1.1
      have e : ∀ j, (noetherian_condition c t).le_of_le_default z sc j = mk c t (nm j) n := fun j =>
        ((show Function.Semiconj (fun x => mk c t x n) (fun x => pair_code_index (c (wrap_binary_function_as_code sc)) x x) fun x => (noetherian_condition c t).ap sc x x from
          fun x => (r2 x x).symm).iterate_right j _).symm
      refine H (noetherian_condition c t) ((r1 0).2 (kernel_nonzero 0).1.2) k (mk c t 0 n) (fun j => ?_) ?_
      · rw [e]; exact (real_inequality_convexity _ _).2 (kernel_nonzero j).2.1
      · rw [e]; exact (zmod4_eval_ring_hom _ _).2 (kernel_nonzero 0).2.2
  refine ⟨G, hG, fun k B hB hb => ?_⟩
  obtain ⟨j, hj, hn⟩ := h k (closure_relation_check D (set_at_index B))
  obtain ⟨poly_f, ⟨r1, r2, etale_lifting_2⟩, real_inequality_convexity, zmod4_eval_ring_hom⟩ := h2 (set_at_index B)
  have e : ∀ j, val D (set_at_index B) (nm j) n = (trivial_type_class analytic_chart_data_structure).le_of_le_default z sc j := fun j =>
    ((show Function.Semiconj (fun x => val D (set_at_index B) x n) (fun x => pair_code_index (c (wrap_binary_function_as_code sc)) x x) fun x => sc x x from
      fun x => r2 x x).iterate_right j _).trans (congrArg (fun x => sc x x)^[j] etale_lifting_2)
  simp only [Nat.unpair_pair, iterate_unpair_fst_zero_pair] at hn
  refine hn ⟨⟨poly_f j, (r1 0).1 h0⟩, (real_inequality_convexity _ _).2 ?_, (zmod4_eval_ring_hom _ _).2 ?_⟩
  · rw [e, val_zero_eq_zero_cost_monotonicity_and_valuation_properties, set_at_index_eval]; exact hB j hj
  · rw [e, val_zero_eq_zero_cost_monotonicity_and_valuation_properties, set_at_index_eval]; exact hb
end formal_provable_type_class_framework
