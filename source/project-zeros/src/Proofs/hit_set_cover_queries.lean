module

public import Proofs.entropy_partition_weight
public import Proofs.proposition_indicator_function

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : mesh_data B) : Type := D.A ⊕ D.J ⊕ D.J

def Q_to_B (D : mesh_data B) : Q D → B := Sum.elim D.node (Sum.elim D.edge_node D.edge_node)

def classify_query_to_cell (D : mesh_data B) : Q D → Option D.C :=
  Sum.elim D.mesh_data_map (Sum.elim (fun j => some (D.index_map_2 j)) fun _ => none)

variable {D : mesh_data B}

def in_hit_set (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, classify_query_to_cell D q = some i

def admissible_tree_pullback_submodule (H : Finset D.C) (q : Q D) : Prop := in_hit_set H q ∨ (q.isLeft ∧ D.pt (Q_to_B D q) = true)

theorem empty_set_hits_no_query (q : Q D) : ¬in_hit_set ∅ q := by simp [in_hit_set]

theorem hit_set_insert_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    in_hit_set (insert i H) q ↔ classify_query_to_cell D q = some i ∨ in_hit_set H q := by simp [in_hit_set]

theorem hit_set_singleton_iff {i : D.C} {q : Q D} : in_hit_set {i} q ↔ classify_query_to_cell D q = some i := by simp [in_hit_set]

theorem non_member_exclusion {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D}
    (hq : classify_query_to_cell D q = some i) :
    ¬in_hit_set H q := fun ⟨_, hi', h⟩ => hi (by rwa [Option.some.inj (hq.symm.trans h)])

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
include hD

omit [Fintype B] in
theorem classify_query_determines_value {i : D.C} : ∀ {q : Q D}, classify_query_to_cell D q = some i → Q_to_B D q = D.map_c_to_b i := by
  rintro (a | j | j) h
  exacts [hD.node_eq_index a i h, hD.node_eq_index _ _ ((hD.mesh_consistency j).trans h), by simp [classify_query_to_cell] at h]

omit [Fintype B] in
theorem non_member_excludes_from_cover {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D}
    (hq : classify_query_to_cell D q = some i) : ¬admissible_tree_pullback_submodule H q :=
  fun h => h.elim (non_member_exclusion hi hq) fun h => by simp [classify_query_determines_value hD hq, hD.pt_is_false] at h

end good

variable (t : data_structure_indexed_norm_entropy_fiber D Z W)

abbrev gl_index_type : Type := (B → t.sum_type_with_bool_pair) × (D.J → t.hensel_lift_main)
abbrev state_pair_type_def : Type := t.sum_type_with_bool_pair × t.hensel_lift_main
abbrev grid_index_bounds : Type := ∀ j, t.Dc j

def extract_state : Q D → gl_index_type t → state_pair_type_def t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.edge_node j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → state_pair_type_def t → grid_index_bounds t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def build_triple (a : Prop) (q : Q D) (k x : state_pair_type_def t) (o : grid_index_bounds t) : ℚ :=
  if a then post t q k o else of_submodule (x = k)

theorem conditional_true_case {a : Prop} (h : a) (q : Q D) (k x : state_pair_type_def t) (o : grid_index_bounds t) :
    build_triple t a q k x o = post t q k o := if_pos h

theorem conditional_false_case {a : Prop} (h : ¬a) (q : Q D) (k x : state_pair_type_def t) (o : grid_index_bounds t) :
    build_triple t a q k x o = of_submodule (x = k) := if_neg h

def curry_at_pair (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → state_pair_type_def t) (o : grid_index_bounds t) : ℚ :=
  build_triple t a q (k ι₀) (x ι₀) o * of_submodule (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem dependent_conditional_false_case {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → state_pair_type_def t) (o : grid_index_bounds t) :
    curry_at_pair t a q ι₀ k x o = of_submodule (x = k) := by
  unfold curry_at_pair
  rw [conditional_false_case t h, ← truth_value_conjunction_multiplicative]
  exact prop_to_field_indicator_iff ⟨fun ⟨h0, h1⟩ => funext fun ι => (eq_or_ne ι ι₀).elim (· ▸ h0) (h1 ι),
    fun e => ⟨congrFun e ι₀, fun ι _ => congrFun e ι⟩⟩

def sum_elim_eval (V : Type) (H : Finset D.C) : V ⊕ Q D → gl_index_type t → state_pair_type_def t × grid_index_bounds t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => build_triple t (in_hit_set H q) q (extract_state t q e) x.1 x.2

def indicator_map [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) :
    (V ⊕ Q D → state_pair_type_def t × grid_index_bounds t) → ℚ :=
  house_norm (fun _ => 1) (sum_elim_eval t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def restructure_env (e : gl_index_type t × (Z₀ → gl_index_type t)) : gl_index_type t × (Z₀ → gl_index_type t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.edge_node j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.edge_node j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem restructure_env_involution (e : gl_index_type t × (Z₀ → gl_index_type t)) : restructure_env t c (restructure_env t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [restructure_env, h]
  · cases h : c (D.edge_node j) <;> simp [restructure_env, h]
  · by_cases h : c b = some ι <;> simp [restructure_env, h]
  · by_cases h : c (D.edge_node j) = some ι <;> simp [restructure_env, h]

theorem eval_split_sum_case (e : gl_index_type t × (Z₀ → gl_index_type t)) (q : Q D) :
    extract_state t q (restructure_env t c e).1 = (c (Q_to_B D q)).elim (extract_state t q e.1) fun ι => extract_state t q (e.2 ι) := by
  cases h : c (Q_to_B D q) <;> rcases q with a | j | j <;> simp_all [extract_state, restructure_env, Q_to_B]

theorem eval_split_snd_case (e : gl_index_type t × (Z₀ → gl_index_type t)) (q : Q D) (ι : Z₀) :
    extract_state t q ((restructure_env t c e).2 ι) =
      if c (Q_to_B D q) = some ι then extract_state t q e.1 else extract_state t q (e.2 ι) := by
  by_cases h : c (Q_to_B D q) = some ι <;> rcases q with a | j | j <;> simp_all [extract_state, restructure_env, Q_to_B]

theorem eval_split_snd_update_some (e : gl_index_type t × (Z₀ → gl_index_type t)) (q : Q D) {ι : Z₀} (h : c (Q_to_B D q) = some ι) :
    (fun ι' => extract_state t q ((restructure_env t c e).2 ι')) =
      Function.update (fun ι' => extract_state t q (e.2 ι')) ι (extract_state t q e.1) := by
  funext ι'
  rw [eval_split_snd_case, h, Function.update_apply]
  split_ifs <;> simp_all

theorem eval_split_snd_update_none (e : gl_index_type t × (Z₀ → gl_index_type t)) (q : Q D) (h : c (Q_to_B D q) = none) :
    (fun ι' => extract_state t q ((restructure_env t c e).2 ι')) = fun ι' => extract_state t q (e.2 ι') := by
  simp [eval_split_snd_case, h]

def split_rearrange_equiv {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → gl_index_type t)) × gl_index_type t ≃ gl_index_type t × G × (Z₀ → gl_index_type t) where
  toFun h := ((restructure_env t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (restructure_env t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (restructure_env t (c h.2.1) (h.1, h.2.2)).2), (restructure_env t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, restructure_env_involution]
  right_inv h := by simp only [Prod.mk.eta, restructure_env_involution]

theorem indicator_function_update_eq (x k : Z₀ → state_pair_type_def t) (ι : Z₀) (y : state_pair_type_def t) :
    of_submodule (Function.update x ι y = k) = of_submodule (y = k ι) * of_submodule (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [Function.update_eq_iff, truth_value_conjunction_multiplicative]

theorem indicator_update_agree_off_diag_weighted_sum_evaluation_3 (x k : Z₀ → state_pair_type_def t) (ι : Z₀) (y l : state_pair_type_def t) :
    of_submodule (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      of_submodule (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  prop_to_field_indicator_iff (forall₂_congr fun _ h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem indicator_update_eq_factorization_weighted_sum_evaluation_3 (x k : Z₀ → state_pair_type_def t) (ι : Z₀) (y l : state_pair_type_def t) :
    of_submodule (Function.update x ι y = Function.update k ι l) =
      of_submodule (y = l) * of_submodule (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [indicator_function_update_eq, Function.update_self]
  congr 1
  exact prop_to_field_indicator_iff (forall₂_congr fun _ h => by rw [Function.update_of_ne h])

theorem indicator_gen_update_weight (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → state_pair_type_def t)
    (y l : state_pair_type_def t) (o : grid_index_bounds t) :
    of_submodule (x ι = k ι) * curry_at_pair t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      curry_at_pair t a q ι₀ k x o * of_submodule (y = l) := by
  simp only [curry_at_pair, Function.update_of_ne h]
  rw [mul_left_comm, mul_assoc]
  congr 1
  rw [← truth_value_conjunction_multiplicative, ← truth_value_conjunction_multiplicative]
  refine prop_to_field_indicator_iff ⟨fun ⟨h1, h2⟩ => ⟨fun ι' h' => ?_, by simpa using h2 ι h.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1 ι h.symm, fun ι' h' => ?_⟩⟩
  · rcases eq_or_ne ι' ι with rfl | h''
    · exact h1
    · simpa [Function.update_of_ne h''] using h2 ι' h'
  · rcases eq_or_ne ι' ι with rfl | h''
    · simpa using h2
    · simpa [Function.update_of_ne h''] using h1 ι' h'

end swap

variable (X X₀ Z₀ W₀) in
abbrev weighted_labeling_data : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → gl_index_type t)

variable (Z₀ W₀) in
abbrev product_finite_type : Type := (Z₀ × W₀) × (Z₀ → state_pair_type_def t) × grid_index_bounds t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → state_pair_type_def t) (x : product_finite_type Z₀ W₀ t) : ℚ :=
  of_submodule (q.isLeft → x.1.2 = w) * of_submodule (hz → x.1.1 = ι₀) * curry_at_pair t a q ι₀ k x.2.1 x.2.2

def gen_sum_coproduct (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, weighted_labeling_data Z₀ W₀ X X₀ t → sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p → ℚ
  | .inl v, h, x => of_submodule (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (Q_to_B D q))
      (fun ι => extract_state t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def tensor_eval (T : approximation_data_field_sieve_construction B Z W V X) (l : B → t.sum_type_with_bool_pair) : (∀ v, X v) → ℚ :=
  T.loc_product_form_transfer (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : approximation_data_field_sieve_construction B Z W V X) (T₀ : approximation_data_field_sieve_construction B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : weighted_labeling_data Z₀ W₀ X X₀ t) : ℚ :=
  of_submodule (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    tensor_eval t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]

def global_sum (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p) → ℚ :=
  house_norm (wt t T T₀ s) (gen_sum_coproduct t (admissible_tree_pullback_submodule H) (in_hit_set H) fun q z => z (Q_to_B D q))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
