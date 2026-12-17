module

public import Proofs.entropy_partition_weight
public import Proofs.rational_indicator_function

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : mesh_data B) : Type := D.A ⊕ D.J ⊕ D.J

def Q_to_B (D : mesh_data B) : Q D → B := Sum.elim D.node (Sum.elim D.edge_node D.edge_node)

def Q_to_Option_C (D : mesh_data B) : Q D → Option D.C := Sum.elim D.mesh_data_map (Sum.elim (fun j => some (D.index_map_2 j)) fun _ => none)

variable {D : mesh_data B}

def in_hit_set (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, Q_to_Option_C D q = some i

def representable (H : Finset D.C) (q : Q D) : Prop := in_hit_set H q ∨ (q.isLeft ∧ D.pt (Q_to_B D q) = true)

theorem not_in_empty_hit_set (q : Q D) : ¬in_hit_set ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem hit_set_insert_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    in_hit_set (insert i H) q ↔ Q_to_Option_C D q = some i ∨ in_hit_set H q := by simp [in_hit_set]

theorem hit_set_singleton_iff {i : D.C} {q : Q D} : in_hit_set {i} q ↔ Q_to_Option_C D q = some i := by simp [in_hit_set]

theorem not_in_hit_set_when_disjoint {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : Q_to_Option_C D q = some i) :
    ¬in_hit_set H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.good_basis_data ε γ₀)
include hD

omit [Fintype B] in
theorem eq_composition_weighted_sum_evaluation (j : D.J) : D.edge_node j = D.map_c_to_b (D.index_map_2 j) := hD.node_eq_index _ _ (hD.mesh_consistency j)

omit [Fintype B] in
theorem Q_to_B_eq_of_some {i : D.C} : ∀ {q : Q D}, Q_to_Option_C D q = some i → Q_to_B D q = D.map_c_to_b i
  | .inl a, h => hD.node_eq_index a i h
  | .inr (.inl j), h => (eq_composition_weighted_sum_evaluation hD j).trans (congrArg D.map_c_to_b (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem not_consistent_if_uncovered {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : Q_to_Option_C D q = some i) :
    ¬representable H q := by
  rintro (h | ⟨-, h⟩)
  · exact not_in_hit_set_when_disjoint hi hq h
  · rw [Q_to_B_eq_of_some hD hq, hD.pt_is_false] at h
    exact Bool.false_ne_true h

end good

variable (t : data_structure_indexed_norm_entropy_fiber D Z W)

abbrev holomorphic_function : Type := (B → t.bounded_mv_polynomial_norm) × (D.J → t.data_structure_height_bounds_and_theta_series_approximation)
abbrev character_to_measure_map : Type := t.bounded_mv_polynomial_norm × t.data_structure_height_bounds_and_theta_series_approximation
abbrev conclusion_hypotheses : Type := ∀ j, t.Dc j

def extract_state : Q D → holomorphic_function t → character_to_measure_map t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.edge_node j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → character_to_measure_map t → conclusion_hypotheses t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def build_triple (a : Prop) (q : Q D) (k x : character_to_measure_map t) (o : conclusion_hypotheses t) : ℚ := if a then post t q k o else is_unit_of_is_unit_submodule (x = k)

theorem conditional_eval_true {a : Prop} (h : a) (q : Q D) (k x : character_to_measure_map t) (o : conclusion_hypotheses t) : build_triple t a q k x o = post t q k o :=
  ite_eq_left h

theorem conditional_eval_false {a : Prop} (h : ¬a) (q : Q D) (k x : character_to_measure_map t) (o : conclusion_hypotheses t) : build_triple t a q k x o = is_unit_of_is_unit_submodule (x = k) :=
  ite_eq_right h

def curry_at_pair (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → character_to_measure_map t) (o : conclusion_hypotheses t) : ℚ :=
  build_triple t a q (k ι₀) (x ι₀) o * is_unit_of_is_unit_submodule (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem indexed_eval_false {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → character_to_measure_map t) (o : conclusion_hypotheses t) :
    curry_at_pair t a q ι₀ k x o = is_unit_of_is_unit_submodule (x = k) := by
  rw [curry_at_pair, conditional_eval_false t h, ← card_conj]
  refine prop_to_field_indicator_iff ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def sum_elim_eval (V : Type) (H : Finset D.C) : V ⊕ Q D → holomorphic_function t → character_to_measure_map t × conclusion_hypotheses t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => build_triple t (in_hit_set H q) q (extract_state t q e) x.1 x.2

def indicator_map [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → character_to_measure_map t × conclusion_hypotheses t) → ℚ :=
  has_transition (fun _ => 1) (sum_elim_eval t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def swap_indices (e : holomorphic_function t × (Z₀ → holomorphic_function t)) : holomorphic_function t × (Z₀ → holomorphic_function t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.edge_node j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.edge_node j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem restructure_env_involution (e : holomorphic_function t × (Z₀ → holomorphic_function t)) : swap_indices t c (swap_indices t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [swap_indices, h]
  · cases h : c (D.edge_node j) <;> simp [swap_indices, h]
  · by_cases h : c b = some ι <;> simp [swap_indices, h]
  · by_cases h : c (D.edge_node j) = some ι <;> simp [swap_indices, h]

theorem extract_state_restructured (e : holomorphic_function t × (Z₀ → holomorphic_function t)) (q : Q D) :
    extract_state t q (swap_indices t c e).1 = (c (Q_to_B D q)).elim (extract_state t q e.1) fun ι => extract_state t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [extract_state, swap_indices, Q_to_B, h]
  · cases h : c (D.edge_node j) <;> simp [extract_state, swap_indices, Q_to_B, h]
  · cases h : c (D.edge_node j) <;> simp [extract_state, swap_indices, Q_to_B, h]

theorem split_eval_conditional (e : holomorphic_function t × (Z₀ → holomorphic_function t)) (q : Q D) (ι : Z₀) :
    extract_state t q ((swap_indices t c e).2 ι) = if c (Q_to_B D q) = some ι then extract_state t q e.1 else extract_state t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [extract_state, swap_indices, Q_to_B, h]
  · by_cases h : c (D.edge_node j) = some ι <;> simp [extract_state, swap_indices, Q_to_B, h]
  · by_cases h : c (D.edge_node j) = some ι <;> simp [extract_state, swap_indices, Q_to_B, h]

theorem split_eval_update_some (e : holomorphic_function t × (Z₀ → holomorphic_function t)) (q : Q D) {ι : Z₀} (h : c (Q_to_B D q) = some ι) :
    (fun ι' => extract_state t q ((swap_indices t c e).2 ι')) =
      Function.update (fun ι' => extract_state t q (e.2 ι')) ι (extract_state t q e.1) := by
  funext ι'
  rw [split_eval_conditional, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem split_eval_none (e : holomorphic_function t × (Z₀ → holomorphic_function t)) (q : Q D) (h : c (Q_to_B D q) = none) :
    (fun ι' => extract_state t q ((swap_indices t c e).2 ι')) = fun ι' => extract_state t q (e.2 ι') := by
  funext ι'
  rw [split_eval_conditional, h, ite_eq_right (by simp)]

def split_rearrange_equiv {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → holomorphic_function t)) × holomorphic_function t ≃ holomorphic_function t × G × (Z₀ → holomorphic_function t) where
  toFun h := ((swap_indices t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (swap_indices t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (swap_indices t (c h.2.1) (h.1, h.2.2)).2), (swap_indices t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, restructure_env_involution]
  right_inv h := by simp only [Prod.mk.eta, restructure_env_involution]

theorem indicator_update_eq (x k : Z₀ → character_to_measure_map t) (ι : Z₀) (y : character_to_measure_map t) :
    is_unit_of_is_unit_submodule (Function.update x ι y = k) = is_unit_of_is_unit_submodule (y = k ι) * is_unit_of_is_unit_submodule (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← card_conj, Function.update_eq_iff]

theorem indicator_update_agree_off_diag_weighted_sum_evaluation_2 (x k : Z₀ → character_to_measure_map t) (ι : Z₀) (y l : character_to_measure_map t) :
    is_unit_of_is_unit_submodule (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      is_unit_of_is_unit_submodule (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  prop_to_field_indicator_iff (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem indicator_update_eq_factorization_weighted_sum_evaluation_2 (x k : Z₀ → character_to_measure_map t) (ι : Z₀) (y l : character_to_measure_map t) :
    is_unit_of_is_unit_submodule (Function.update x ι y = Function.update k ι l) = is_unit_of_is_unit_submodule (y = l) * is_unit_of_is_unit_submodule (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [indicator_update_eq, Function.update_self]
  exact congrArg _ (prop_to_field_indicator_iff (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem kernel_update_value_swap (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → character_to_measure_map t) (y l : character_to_measure_map t) (o : conclusion_hypotheses t) :
    is_unit_of_is_unit_submodule (x ι = k ι) * curry_at_pair t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      curry_at_pair t a q ι₀ k x o * is_unit_of_is_unit_submodule (y = l) := by
  rw [curry_at_pair, curry_at_pair, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← card_conj,
    ← card_conj]
  congr 1
  refine prop_to_field_indicator_iff ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev weighted_labeling_data : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → holomorphic_function t)

variable (Z₀ W₀) in
abbrev product_finite_type : Type := (Z₀ × W₀) × (Z₀ → character_to_measure_map t) × conclusion_hypotheses t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → character_to_measure_map t) (x : product_finite_type Z₀ W₀ t) : ℚ :=
  is_unit_of_is_unit_submodule (q.isLeft → x.1.2 = w) * is_unit_of_is_unit_submodule (hz → x.1.1 = ι₀) * curry_at_pair t a q ι₀ k x.2.1 x.2.2

def pointwise_weight (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, weighted_labeling_data Z₀ W₀ X X₀ t → sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p → ℚ
  | .inl v, h, x => is_unit_of_is_unit_submodule (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (Q_to_B D q)) (fun ι => extract_state t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def tensor_eval (T : smooth_nonvanishing_theta_structure B Z W V X) (l : B → t.bounded_mv_polynomial_norm) : (∀ v, X v) → ℚ :=
  T.disjunction_bound_unification (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : smooth_nonvanishing_theta_structure B Z W V X) (T₀ : smooth_nonvanishing_theta_structure B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : weighted_labeling_data Z₀ W₀ X X₀ t) : ℚ :=
  is_unit_of_is_unit_submodule (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    tensor_eval t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def global_sum (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p) → ℚ :=
  has_transition (wt t T T₀ s) (pointwise_weight t (representable H) (in_hit_set H) fun q z => z (Q_to_B D q))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
