module

public import Proofs.minkowski_frobenius_defs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller

inductive boolean_formula (α : Type)
  | atom (a : α)
  | sup (x y : boolean_formula α)
  | inf (x y : boolean_formula α)

namespace boolean_formula
variable {α β γ : Type}
instance : Max (boolean_formula α) := ⟨sup⟩
instance : Min (boolean_formula α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : boolean_formula α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def bind_2 (f : α → boolean_formula β) : boolean_formula α → boolean_formula β
  | atom a => f a
  | sup x y => sup (x.bind_2 f) (y.bind_2 f)
  | inf x y => inf (x.bind_2 f) (y.bind_2 f)
def map (f : α → β) (x : boolean_formula α) : boolean_formula β := x.bind_2 fun a => atom (f a)
def holds_free_lattice_evaluation (q : α → Prop) : boolean_formula α → Prop
  | atom a => q a
  | sup x y => x.holds_free_lattice_evaluation q ∧ y.holds_free_lattice_evaluation q
  | inf x y => x.holds_free_lattice_evaluation q ∧ y.holds_free_lattice_evaluation q
def supList (x₀ : boolean_formula α) (l : List (boolean_formula α)) : boolean_formula α := l.foldr sup x₀
def infList (x₀ : boolean_formula α) (l : List (boolean_formula α)) : boolean_formula α := l.foldr inf x₀

section section_name
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem eval_atom (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_sup (x y : boolean_formula α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_inf (x y : boolean_formula α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem holds_atom (q : α → Prop) (a : α) : (atom a).holds_free_lattice_evaluation q ↔ q a := Iff.rfl
@[simp] theorem bind_atom (g : α → boolean_formula β) (a : α) : (atom a).bind_2 g = g a := rfl
@[simp] theorem bind_sup (g : α → boolean_formula β) (x y : boolean_formula α) : (x ⊔ y).bind_2 g = x.bind_2 g ⊔ y.bind_2 g := rfl
@[simp] theorem bind_inf (g : α → boolean_formula β) (x y : boolean_formula α) : (x ⊓ y).bind_2 g = x.bind_2 g ⊓ y.bind_2 g := rfl
theorem eval_bind_eval (h : β → L) (g : α → boolean_formula β) (x : boolean_formula α) :
    (x.bind_2 g).eval h = x.eval fun a => (g a).eval h := by
  induction x <;> simp [bind_2, eval, *]
theorem divisibility_map_eval_commutes (h : β → L) (g : α → β) (x : boolean_formula α) : (x.map g).eval h = x.eval (h ∘ g) :=
  eval_bind_eval h (fun a => atom (g a)) x
theorem bind_bind_assoc (g : α → boolean_formula β) (h : β → boolean_formula γ) (x : boolean_formula α) :
    (x.bind_2 g).bind_2 h = x.bind_2 fun a => (g a).bind_2 h := by
  induction x <;> simp [bind_2, *]
theorem holds_free_lattice_evaluation.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : boolean_formula α} (hx : x.holds_free_lattice_evaluation q) : x.holds_free_lattice_evaluation q' := by
  induction x <;> simp_all [holds_free_lattice_evaluation]
theorem holds_free_lattice_evaluation.bind_2 {q : α → Prop} {q' : β → Prop} {g : α → boolean_formula β} (h : ∀ a, q a → (g a).holds_free_lattice_evaluation q')
    {x : boolean_formula α}
    (hx : x.holds_free_lattice_evaluation q) : (x.bind_2 g).holds_free_lattice_evaluation q' := by
  induction x <;> simp_all [holds_free_lattice_evaluation, boolean_formula.bind_2]
theorem holds_free_lattice_evaluation.eval2_mv_poly_in_S {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : boolean_formula α}
    (hx : x.holds_free_lattice_evaluation fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom => exact hx
  | sup _ _ i j => exact hs _ (i hx.1) _ (j hx.2)
  | inf _ _ i j => exact hi _ (i hx.1) _ (j hx.2)
theorem list_operation_preserves_predicate (q : α → Prop) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (supList x₀ l).holds_free_lattice_evaluation q ↔ x₀.holds_free_lattice_evaluation q ∧ ∀ x ∈ l, x.holds_free_lattice_evaluation q := by
  induction l <;> simp_all [supList, holds_free_lattice_evaluation, and_left_comm]
theorem append_predicate_iff (q : α → Prop) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (infList x₀ l).holds_free_lattice_evaluation q ↔ x₀.holds_free_lattice_evaluation q ∧ ∀ x ∈ l, x.holds_free_lattice_evaluation q := by
  induction l <;> simp_all [infList, holds_free_lattice_evaluation, and_left_comm]
theorem cons_eval_le_iff_free_lattice_evaluation_3 {x₀ : boolean_formula α} {l : List (boolean_formula α)} {b : L} :
    (supList x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l <;> simp_all [supList, eval, and_left_comm]
theorem append_eval_ge_iff {x₀ : boolean_formula α} {l : List (boolean_formula α)} {b : L} :
    b ≤ (infList x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l <;> simp_all [infList, eval, and_left_comm]
theorem cons_map_commute (g : α → boolean_formula β) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (supList x₀ l).bind_2 g = supList (x₀.bind_2 g) (l.map (bind_2 g)) := by
  induction l <;> simp_all [supList, bind_2]
theorem append_map_commute (g : α → boolean_formula β) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (infList x₀ l).bind_2 g = infList (x₀.bind_2 g) (l.map (bind_2 g)) := by
  induction l <;> simp_all [infList, bind_2]
end section_name
end boolean_formula

abbrev triplet_structure (A : Type) := Fin 7 → A
abbrev partition_block (n : ℕ) := Option (Fin 6 × Fin n)
def partition_block.b_matrix_equality_from_gamma {n : ℕ} : partition_block n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def partition_block.snd_2 {n : ℕ} : partition_block n → ℕ
  | none => 0
  | some q => q.2
abbrev seminorm_structure (n : ℕ) := partition_block n × Bool
abbrev p_adic_condition (n : ℕ) := seminorm_structure n × Fin n → ℝ≥0

def apply_group_element_at_index {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : triplet_structure A) (E : seminorm_structure n → M) : seminorm_structure n → M
  | (β, false) => E (β, false) + y β.b_matrix_equality_from_gamma • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : partition_block n → ℝ≥0) : p_adic_condition n := fun q =>
  if (q.2 : ℕ) = q.1.1.snd_2 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def count_in_set (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : partition_block n => β.b_matrix_equality_from_gamma ∈ T).card

structure step_data_transference_main (V : Type) (n : ℕ) where
  y : V
  s : partition_block n → ℝ≥0
  t : partition_block n → ℝ≥0
  β : ℝ
def step_data_transference_main.map {V V' : Type} {n : ℕ} (f : V → V') (x : step_data_transference_main V n) : step_data_transference_main V' n := ⟨f x.y, x.s, x.t, x.β⟩
def step_data_transference_main.transcendence_setup_transcendence_approximation_main {V : Type} {n : ℕ} (x : step_data_transference_main V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def step_construction {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} (ζ : measure_minkowski_constructions.greedy_basis_inductive W n)
    (E : seminorm_structure n → measure_minkowski_constructions.saturation_set → ZMod (p ^ n)) (σ : ℝ) (x : step_data_transference_main (triplet_structure (ZMod (p ^ n))) n) :
    W.M.Sub Unit :=
  (ζ (apply_group_element_at_index x.y E) (wt x.s x.t)).step (x.β * σ)

inductive move_type (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def move_type.map {V V' : Type} (f : V → V') : move_type V → move_type V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def move_type.base_change_data {V : Type} : move_type V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure sieve_parameter_context where
  A : ℝ
  ε : ℝ
  cartan_matrix_positive_definite : 0 < A
  ε_pos : 0 < ε

namespace sieve_parameter_context
variable (s : sieve_parameter_context) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem ratio_pos_x : 0 < s.N := div_pos s.ε_pos s.cartan_matrix_positive_definite
def atom_2 (β : partition_block n) (α : ℝ) : step_data_transference_main V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def predicate_monotone_in_radius_v2 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : step_data_transference_main V n := ⟨0, 0, fun β => ω β.b_matrix_equality_from_gamma, γ * s.N⟩
def Z_satisfies_relation (z : V) (T : Finset (Fin 7)) (θ : ℝ) : step_data_transference_main V n :=
  ⟨z, fun β => if β.b_matrix_equality_from_gamma ∈ T then 1 else 0, 0, count_in_set n T * s.A - θ * s.N⟩
def M : boolean_formula (step_data_transference_main V n) :=
  .infList (.atom (atom_2 n none s.A)) ((Finset.univ : Finset (partition_block n)).toList.map fun β =>
    .atom (atom_2 n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def main_hypotheses_bundle_automorphic_transfer_framework_2 : boolean_formula (step_data_transference_main V n) :=
  s.M n ⊓ .supList (.atom (s.predicate_monotone_in_radius_v2 n 1 1)) ((Finset.univ : Finset (partition_block n)).toList.map fun β =>
    .atom (atom_2 n β (s.A + s.ε * s.N)))
def S : move_type V → boolean_formula (step_data_transference_main V n)
  | .t z T θ => (s.M n ⊓ .atom (s.Z_satisfies_relation n z T θ)) ⊔ s.main_hypotheses_bundle_automorphic_transfer_framework_2 n
  | .c ω γ => (s.M n ⊓ .atom (s.predicate_monotone_in_radius_v2 n ω γ)) ⊔ s.main_hypotheses_bundle_automorphic_transfer_framework_2 n
end sieve_parameter_context

end entropy_decomposition_determinant.module_map_teichmuller
