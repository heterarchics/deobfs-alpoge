module

public import Proofs.entropy_functional_bounds
public import Proofs.schmidt_mean_width
public import Proofs.indexed_norm_tag_height

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)

structure flat_instance_indexed_norm_entropy_fiber : Type 1 where
  V : Type
  X : V → Type
  [fintype_v : Fintype V]
  [decidable_eq_val : DecidableEq V]
  [mul_fintype : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → grid_pair
  wt : ∀ v, X v → ℝ
  kronecker_delta_index : ℝ

attribute [instance] flat_instance_indexed_norm_entropy_fiber.fintype_v flat_instance_indexed_norm_entropy_fiber.decidable_eq_val flat_instance_indexed_norm_entropy_fiber.mul_fintype

def negate_second_coord (p : grid_pair) : grid_pair := !₂[p 0, -p 1]

namespace flat_instance_indexed_norm_entropy_fiber
def flat_energy (F : Flat) (a : flat_instance_indexed_norm_entropy_fiber) : ℝ := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 a.y).sup_valuation_ratio a.T a.wt + a.kronecker_delta_index
open Classical in
def ex (F : Flat) (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) : ℝ := if a.T = 0 then 0 else Real.exp (a.flat_energy F / G)
def step_integral (a : flat_instance_indexed_norm_entropy_fiber) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.kronecker_delta_index

def up (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) : flat_instance_indexed_norm_entropy_fiber := { a with kronecker_delta_index := a.kronecker_delta_index + c }
def flat_set_T (a : flat_instance_indexed_norm_entropy_fiber) (T : (∀ v, a.X v) → ℚ) : flat_instance_indexed_norm_entropy_fiber := { a with T := T }
def flat_set_fields (a : flat_instance_indexed_norm_entropy_fiber) (y : a.V → grid_pair) (wt : ∀ v, a.X v → ℝ) (kronecker_delta_index : ℝ) : flat_instance_indexed_norm_entropy_fiber := { a with y := y, wt := wt, kronecker_delta_index := kronecker_delta_index }
def loc_scale (a : flat_instance_indexed_norm_entropy_fiber) (t : ℝ) : flat_instance_indexed_norm_entropy_fiber := a.flat_set_fields (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.kronecker_delta_index)
def shift (a : flat_instance_indexed_norm_entropy_fiber) (c : grid_pair) : flat_instance_indexed_norm_entropy_fiber := a.flat_set_fields (fun v => a.y v + c) a.wt a.kronecker_delta_index
def swap_2 (a : flat_instance_indexed_norm_entropy_fiber) : flat_instance_indexed_norm_entropy_fiber := a.flat_set_fields (fun v => negate_second_coord (a.y v)) a.wt a.kronecker_delta_index

def mul (a b : flat_instance_indexed_norm_entropy_fiber) : flat_instance_indexed_norm_entropy_fiber where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  mul_fintype := Sum.rec a.mul_fintype b.mul_fintype
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  kronecker_delta_index := a.kronecker_delta_index + b.kronecker_delta_index

open Classical in
def mem_and_inv_mem_implies_reduction_nonzero {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → grid_pair) : flat_instance_indexed_norm_entropy_fiber where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  kronecker_delta_index := 0

open Classical in
def flat_glue_vertex (a : flat_instance_indexed_norm_entropy_fiber) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M) (q : Q → grid_pair) :
    flat_instance_indexed_norm_entropy_fiber where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  mul_fintype := Sum.rec a.mul_fintype fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  kronecker_delta_index := a.kronecker_delta_index

open Classical in
def conditional_sum_over_fiber {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ) (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def extend_by_choice (a : flat_instance_indexed_norm_entropy_fiber) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → flat_instance_indexed_norm_entropy_fiber) : flat_instance_indexed_norm_entropy_fiber where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  mul_fintype := Sum.rec a.mul_fintype fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    conditional_sum_over_fiber (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).kronecker_delta_index else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  kronecker_delta_index := a.kronecker_delta_index

open Classical in
def add_vertex_weight (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (g : a.X v₀ → ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  a.flat_set_fields a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.kronecker_delta_index
end flat_instance_indexed_norm_entropy_fiber

structure local_coupling (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → grid_pair) (y' : V' → grid_pair) : Type 1 where
  Z : Type
  [fin_equiv_zmod_modular_update_probability_3 : Fintype Z]
  place : Z → grid_pair
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) → A z x₁ x₁' = A z x₂ x₂'

attribute [instance] local_coupling.fin_equiv_zmod_modular_update_probability_3

def flat_instance_indexed_norm_entropy_fiber.matrix_reduction_relation (a b : flat_instance_indexed_norm_entropy_fiber) : Prop :=
  ∃ S : local_coupling ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.step_integral x ≤ b.step_integral x'

def flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure : flat_instance_indexed_norm_entropy_fiber → flat_instance_indexed_norm_entropy_fiber → Prop := Relation.ReflTransGen flat_instance_indexed_norm_entropy_fiber.matrix_reduction_relation

def flat_instance_indexed_norm_entropy_fiber.filtered_ring_structure_witt_verschiebung_filtration (a b : flat_instance_indexed_norm_entropy_fiber) : Prop :=
  ∃ (S : local_coupling (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i = if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.step_integral x ≤ b.step_integral x'

structure weighted_family (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [h_fintype_9 : Fintype L]
  [h_decidable_eq_7 : DecidableEq L]
  [mul_fintype : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → grid_pair
  wt : ∀ l, X l → ℝ
  kronecker_delta_index : ℝ

attribute [instance] weighted_family.h_fintype_9 weighted_family.h_decidable_eq_7 weighted_family.mul_fintype

namespace weighted_family
variable {A B : Type}
def nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz (e : weighted_family A) : ℝ := ⨆ l, ‖e.d l‖
def step_integral (e : weighted_family A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.kronecker_delta_index
def up (e : weighted_family A) (c : ℝ) : weighted_family A := { e with kronecker_delta_index := e.kronecker_delta_index + c }
def loc_scale (e : weighted_family A) (t : ℝ) : weighted_family A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, kronecker_delta_index := t * e.kronecker_delta_index }
def swap_2 (e : weighted_family A) : weighted_family A := { e with d := fun l => negate_second_coord (e.d l) }
def reindex_T (e : weighted_family A) (f : B → A) : weighted_family B := { e with T := fun b => e.T (f b) }

open Classical in
def delta_family (A : Type) [Fintype A] : weighted_family A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  kronecker_delta_index := 0

def mul (e : weighted_family A) (e' : weighted_family B) : weighted_family (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  mul_fintype := Sum.rec e.mul_fintype e'.mul_fintype
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  kronecker_delta_index := e.kronecker_delta_index + e'.kronecker_delta_index

open Classical in
def Sub_prod {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, weighted_family (A p)) : weighted_family (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  kronecker_delta_index := ∑ p, (e p).kronecker_delta_index

open Classical in
def main_existence_theorem_homogeneous_approximation_4 {ι : Type} [Fintype ι] (a : ι → weighted_family A) : weighted_family (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  mul_fintype := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).kronecker_delta_index) fun p o => o.elim 0 ((a p.1).wt p.2)
  kronecker_delta_index := 0

def matrix_reduction_relation (e e' : weighted_family A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : local_coupling ℚ e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.step_integral x ≤ e'.step_integral x'

def structure_dominance_transitive_closure : weighted_family A → weighted_family A → Prop := Relation.ReflTransGen matrix_reduction_relation
def Eqv (e e' : weighted_family A) : Prop := e.structure_dominance_transitive_closure e' ∧ e'.structure_dominance_transitive_closure e
def multivariate_polynomial_data_witt_vector_valuation_filtration_3 [Fintype A] (e : weighted_family A) : Prop := e.Eqv (delta_family A)
end weighted_family

def growth_estimate {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) : flat_instance_indexed_norm_entropy_fiber where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  mul_fintype := Sum.rec t.mul_fintype u.mul_fintype
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  kronecker_delta_index := t.kronecker_delta_index + u.kronecker_delta_index

open Classical in
def computable_pair_computable_function_closure_5_2 {A : Type} [Fintype A] (s : ℝ) (t u : weighted_family A) : flat_instance_indexed_norm_entropy_fiber :=
  (growth_estimate s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def onepoint_action {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A)
    (m : Matrix κ ι ℚ) : flat_instance_indexed_norm_entropy_fiber :=
  (growth_estimate s (weighted_family.main_existence_theorem_homogeneous_approximation_4 b) (weighted_family.main_existence_theorem_homogeneous_approximation_4 a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def weighted_family.modified_energy_functional (F : Flat) {A : Type} [Fintype A] (τ : weighted_family A) : ℝ := (computable_pair_computable_function_closure_5_2 0 τ (weighted_family.delta_family A)).flat_energy F

def asymptotic_convergence_condition (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, weighted_family (A σ)) (t : R → ∀ σ, weighted_family (A σ)) (r : finite_gen_and_algebraic_trivial C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (onepoint_action s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def vanishing_weight_condition {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, weighted_family (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) 𝒰 (𝓝 0)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
