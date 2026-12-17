module

public import Proofs.empty_module_3

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

def conditional_rational_weight_group_action_coloring_valuation {I : Type} [DecidableEq I] (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option V → X × I) : ℚ :=
  if c (z (some u)).1 = (z none).2 then T fun v => (z (some v)).1 else 0

variable {I J P : Type} [DecidableEq I] [DecidableEq J]

def row_op_closed_property (G : Type) [SMul G I] (T : (V → X) → ℚ) (u : V) (c : X → I) : Prop :=
  ∀ g : G, ∃ r : V → X → X,
    (∀ x : V → X, T (fun v => r v (x v)) = T x) ∧ ∀ a, c (r u a) = g • c a

def dist_sq_lower_bound_via_b (A : Finset I) (T : (V → X) → ℚ) (u : V) (c : X → I) (x : V → X) : ℚ :=
  if c (x u) ∈ A then T x else 0

abbrev option_elim_p_y (p : P) (y : V → P) : Option V → P := fun o => o.elim p y

abbrev double_option_elim_q_p_y (q p : P) (y : V → P) : Option (Option V) → P := option_elim_p_y q (option_elim_p_y p y)

def iterate_reduction (T : (V → X) → ℚ) (u : V) (c : X → I) (z : Option (Option V) → X × I) : ℚ :=
  if c (z (some (some u))).1 = (z (some none)).2 ∧ c (z (some (some u))).1 = (z none).2
    then T fun v => (z (some (some v))).1 else 0

def twisted_gl_map {G : Type} [SMul G I] (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option (Option V) → (X × I) × J) : ℚ :=
  if (∀ v, (z (some (some v))).2 = (z (some (some u))).2) ∧
      c (z (some (some u))).1.1 = (z (some none)).1.2 ∧
      w (z (some (some u))).2 • c (z (some (some u))).1.1 = (z none).1.2
    then T fun v => (z (some (some v))).1.1 else 0

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
