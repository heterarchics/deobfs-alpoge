module

public import Proofs.flat_height_transform

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] {G : ℝ}

theorem tensor_val_monotone_under_embedding (ψ : entropy_function_axioms P B G) {S : approximation_data_field_sieve_construction B Z' W' V X'} {T : approximation_data_field_sieve_construction B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v))
    (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : approximation_data_field_sieve_construction B Z' W' V X := fun z w x => T (fun b => e (z b)) (fun b => k (w b)) x
  have hU : U ≠ 0 := fun h0 => hS <| funext fun z => funext fun w => funext fun x =>
    (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) fun v => g v (x v))
  refine (ψ.res y ⟨fun v a b => if b = g v a then 1 else 0, fun z w x => ?_⟩ hS).trans
    (ψ.step y ⟨fun _ => e.symm, fun _ _ w => k w, fun _ _ _ => 1, fun z w x => ?_⟩ hU)
  · rw [h, indicator_matrix_entropy_decomposition_determinant_4 (fun _ _ => 1) g]
    simp [U]
  · rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · exact fun z' _ hz => if_neg fun h' => hz (funext fun b => e.symm_apply_eq.1 (h' b))
    · simp

variable (D : mesh_data B)

abbrev extended_node_type : Type := {a : D.A // D.mesh_data_map a = none} ⊕ D.J

def extended_node_to_base : extended_node_type D → B := Sum.elim (fun a => D.node a) D.edge_node

abbrev valid_params_probabilistic_independence_bounds (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def embed_extended_into_augmented : extended_node_type D → valid_params_probabilistic_independence_bounds D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (sum_type_with_bool_pair hensel_lift_main : Type) (Dc : D.J → Type)

@[reducible] def augmented_fiber_type (X : V → Type) : valid_params_probabilistic_independence_bounds D V → Type :=
  sum_type_family (sum_type_family X (sum_type_family (fun _ => sum_type_with_bool_pair) (sum_type_family Dc fun _ => hensel_lift_main))) fun j => sum_type_with_bool_pair × Dc j × hensel_lift_main

def tensor_decomposition_map (T : approximation_data_field_sieve_construction B Z W V X) : approximation_data_field_sieve_construction B (Z × sum_type_with_bool_pair) W (valid_params_probabilistic_independence_bounds D V) (augmented_fiber_type D sum_type_with_bool_pair hensel_lift_main Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.mesh_data_map a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.edge_node j)).2, x (.inl (.inr (.inr (.inl j)))),
        x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def two_element_finset : D.J ⊕ D.J → Bool → valid_params_probabilistic_independence_bounds D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def embed_vertex_or_node_into_augmented : V ⊕ extended_node_type D → valid_params_probabilistic_independence_bounds D V := Sum.elim (fun v => .inl (.inl v)) (embed_extended_into_augmented D)

variable [Fintype sum_type_with_bool_pair] [Nonempty sum_type_with_bool_pair] [Fintype hensel_lift_main] [Nonempty hensel_lift_main] [∀ j, Fintype (Dc j)]
  [∀ j, Nonempty (Dc j)]

instance fintype_composite_index (p : valid_params_probabilistic_independence_bounds D V) : Fintype (augmented_fiber_type D sum_type_with_bool_pair hensel_lift_main Dc X p) :=
  inferInstanceAs (Fintype (sum_type_family (sum_type_family X (sum_type_family (fun _ => sum_type_with_bool_pair) (sum_type_family Dc fun _ => hensel_lift_main)))
    (fun j => sum_type_with_bool_pair × Dc j × hensel_lift_main) p))

open Classical in
def push_structure_to_trivial_fiber (T : approximation_data_field_sieve_construction B Z W V X) : approximation_data_field_sieve_construction B ((Z × sum_type_with_bool_pair) × Unit) (W × Unit) (valid_params_probabilistic_independence_bounds D V) fun _ =>
    (∀ p, sum_type_family X (fun _ : extended_node_type D => sum_type_with_bool_pair) p) × ∀ e, sum_type_family Dc (fun _ : D.J => hensel_lift_main) e :=
  ((T.weighted_sum_constrain (extended_node_to_base D) fun _ => (univ : Finset sum_type_with_bool_pair)).push (embed_vertex_or_node_into_augmented D)).of_product
    (approximation_data_field_sieve_construction.weighted_sum_const B (edge_indicator (two_element_finset D) (sum_type_family Dc fun _ => hensel_lift_main)))

def map_down : ∀ p : valid_params_probabilistic_independence_bounds D V, (∀ p, sum_type_family X (fun _ : extended_node_type D => sum_type_with_bool_pair) p) ×
    (∀ e, sum_type_family Dc (fun _ : D.J => hensel_lift_main) e) → augmented_fiber_type D sum_type_with_bool_pair hensel_lift_main Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c =>
    if h : D.mesh_data_map a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary sum_type_with_bool_pair
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem tensor_decomposition_identity (T : approximation_data_field_sieve_construction B Z W V X) (z w x) : push_structure_to_trivial_fiber D sum_type_with_bool_pair hensel_lift_main Dc T z w x =
    tensor_decomposition_map D sum_type_with_bool_pair hensel_lift_main Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => map_down D sum_type_with_bool_pair hensel_lift_main Dc p (x p) := by
  classical
  simp only [push_structure_to_trivial_fiber, tensor_decomposition_map, approximation_data_field_sieve_construction.of_product, approximation_data_field_sieve_construction.push, approximation_data_field_sieve_construction.weighted_sum_constrain, approximation_data_field_sieve_construction.weighted_sum_const, entropy_decomposition_determinant.of_product, entropy_decomposition_determinant.push, edge_indicator,
    mem_univ, implies_true, true_and, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · have := h1 (.inl ⟨a, ha⟩)
    simp only [map_down, dif_pos ha]
    exact this
  · exact Prod.ext (h1 (.inr j)) (Prod.ext (h2 (.inl j)).symm (h2 (.inr j)))
  · rintro (⟨a, ha⟩ | j)
    · have := h1 a ha
      simp only [map_down, dif_pos ha] at this
      exact this
    · exact congrArg Prod.fst (h2 j)
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)

omit [Fintype B][DecidableEq B][Fintype Z][Fintype W][Fintype V][DecidableEq V][∀v,Fintype (X v)] in
theorem tensor_node_nonzero {A : Type} {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.weighted_sum_constrain node (fun _ => (univ : Finset sum_type_with_bool_pair)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  have m := Classical.arbitrary sum_type_with_bool_pair
  refine Function.ne_iff.2 ⟨fun b => (z b, m), Function.ne_iff.2 ⟨w, Function.ne_iff.2
    ⟨Sum.rec (motive := fun p => sum_type_family X (fun _ => sum_type_with_bool_pair) p) x fun _ => m, ?_⟩⟩⟩
  simp only [approximation_data_field_sieve_construction.weighted_sum_constrain]
  rw [if_pos ⟨fun _ => mem_univ _, fun _ => rfl⟩]
  exact hx

theorem tensor_push_nonzero {V' : Type} [Fintype V'] [DecidableEq V'] {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0)
    (f : V → V') : T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨z, Function.ne_iff.2 ⟨w, entropy_decomposition_determinant.push_nonzero_2 hw f⟩⟩

theorem dependent_type_nonempty : ∀ e, Nonempty (sum_type_family Dc (fun _ : D.J => hensel_lift_main) e) := by
  rintro (j | j)
  · exact inferInstanceAs (Nonempty (Dc j))
  · exact inferInstanceAs (Nonempty hensel_lift_main)

open Classical in
theorem tensor_product_nonzero_augmented_fiber_approximation : edge_indicator (two_element_finset D (V := V)) (sum_type_family Dc fun _ => hensel_lift_main) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ e => (dependent_type_nonempty D hensel_lift_main Dc e).some, by simp [edge_indicator]⟩

theorem tensor_decomposition_nonzero_augmented_fiber_approximation_2 {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0) : push_structure_to_trivial_fiber D sum_type_with_bool_pair hensel_lift_main Dc T ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ :=
    Function.ne_iff.1 (tensor_push_nonzero (tensor_node_nonzero sum_type_with_bool_pair h0 (extended_node_to_base D)) (embed_vertex_or_node_into_augmented D))
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨fun b => (z b, ()), Function.ne_iff.2
    ⟨fun b => (w b, ()), entropy_decomposition_determinant.mul_ne_zero_2 hw (tensor_product_nonzero_augmented_fiber_approximation D hensel_lift_main Dc)⟩⟩

theorem tensor_decomposition_nonzero_augmented_fiber_approximation_3 {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0) : tensor_decomposition_map D sum_type_with_bool_pair hensel_lift_main Dc T ≠ 0 := fun h =>
  tensor_decomposition_nonzero_augmented_fiber_approximation_2 D sum_type_with_bool_pair hensel_lift_main Dc h0 <| funext fun z => funext fun w => funext fun x =>
    (tensor_decomposition_identity D sum_type_with_bool_pair hensel_lift_main Dc T z w x).trans (congrFun (congrFun (congrFun h _) _) _)

theorem tensor_val_entropy_inequality (hG : 0 < G) (ψ : entropy_function_axioms P B G) {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : ψ.entropy_compatibility F id id)
    {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0) (π : valid_params_probabilistic_independence_bounds D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // extended_node_to_base D h = b} => π (embed_extended_into_augmented D h)) * Real.log (Fintype.card sum_type_with_bool_pair) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) *
          Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card hensel_lift_main)) ≤
      ψ.val (tensor_decomposition_map D sum_type_with_bool_pair hensel_lift_main Dc T) π := by
  classical
  haveI := dependent_type_nonempty D hensel_lift_main Dc
  have hL := tensor_node_nonzero sum_type_with_bool_pair h0 (extended_node_to_base D)
  have hW : approximation_data_field_sieve_construction.weighted_sum_const B (edge_indicator (two_element_finset D (V := V)) (sum_type_family Dc fun _ => hensel_lift_main)) ≠ 0 := fun h =>
    tensor_product_nonzero_augmented_fiber_approximation D hensel_lift_main Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ embed_vertex_or_node_into_augmented D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (embed_extended_into_augmented D h) :=
    funext fun p => by cases p <;> rfl
  have bounded_rational_projection_from_linear_map := hF (edge_indicator (two_element_finset D (V := V)) (sum_type_family Dc fun _ => hensel_lift_main)) π
  rw [Function.id_comp] at bounded_rational_projection_from_linear_map
  refine le_trans (le_of_eq ?_) (tensor_val_monotone_under_embedding ψ (Equiv.prodUnique (Z × sum_type_with_bool_pair) Unit) Prod.fst
    (map_down D sum_type_with_bool_pair hensel_lift_main Dc) (tensor_decomposition_identity D sum_type_with_bool_pair hensel_lift_main Dc T) (tensor_decomposition_nonzero_augmented_fiber_approximation_2 D sum_type_with_bool_pair hensel_lift_main Dc h0) π)
  rw [push_structure_to_trivial_fiber, ψ.mul π (tensor_push_nonzero hL _) hW, ψ.push _ π hL, hπ,
    ψ.complexity_additive_formula hG h0 _ _ _ (fun _ => (univ : Finset sum_type_with_bool_pair)) fun _ => univ_nonempty,
    bounded_rational_projection_from_linear_map, F.edge_indicator, Fintype.sum_sum_type, card_univ, sum_mul, sum_add_distrib]
  rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
