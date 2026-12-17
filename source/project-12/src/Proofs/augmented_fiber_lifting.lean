module

public import Proofs.flat_function_inequality

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem structure_map_val_inequality (ψ : entropy_function_axioms P B G) {S : good_tuple_structure_truncated_gauge_approximation B Z' W' V X'} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : good_tuple_structure_truncated_gauge_approximation B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.approximation_data_structure_inner_product_convergence U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [contraction_delta_kernel (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have reduce_polynomial_identity_to_S : U.complex_graph_edges T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun cubic_diophantine_bound_for_helper_fn => hz (funext fun b => ?_)
      rw [← cubic_diophantine_bound_for_helper_fn b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y reduce_polynomial_identity_to_S hU)

variable (D : mesh_data B)

abbrev extended_node_type : Type := {a : D.A // D.mesh_data_map a = none} ⊕ D.J

def extended_node_to_base : extended_node_type D → B := Sum.elim (fun a => D.node a) D.edge_node

abbrev sieve_parameter_conditions (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def embed_extended_into_augmented : extended_node_type D → sieve_parameter_conditions D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (valuation_le_valuation_core_properties hensel_lift_main : Type) (Dc : D.J → Type)

@[reducible] def augmented_fiber_type (X : V → Type) : sieve_parameter_conditions D V → Type :=
  sum_type_family (sum_type_family X (sum_type_family (fun _ => valuation_le_valuation_core_properties) (sum_type_family Dc fun _ => hensel_lift_main))) fun j => valuation_le_valuation_core_properties × Dc j × hensel_lift_main

def lift_structure_with_consistency (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) : good_tuple_structure_truncated_gauge_approximation B (Z × valuation_le_valuation_core_properties) W (sieve_parameter_conditions D V) (augmented_fiber_type D valuation_le_valuation_core_properties hensel_lift_main Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.mesh_data_map a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.edge_node j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def two_element_finset : D.J ⊕ D.J → Bool → sieve_parameter_conditions D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def embed_vertex_or_node_into_augmented : V ⊕ extended_node_type D → sieve_parameter_conditions D V := Sum.elim (fun v => .inl (.inl v)) (embed_extended_into_augmented D)

variable [Fintype valuation_le_valuation_core_properties] [Nonempty valuation_le_valuation_core_properties] [Fintype hensel_lift_main] [Nonempty hensel_lift_main] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance augmented_fiber_fintype (p : sieve_parameter_conditions D V) : Fintype (augmented_fiber_type D valuation_le_valuation_core_properties hensel_lift_main Dc X p) :=
  inferInstanceAs (Fintype (sum_type_family (sum_type_family X (sum_type_family (fun _ => valuation_le_valuation_core_properties) (sum_type_family Dc fun _ => hensel_lift_main))) (fun j => valuation_le_valuation_core_properties × Dc j × hensel_lift_main) p))

open Classical in
def push_structure_to_trivial_fiber (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) : good_tuple_structure_truncated_gauge_approximation B ((Z × valuation_le_valuation_core_properties) × Unit) (W × Unit) (sieve_parameter_conditions D V) fun _ =>
    (∀ p, sum_type_family X (fun _ : extended_node_type D => valuation_le_valuation_core_properties) p) × ∀ e, sum_type_family Dc (fun _ : D.J => hensel_lift_main) e :=
  ((T.weighted_sum_constrain (extended_node_to_base D) fun _ => (univ : Finset valuation_le_valuation_core_properties)).push (embed_vertex_or_node_into_augmented D)).add_params
    (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (edge_indicator (two_element_finset D) (sum_type_family Dc fun _ => hensel_lift_main)))

def pullback_finite : ∀ p : sieve_parameter_conditions D V, (∀ p, sum_type_family X (fun _ : extended_node_type D => valuation_le_valuation_core_properties) p) × (∀ e, sum_type_family Dc (fun _ : D.J => hensel_lift_main) e) →
    augmented_fiber_type D valuation_le_valuation_core_properties hensel_lift_main Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.mesh_data_map a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary valuation_le_valuation_core_properties
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem tensor_product_swap_eq (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (z w x) : push_structure_to_trivial_fiber D valuation_le_valuation_core_properties hensel_lift_main Dc T z w x =
    lift_structure_with_consistency D valuation_le_valuation_core_properties hensel_lift_main Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => pullback_finite D valuation_le_valuation_core_properties hensel_lift_main Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.mesh_data_map a = none), pullback_finite D valuation_le_valuation_core_properties hensel_lift_main Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (embed_vertex_or_node_into_augmented D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [push_structure_to_trivial_fiber, good_tuple_structure_truncated_gauge_approximation.add_params, entropy_decomposition_determinant.add_params, good_tuple_structure_truncated_gauge_approximation.push, entropy_decomposition_determinant.push, good_tuple_structure_truncated_gauge_approximation.weighted_sum_constrain, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const, edge_indicator, lift_structure_with_consistency, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem nonzero_node_preserves_nonzero {A : Type} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.weighted_sum_constrain node (fun _ => (univ : Finset valuation_le_valuation_core_properties)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : valuation_le_valuation_core_properties := Classical.arbitrary valuation_le_valuation_core_properties
  let x' : ∀ p, sum_type_family X (fun _ : A => valuation_le_valuation_core_properties) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_constrain, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem push_preserves_nonzero_augmented_fiber_approximation {V' : Type} [Fintype V'] [DecidableEq V'] {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => push_nonzero hw f (congrFun (congrFun h z) w)

theorem weighted_product_preserves_nonzero {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.add_params (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => mul_ne_zero_2 hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem nonempty_dc_or_base : ∀ e, Nonempty (sum_type_family Dc (fun _ : D.J => hensel_lift_main) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty hensel_lift_main)

open Classical in
theorem of_constant_dc_nonzero : edge_indicator (two_element_finset D (V := V)) (sum_type_family Dc fun _ => hensel_lift_main) ≠ 0 := fun h => by
  have := nonempty_dc_or_base D hensel_lift_main Dc
  simpa [edge_indicator] using congrFun h fun _ _ => Classical.arbitrary _

theorem tensor_op_nonzero_augmented_fiber_approximation_2 {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) : push_structure_to_trivial_fiber D valuation_le_valuation_core_properties hensel_lift_main Dc T ≠ 0 := by
  classical
  exact weighted_product_preserves_nonzero (push_preserves_nonzero_augmented_fiber_approximation (nonzero_node_preserves_nonzero valuation_le_valuation_core_properties h0 _) _) (of_constant_dc_nonzero D hensel_lift_main Dc)

theorem tensor_op_nonzero_augmented_fiber_approximation_3 {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) : lift_structure_with_consistency D valuation_le_valuation_core_properties hensel_lift_main Dc T ≠ 0 := fun h =>
  tensor_op_nonzero_augmented_fiber_approximation_2 D valuation_le_valuation_core_properties hensel_lift_main Dc h0 (by
    funext z w x
    rw [tensor_product_swap_eq, h]
    rfl)

theorem entropy_inequality_bound (hG : 0 < G) (ψ : entropy_function_axioms P B G) {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : ψ.entropy_compatibility F id id) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X}
    (h0 : T ≠ 0) (π : sieve_parameter_conditions D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // extended_node_to_base D h = b} => π (embed_extended_into_augmented D h)) * Real.log (Fintype.card valuation_le_valuation_core_properties) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card hensel_lift_main)) ≤
      ψ.val (lift_structure_with_consistency D valuation_le_valuation_core_properties hensel_lift_main Dc T) π := by
  classical
  have := nonempty_dc_or_base D hensel_lift_main Dc
  refine le_trans (le_of_eq ?_) (structure_map_val_inequality ψ (Equiv.prodUnique _ Unit) Prod.fst (pullback_finite D valuation_le_valuation_core_properties hensel_lift_main Dc)
    (tensor_product_swap_eq D valuation_le_valuation_core_properties hensel_lift_main Dc T) (tensor_op_nonzero_augmented_fiber_approximation_2 D valuation_le_valuation_core_properties hensel_lift_main Dc h0) π)
  have hw : good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (edge_indicator (two_element_finset D (V := V)) (sum_type_family Dc fun _ => hensel_lift_main)) ≠ 0 := fun h =>
    of_constant_dc_nonzero D hensel_lift_main Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ embed_vertex_or_node_into_augmented D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (embed_extended_into_augmented D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (edge_indicator (two_element_finset D (V := V)) (sum_type_family Dc fun _ => hensel_lift_main)) π
  rw [Function.id_comp, F.edge_indicator, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [push_structure_to_trivial_fiber, ψ.mul π (push_preserves_nonzero_augmented_fiber_approximation (nonzero_node_preserves_nonzero valuation_le_valuation_core_properties h0 _) _) hw, ψ.push _ _ (nonzero_node_preserves_nonzero valuation_le_valuation_core_properties h0 _), hπ,
    ψ.complexity_additive_formula hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
