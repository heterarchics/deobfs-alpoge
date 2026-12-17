module
public import Proofs.hilbert_iancu_lattice_data
public import Proofs.pair_polynomial_construction
public import Proofs.hyperbolic_graph_cover

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

abbrev valuation_subring_structure (g : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 4 (8 * (8 * g - 8) + 2)}

abbrev fiber_dim_formula (g k : ℕ) : ℕ := (2 * k - 1) * (g - 1)

abbrev fiber_index_type (g : ℕ) : Type := Σ k : valuation_subring_structure g, Fin (fiber_dim_formula g k.1)

abbrev extended_fiber_index (g : ℕ) : Type := fiber_index_type g ⊕ Bool

structure graph_data_with_weight_condition : Type 1 where
  σ : hyperbolic_graph_data
  β : tower_data_linear_recurrence_and_polynomial_bounds σ
  basis : fiber_index_type σ.g → σ.poly_degree_bound_structure
  wt_basis_eq_index : ∀ i, σ.wt (basis i) = i.1.1

namespace graph_data_with_weight_condition

variable (s : graph_data_with_weight_condition)

abbrev extended_vertex_type : Type := s.σ.Γ ⊕ derivative_condition (Fin s.β.r)

abbrev degree_bound_extended_vertex_fiber_types : ℕ := s.σ.degree_param_map_ring_hom_group * s.β.d + 1

def vertex_projection : s.extended_vertex_type → s.σ.Γ := Sum.elim id fun _ => s.σ.base_point_of_sigma

def weight_map_extended_vertex_fiber_types : s.extended_vertex_type → ℕ := Sum.elim (fun _ => 1) fun _ => s.β.d

def fiber_to_nat : extended_fiber_index s.σ.g → ℕ := Sum.elim (fun i => i.1.1) fun _ => 0

end graph_data_with_weight_condition

structure coefficient_data (s : graph_data_with_weight_condition) (R : Type) [CommRing R] where
  core : s.σ.constraint_type_map_ring_hom_group → R
  branch : s.β.tower_index → R
  left : ∀ k : valuation_subring_structure s.σ.g, Fin (fiber_dim_formula s.σ.g k.1) → bounded_degree_index (k.1 * s.σ.degree_param_map_ring_hom_group ^ 2) → R
  U : R
  h_coefficient_2 : R
  q : R
  computable_inv_computable_function_closure_2 : R
  product_except_index : s.extended_vertex_type → R[X][Y]
  denom : s.extended_vertex_type → R[X]
  poly_coeff_map : s.extended_vertex_type → R[X]
  degree_bound_3 : s.extended_vertex_type → ℕ

namespace coefficient_data

variable {s : graph_data_with_weight_condition} {R S : Type} [CommRing R] [CommRing S] (b : coefficient_data s R)

def pair_data_map (f : R →+* S) : coefficient_data s S where
  core l := f (b.core l)
  branch l := f (b.branch l)
  left k a c := f (b.left k a c)
  U := f b.U
  h_coefficient_2 := f b.h_coefficient_2
  q := f b.q
  computable_inv_computable_function_closure_2 := f b.computable_inv_computable_function_closure_2
  product_except_index η := (b.product_except_index η).map (mapRingHom f)
  denom η := (b.denom η).map f
  poly_coeff_map η := (b.poly_coeff_map η).map f
  degree_bound_3 := b.degree_bound_3

abbrev eqn_poly (c : s.σ.Γ) : R[X][Y] := hyperbolic_graph_data.eqn_poly b.core c

abbrev index_zero_index_type_constructors_3 (c : s.σ.Γ) (t : s.σ.poly_degree_bound_structure) : R[X][Y] := hyperbolic_graph_data.index_zero_index_type_constructors_3 b.core c t

abbrev gen_element_of_index_schanuel_main_existence (i : Fin s.β.r) : R := tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map b.branch i

def ratio_def (q : gowers_sphere_energy_bounds (Fin s.β.r)) : R := (b.gen_element_of_index_schanuel_main_existence q.1 - b.gen_element_of_index_schanuel_main_existence q.2.1) * b.branch (.inverse q.2.2.1 q.2.2.2)

def branch_polynomial_map : s.extended_vertex_type → R[X] := Sum.elim (fun _ => X) fun _ => tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi b.branch

def sequence_term : s.extended_vertex_type → R := Sum.elim (fun _ => 0) fun v => b.gen_element_of_index_schanuel_main_existence v.1.2.1

def aux_diameter_fn : s.extended_vertex_type → R := Sum.elim (fun _ => 1) fun v => b.gen_element_of_index_schanuel_main_existence v.1.2.2 - b.gen_element_of_index_schanuel_main_existence v.1.2.1

def branch_inverse_value : s.extended_vertex_type → R := Sum.elim (fun _ => 1) fun v => b.branch (.inverse v.1.2.2 v.1.2.1)

def shifted_branch_polynomial (η : s.extended_vertex_type) : R[X] := C (b.branch_inverse_value η) * (b.branch_polynomial_map η - C (b.sequence_term η))

def auxiliary_polynomial_pair : s.extended_vertex_type → R[X][Y]
  | .inl c => derivative (b.eqn_poly c) ^ s.σ.degree_param_map_ring_hom_group
  | .inr v => C ((pair_polynomial_construction b.ratio_def v).comp (b.shifted_branch_polynomial (.inr v)))

def build_frame (sc : extended_fiber_index s.σ.g → R) (η : s.extended_vertex_type) : hilbert_iancu_data (extended_fiber_index s.σ.g) R where
  G := b.eqn_poly (s.vertex_projection η)
  π := b.branch_polynomial_map η
  b := b.sequence_term η
  ρ := b.aux_diameter_fn η
  ring_component := b.branch_inverse_value η
  D := b.denom η
  num c := C (C (sc c)) * match c with
    | .inl i => b.index_zero_index_type_constructors_3 (s.vertex_projection η) (s.basis i) * b.product_except_index η ^ i.1.1
    | .inr true => b.auxiliary_polynomial_pair η
    | .inr false => Y
  wt := s.fiber_to_nat

structure validity_conditions_ring_homomorphism_compatibility : Prop where
  core : hyperbolic_graph_data.Core b.core
  branch : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution b.branch b.core
  independent : ∀ k, hyperbolic_graph_data.modular_pairing_condition b.core (fun a => s.basis ⟨k, a⟩) (b.left k)
  h_inv_2 : b.U * b.h_coefficient_2 = 1
  q_mul_inv_eq_one : b.q * b.computable_inv_computable_function_closure_2 = 1
  nonzero : ∀ η, product_coeff_one (b.degree_bound_3 η) (b.poly_coeff_map η) (b.denom η)
  product_except_index : ∀ η, b.eqn_poly (s.vertex_projection η) ∣
    b.product_except_index η * (derivative (b.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * C (derivative (b.branch_polynomial_map η))) -
      C (C (b.aux_diameter_fn η)) * b.auxiliary_polynomial_pair η * C ((b.denom η).comp (b.shifted_branch_polynomial η))

end coefficient_data

structure covering_data_linear_recurrence_and_polynomial_bounds (s : graph_data_with_weight_condition) (φ : Type) where
  lines : φ → Set s.extended_vertex_type
  ε : φ → ℕ
  epsilon_upper_bound_one_over_hundred : ∀ f, ε f ≤ 1
  A : ℕ

structure table_data (s : graph_data_with_weight_condition) (φ : Type) (R : Type) [CommRing R] where
  scale : φ → extended_fiber_index s.σ.g → R
  table : φ → s.extended_vertex_type → hilbert_iancu_auxiliary_data (extended_fiber_index s.σ.g) s.degree_bound_extended_vertex_fiber_types R

namespace table_data

variable {s : graph_data_with_weight_condition} {φ R S : Type} [CommRing R] [CommRing S] (t : table_data s φ R)

def pair_data_map (f : R →+* S) : table_data s φ S where
  scale c i := f (t.scale c i)
  table c η := (t.table c η).pair_data_map f

def validity_conditions_ring_homomorphism_compatibility (c : covering_data_linear_recurrence_and_polynomial_bounds s φ) (b : coefficient_data s R) : Prop :=
  ∀ f, ∀ η ∈ c.lines f, (t.table f η).triple_lattice_condition (b.build_frame (t.scale f) η) s.σ.degree_param_map_ring_hom_group (s.weight_map_extended_vertex_fiber_types η)

def curry_at_pair (c : covering_data_linear_recurrence_and_polynomial_bounds s φ) (b : coefficient_data s R) (f : φ) : Set R :=
  insert (b.computable_inv_computable_function_closure_2 ^ c.ε f) (⋃ η ∈ c.lines f, (t.table f η).bad_prime_set)

end table_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
