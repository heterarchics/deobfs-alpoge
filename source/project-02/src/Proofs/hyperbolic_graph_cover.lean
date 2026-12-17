module
public import Proofs.bivariate_wronskian_recurrence
public import Proofs.bivariate_poly_eval

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

structure hyperbolic_graph_data : Type 1 where
  g : ℕ
  two_le : 2 ≤ g
  Γ : Type
  [term_clhxoh : Fintype Γ]
  base : Fin 2 → Γ
  poly_degree_bound_structure : Type
  [h_weight_5 : Fintype poly_degree_bound_structure]
  wt : poly_degree_bound_structure → ℕ
  weight_function_positive_frame_weight_bounds_and_trilinear_estimates : ∀ s, 0 < wt s
  s : Γ → Fin 3 → poly_degree_bound_structure
  weight_eq_four : ∀ c j, wt (s c j) = 4
  inf : Fin 2 → poly_degree_bound_structure
  wt_inf_eq : ∀ j, wt (inf j) = 40

attribute [instance] hyperbolic_graph_data.term_clhxoh hyperbolic_graph_data.h_weight_5

namespace hyperbolic_graph_data

variable (σ : hyperbolic_graph_data)

def degree_param_map_ring_hom_group : ℕ := 8 * σ.g - 8

abbrev base_point_of_sigma : σ.Γ := σ.base 0

section factorization_exists

variable {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y])

def transition_poly (c : σ.Γ) (d : ℕ) (q : R[X][Y]) : R[X][Y] :=
  poly_homogeneous_eval d q (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))

def aux_poly (c : σ.Γ) : R[X][Y] :=
  σ.transition_poly N c (σ.degree_param_map_ring_hom_group - 1) (derivative (G c))

def cover_poly (c : σ.Γ) : R[X][Y] :=
  ternary_op (G σ.base_point_of_sigma) (N (σ.s c 0)) (N (σ.s c 1))

def auxiliary_structure_neighborhood_homogeneous_units (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) : Prop :=
  G σ.base_point_of_sigma ∣ u * (N (σ.s c 0) ^ (σ.degree_param_map_ring_hom_group + 2) * σ.aux_poly G N c ^ σ.degree_param_map_ring_hom_group) ^ k -
    σ.transition_poly N c (k * σ.degree_param_map_ring_hom_group ^ 2) u' *
      (σ.cover_poly G N c * derivative (G σ.base_point_of_sigma) ^ (σ.degree_param_map_ring_hom_group - 1)) ^ k

def inf_condition : Prop :=
  G σ.base_point_of_sigma ∣ N (σ.s (σ.base 1) 0) ^ 19 - (N (σ.inf 0) * N (σ.s σ.base_point_of_sigma 0) ^ 9 +
    N (σ.inf 1) * (N (σ.s σ.base_point_of_sigma 0) ^ 8 * derivative (G σ.base_point_of_sigma) ^ (4 * σ.degree_param_map_ring_hom_group)))

end factorization_exists

inductive constraint_type_map_ring_hom_group : Type
  | eqn (c : σ.Γ) (q : bounded_degree_index σ.degree_param_map_ring_hom_group)
  | num (c : σ.Γ) (s : σ.poly_degree_bound_structure) (q : bounded_degree_index (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2))
  | unit (c : σ.Γ) (q : bounded_degree_index (σ.degree_param_map_ring_hom_group + 8))
  | cover (b : Fin 2) (j : Fin 3) (b' : Fin 2) (q : bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1))
  | irred (c : σ.Γ) (a : Fin (σ.degree_param_map_ring_hom_group + 1) × Fin (σ.degree_param_map_ring_hom_group - 1)) (q : bounded_degree_index (4 * σ.degree_param_map_ring_hom_group))
  | nonzero (c : σ.Γ) (q : bounded_degree_index (4 * σ.degree_param_map_ring_hom_group ^ 3))

instance : Finite σ.constraint_type_map_ring_hom_group := by
  have : ∀ d, Finite (bounded_degree_index d) := fun _ => inferInstance
  have : Finite σ.Γ := inferInstance
  have : Finite σ.poly_degree_bound_structure := inferInstance
  have : ∀ n, Finite (Fin n) := inferInstance
  refine @Finite.of_equiv _ _ ?_ (proxy_equiv% σ.constraint_type_map_ring_hom_group)
  infer_instance

variable {σ} {R : Type} [CommRing R] (x : σ.constraint_type_map_ring_hom_group → R)

def eqn_poly (c : σ.Γ) : R[X][Y] := variable_renaming_is_polynomial fun q => x (.eqn c q)

def index_zero_index_type_constructors_3 (c : σ.Γ) (s : σ.poly_degree_bound_structure) : R[X][Y] := sum_monomial_from_coefficients fun q => x (.num c s q)

abbrev num_poly_base (s : σ.poly_degree_bound_structure) : R[X][Y] := index_zero_index_type_constructors_3 x σ.base_point_of_sigma s

abbrev eqn_poly_base : R[X][Y] := eqn_poly x σ.base_point_of_sigma

def unit_poly_map_ring_hom_group (c : σ.Γ) : R[X][Y] := sum_monomial_from_coefficients fun q => x (.unit c q)

def cover_poly_from_constraint (b : Fin 2) (j : Fin 3) (b' : Fin 2) : R[X][Y] := sum_monomial_from_coefficients fun q => x (.cover b j b' q)

structure Core : Prop where
  irred : ∀ c, dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a q => x (.irred c a q)) fun a =>
    ternary_op (eqn_poly x c) (derivative (eqn_poly x c)) (specific_monomial_is_polynomial R σ.degree_param_map_ring_hom_group a) %ₘ eqn_poly x c
  unit : ∀ c, eqn_poly x c ∣
    index_zero_index_type_constructors_3 x c (σ.s c 0) * unit_poly_map_ring_hom_group x c - derivative (eqn_poly x c) ^ (4 * σ.degree_param_map_ring_hom_group + 1)
  nonzero : ∀ c, dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun (_ : Unit) q => x (.nonzero c q)) fun _ =>
    (num_poly_base x (σ.s c 0) * σ.aux_poly (eqn_poly x) (num_poly_base x) c) %ₘ eqn_poly_base x
  mapped_w_divisibility : eqn_poly_base x ∣ num_poly_base x (σ.s σ.base_point_of_sigma 1) - C X * num_poly_base x (σ.s σ.base_point_of_sigma 0)
  scale_by_five_modulus : eqn_poly_base x ∣ num_poly_base x (σ.s σ.base_point_of_sigma 2) - Y * num_poly_base x (σ.s σ.base_point_of_sigma 0)
  eqn : ∀ c, eqn_poly_base x ∣ σ.transition_poly (num_poly_base x) c σ.degree_param_map_ring_hom_group (eqn_poly x c)
  transition : ∀ c s, σ.auxiliary_structure_neighborhood_homogeneous_units (eqn_poly x) (num_poly_base x) c (σ.wt s) (num_poly_base x s) (index_zero_index_type_constructors_3 x c s)
  cover : ∀ b j, eqn_poly_base x ∣ num_poly_base x (σ.s (σ.base b) j) ^ (4 * σ.degree_param_map_ring_hom_group + 1) -
    ∑ b', σ.transition_poly (num_poly_base x) (σ.base b') (3 * σ.degree_param_map_ring_hom_group + 1) (cover_poly_from_constraint x b j b') *
      (num_poly_base x (σ.s (σ.base b') 0) * σ.aux_poly (eqn_poly x) (num_poly_base x) (σ.base b'))
  inf : σ.inf_condition (eqn_poly x) (num_poly_base x)

def modular_pairing_condition {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.poly_degree_bound_structure) (L : α → bounded_degree_index d → R) : Prop :=
  dual_basis_condition_linear_recurrence_and_polynomial_bounds L fun a => num_poly_base x (f a) %ₘ eqn_poly_base x

end hyperbolic_graph_data

structure tower_data_linear_recurrence_and_polynomial_bounds (σ : hyperbolic_graph_data) : Type where
  r : ℕ
  d : ℕ
  d_pos : 0 < d
  m : ℕ
  M : ℕ
  eta : σ.poly_degree_bound_structure
  wt_eta_eq : σ.wt eta + 1 = 4 * m
  top : Fin r → Fin (σ.degree_param_map_ring_hom_group * d) → σ.poly_degree_bound_structure
  bot : Fin r → Fin (σ.degree_param_map_ring_hom_group * d) → σ.poly_degree_bound_structure
  weight_zero_below_threshold : ∀ i e, σ.wt (bot i e) = σ.wt (top i e) + (e.val + 1) * σ.wt eta
  poly_degree_bound_4 : Fin r → σ.poly_degree_bound_structure
  weight_eq_four_m : ∀ i, σ.wt (poly_degree_bound_4 i) = 4 * M
  poly_degree_bound_2 : Fin r → Fin (σ.degree_param_map_ring_hom_group * d) → σ.poly_degree_bound_structure
  weight_sum_eq : ∀ i e, σ.wt (poly_degree_bound_2 i e) + σ.wt (top i e) + σ.wt (bot i e) = 4 * M

namespace tower_data_linear_recurrence_and_polynomial_bounds

variable {σ : hyperbolic_graph_data} (β : tower_data_linear_recurrence_and_polynomial_bounds σ)

inductive tower_index : Type
  | coeff (j : Fin β.d)
  | value (i : Fin β.r)
  | inverse (i j : Fin β.r)

instance : Finite β.tower_index := Finite.of_equiv _ (proxy_equiv% β.tower_index)

variable {R : Type} [CommRing R]

structure tower_divisibility_conditions (G : R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) (π : R[X]) (a : Fin β.r → R) : Prop where
  eta : G ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.base_point_of_sigma 0) ^ β.m -
    N β.eta * (C (derivative π) * derivative G ^ σ.degree_param_map_ring_hom_group)
  factor : ∀ i e, G ∣ C (π - C (a i)) * N (β.bot i e) - N (β.top i e) * N β.eta ^ (e.val + 1)
  bezout_identity_polynomial : ∀ i, G ∣ N (σ.s σ.base_point_of_sigma 0) ^ β.M -
    (C (π - C (a i)) * N (β.poly_degree_bound_4 i) + ∑ e, N (β.poly_degree_bound_2 i e) * (N (β.top i e) * N (β.bot i e)))

variable {β} (y : β.tower_index → R)

def tower_polynomial_pi : R[X] := X ^ β.d + ∑ j : Fin β.d, monomial j.val (y (.coeff j))

def tower_value_map (i : Fin β.r) : R := y (.value i)

structure tower_solution (x : σ.constraint_type_map_ring_hom_group → R) : Prop where
  identities : β.tower_divisibility_conditions (hyperbolic_graph_data.eqn_poly_base x) (hyperbolic_graph_data.num_poly_base x) (tower_polynomial_pi y) (tower_value_map y)
  inverse : ∀ i j, i ≠ j → (tower_value_map y i - tower_value_map y j) * y (.inverse i j) = 1

end tower_data_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
