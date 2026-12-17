module

public import Proofs.mesh_edge_interpolation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure data_structure_indexed_norm_entropy_fiber (D : mesh_data B) (Z W : Type) : Type 1 where
  bounded_mv_polynomial_norm : Type
  data_structure_height_bounds_and_theta_series_approximation : Type
  Dc : D.J → Type
  [h_fintype_good : Fintype bounded_mv_polynomial_norm]
  [h_decidable_eq_2 : DecidableEq bounded_mv_polynomial_norm]
  [good_structure_exists : Nonempty bounded_mv_polynomial_norm]
  [inst_fintype_height : Fintype data_structure_height_bounds_and_theta_series_approximation]
  [decidable_eq_inst : DecidableEq data_structure_height_bounds_and_theta_series_approximation]
  [h_nonempty_7 : Nonempty data_structure_height_bounds_and_theta_series_approximation]
  [dc_fintype : ∀ j, Fintype (Dc j)]
  [h_dc_nonempty : ∀ j, Nonempty (Dc j)]
  u : B → bounded_mv_polynomial_norm → Z → W
  θ : B → bounded_mv_polynomial_norm → Z → ℚ
  η : ∀ j, bounded_mv_polynomial_norm → Dc j → data_structure_height_bounds_and_theta_series_approximation → ℚ

attribute [instance] data_structure_indexed_norm_entropy_fiber.h_fintype_good data_structure_indexed_norm_entropy_fiber.h_decidable_eq_2 data_structure_indexed_norm_entropy_fiber.good_structure_exists data_structure_indexed_norm_entropy_fiber.inst_fintype_height data_structure_indexed_norm_entropy_fiber.decidable_eq_inst data_structure_indexed_norm_entropy_fiber.h_nonempty_7 data_structure_indexed_norm_entropy_fiber.dc_fintype
  data_structure_indexed_norm_entropy_fiber.h_dc_nonempty

namespace data_structure_indexed_norm_entropy_fiber
variable {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W)

def entropy_weight (b : B) : ℝ := Real.log (Fintype.card t.bounded_mv_polynomial_norm) * mean_width (D.node_image b) +
  Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation) * ∑ j with D.edge_node j = b, D.edge_length j

@[reducible] def combined_index_type_entropy_partition_weight : D.A ⊕ D.J ⊕ D.J → Type := sum_type_family (fun _ => t.bounded_mv_polynomial_norm) (sum_type_family t.Dc fun _ => t.data_structure_height_bounds_and_theta_series_approximation)

def conditional_sum_over_fiber (T : smooth_nonvanishing_theta_structure B Z W V X) (x : ∀ p, sum_type_family X t.combined_index_type_entropy_partition_weight p) : ℚ :=
  ∑ l : B → t.bounded_mv_polynomial_norm, if ∀ a, D.mesh_data_map a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.edge_node j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.disjunction_bound_unification (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def defect_quantity (i : D.C) : ℝ := Real.log (Fintype.card t.bounded_mv_polynomial_norm) * D.cell_weight i +
  ∑ j with D.index_map_2 j = i, D.edge_length j * (Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation) - Real.log (Fintype.card (t.Dc j)))

end data_structure_indexed_norm_entropy_fiber

def mesh_data.mesh_data_sum_elimination (D : mesh_data B) (y : V → grid_pair) : V ⊕ D.A ⊕ D.J ⊕ D.J → grid_pair :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.a1_2 j)) D.coeff_bounded_by_X_pow))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
