module

public import Proofs.mesh_data_edge_structure

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure data_structure_indexed_norm_entropy_fiber (D : mesh_data B) (Z W : Type) : Type 1 where
  good_structure_bundle : Type
  data_structure_height_bounds_and_theta_series_approximation : Type
  Dc : D.J → Type
  [h_fintype_good : Fintype good_structure_bundle]
  [h_decidable_eq_2 : DecidableEq good_structure_bundle]
  [good_structure_exists : Nonempty good_structure_bundle]
  [inst_fintype_height : Fintype data_structure_height_bounds_and_theta_series_approximation]
  [decidable_eq_inst : DecidableEq data_structure_height_bounds_and_theta_series_approximation]
  [h_nonempty_6 : Nonempty data_structure_height_bounds_and_theta_series_approximation]
  [dc_fintype : ∀ j, Fintype (Dc j)]
  [h_dc_nonempty : ∀ j, Nonempty (Dc j)]
  u : B → good_structure_bundle → Z → W
  θ : B → good_structure_bundle → Z → ℚ
  η : ∀ j, good_structure_bundle → Dc j → data_structure_height_bounds_and_theta_series_approximation → ℚ

attribute [instance] data_structure_indexed_norm_entropy_fiber.h_fintype_good data_structure_indexed_norm_entropy_fiber.h_decidable_eq_2 data_structure_indexed_norm_entropy_fiber.good_structure_exists data_structure_indexed_norm_entropy_fiber.inst_fintype_height data_structure_indexed_norm_entropy_fiber.decidable_eq_inst data_structure_indexed_norm_entropy_fiber.h_nonempty_6 data_structure_indexed_norm_entropy_fiber.dc_fintype
  data_structure_indexed_norm_entropy_fiber.h_dc_nonempty

namespace data_structure_indexed_norm_entropy_fiber
variable {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W)

def entropy_weight (b : B) : ℝ := Real.log (Fintype.card t.good_structure_bundle) * mean_width (D.node_image b) +
  Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation) * ∑ j with D.edge_node j = b, D.level_bound j

@[reducible] def combined_index_type_entropy_partition_weight : D.A ⊕ D.J ⊕ D.J → Type := sum_type_family (fun _ => t.good_structure_bundle) (sum_type_family t.Dc fun _ => t.data_structure_height_bounds_and_theta_series_approximation)

def marginalize_to_index (T : compatible_family_truncated_gauge_approximation B Z W V X) (x : ∀ p, sum_type_family X t.combined_index_type_entropy_partition_weight p) : ℚ :=
  ∑ l : B → t.good_structure_bundle, if ∀ a, D.mesh_data_map a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.edge_node j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.loc_product_form_transfer (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def defect_term_definition (i : D.C) : ℝ := Real.log (Fintype.card t.good_structure_bundle) * D.cell_weight i +
  ∑ j with D.index_map_3 j = i, D.level_bound j * (Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation) - Real.log (Fintype.card (t.Dc j)))

end data_structure_indexed_norm_entropy_fiber

def mesh_data.mesh_data_sum_elimination (D : mesh_data B) (y : V → grid_pair) : V ⊕ D.A ⊕ D.J ⊕ D.J → grid_pair :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.a1_2 j)) D.single_element_monomial))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
