module

public import Proofs.mesh_edge_interpolation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure data_structure_indexed_norm_entropy_fiber (D : mesh_data B) (Z W : Type) : Type 1 where
  valuation_le_valuation_core_properties : Type
  hensel_lift_main : Type
  Dc : D.J → Type
  [h_fintype_good : Fintype valuation_le_valuation_core_properties]
  [h_decidable_eq_2 : DecidableEq valuation_le_valuation_core_properties]
  [good_structure_exists : Nonempty valuation_le_valuation_core_properties]
  [inst_fintype_height : Fintype hensel_lift_main]
  [decidable_eq_inst : DecidableEq hensel_lift_main]
  [h_nonempty_2 : Nonempty hensel_lift_main]
  [dc_fintype : ∀ j, Fintype (Dc j)]
  [h_dc_nonempty : ∀ j, Nonempty (Dc j)]
  u : B → valuation_le_valuation_core_properties → Z → W
  θ : B → valuation_le_valuation_core_properties → Z → ℚ
  η : ∀ j, valuation_le_valuation_core_properties → Dc j → hensel_lift_main → ℚ

attribute [instance] data_structure_indexed_norm_entropy_fiber.h_fintype_good data_structure_indexed_norm_entropy_fiber.h_decidable_eq_2 data_structure_indexed_norm_entropy_fiber.good_structure_exists data_structure_indexed_norm_entropy_fiber.inst_fintype_height data_structure_indexed_norm_entropy_fiber.decidable_eq_inst data_structure_indexed_norm_entropy_fiber.h_nonempty_2 data_structure_indexed_norm_entropy_fiber.dc_fintype
  data_structure_indexed_norm_entropy_fiber.h_dc_nonempty

namespace data_structure_indexed_norm_entropy_fiber
variable {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W)

def entropy_weight (b : B) : ℝ := Real.log (Fintype.card t.valuation_le_valuation_core_properties) * mean_width (D.node_image b) +
  Real.log (Fintype.card t.hensel_lift_main) * ∑ j with D.edge_node j = b, D.edge_length j

@[reducible] def combined_index_type_entropy_partition_weight : D.A ⊕ D.J ⊕ D.J → Type := sum_type_family (fun _ => t.valuation_le_valuation_core_properties) (sum_type_family t.Dc fun _ => t.hensel_lift_main)

def conditional_sum_over_fiber (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (x : ∀ p, sum_type_family X t.combined_index_type_entropy_partition_weight p) : ℚ :=
  ∑ l : B → t.valuation_le_valuation_core_properties, if ∀ a, D.mesh_data_map a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.edge_node j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.padic_elliptic_curve_setoid (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def defect_quantity (i : D.C) : ℝ := Real.log (Fintype.card t.valuation_le_valuation_core_properties) * D.cell_weight i +
  ∑ j with D.index_map_2 j = i, D.edge_length j * (Real.log (Fintype.card t.hensel_lift_main) - Real.log (Fintype.card (t.Dc j)))

end data_structure_indexed_norm_entropy_fiber

def mesh_data.mesh_data_sum_elimination (D : mesh_data B) (y : V → euclidean_plane) : V ⊕ D.A ⊕ D.J ⊕ D.J → euclidean_plane :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.a1_2 j)) D.single_element_monomial))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
