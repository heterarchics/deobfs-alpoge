module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry Topology

private lemma jacobian_space_instance (k : Type) [Field k] (V : V_structure k) :
    JacobsonSpace V.X :=
  LocallyOfFiniteType.jacobsonSpace V.toBase

theorem main_result_110 : closed_point_density := by
  intro k _ V x U hx
  have := jacobian_space_instance k V
  have hlc : IsLocallyClosed (closure ({x} : Set V.X) ∩ (U : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U, closure {x}, U.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x', ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hU⟩, hx'⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set V.X) ∩ (U : Set V.X))
    ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hlc
  exact ⟨x', hU, specializes_iff_mem_closure.mpr nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hx'⟩

end bounded_height_framework.V.extended_scheme_height_properties
