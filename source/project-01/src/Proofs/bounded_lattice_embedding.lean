import Mathlib

namespace lattice_embedding_norm_bounds

open RealInnerProductSpace

structure ring_module_structure (R V : Type) [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  embed : R →+ V
  action : R →+ V →ₗ[ℝ] V
  adjoint : R → R
  map_mul_2 : ∀ a b, embed (a * b) = action a (embed b)
  adjoint_inner : ∀ a u v, ⟪action a u, v⟫ = ⟪u, action (adjoint a) v⟫
  adjoint_property : ∀ a b x, ⟪embed (a * x), embed b⟫ = ⟪embed a, embed (b * adjoint x)⟫
  norm_bound_2 : ∀ a v, ‖action a v‖ ≤ ‖embed a‖ * ‖v‖
  integral : ∀ a b, ∃ z : ℤ, ⟪embed a, embed b⟫ = z
  injective : Function.Injective embed

def norm_bounded_below_lattice_embedding_norm_bounds_2 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] (ι : M →+ V) : Prop := ∀ m ≠ 0, 1 ≤ ‖ι m‖

structure bounded_independent_span_condition {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : M →+ V) (x : κ → M)
    (ρ : ℕ) : Prop where
  independent : LinearIndependent ℝ fun k => ι (x k)
  finite_rank_spanning_set : ∀ m, ι m ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  short : ∀ k, ‖ι (x k)‖ ≤ ρ

end lattice_embedding_norm_bounds
