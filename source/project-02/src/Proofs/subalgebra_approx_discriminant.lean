import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem decomposition_with_remainder_in_ideal (cl : conjecture_bundle_reduced_basis_valuation) (product_gaussian_measure : subalgebra_genus_properties) {g k δ : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses)
    (A' : Subalgebra ℂ C.ring) (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k)
    (h_k_delta_bound_2 : 2 * (g + δ) ≤ k) (y : C.ring) :
    ∃ y' ∈ A', ∃ a : Fin k → ℂ, y.1 = y'.1 + ∑ j, a j • C.f j := by
  have hcomap : (A'.map C.ring.val).comap C.ring.val = A' := by
    ext z
    simp only [Subalgebra.mem_comap, Subalgebra.mem_map]
    exact ⟨fun ⟨w, hw, e⟩ => (Subtype.ext e : w = z) ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  have hle : A'.map C.ring.val ≤ C.ring := fun _ ⟨w, _, e⟩ => e ▸ w.2
  obtain ⟨_, ⟨y', hy', rfl⟩, hc⟩ :=
    ((product_gaussian_measure.2 _ g (product_gaussian_measure.1 g C hC)).2.2.1 _ hle δ (by rw [hcomap]; exact hδ)).2 y.1 y.2
  have hsum := (cl g ℂ C hC).2.1 (y - y').1 (y - y').2 (k - 1) fun n hn => hc n (by omega)
  refine ⟨y', hy', fun j => (y - y').1.coeff (-(j : ℤ)), ?_⟩
  rw [Nat.sub_add_cancel hk, Finset.sum_range] at hsum
  rw [← hsum, Subalgebra.coe_sub, add_sub_cancel]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
