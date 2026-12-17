import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem lattice_reduction_family_prop : family_prop := by
  intro cl g P hP S G C hC hc
  obtain ⟨p₀⟩ := hP
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  have hmem : ∀ (j : ℕ) (n : ℤ), (fun p => ((C p).f j).coeff n) ∈ S := fun j n => by
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using hc j (n + j)
  have degree_bound_eq_2 : ∀ p (j : ℕ), pole_bound_property (j + 2 * g : ℕ) ((C p).f j) := fun p j n hn =>
    (cl g ℂ (C p) (hC p).1).2.2.1 j n (by omega) (by omega)
  let f₀ : ℕ → S⸨X⸩ := fun j => HahnSeries.ofSuppBddBelow (fun n => ⟨_, hmem j n⟩) ⟨-(j + 2 * g : ℕ), fun n hn =>
    not_lt.1 fun h => hn (Subtype.ext (funext fun p => degree_bound_eq_2 p j n h))⟩
  have is_unit_preserved_under_ring_map : ∀ p j, map_data (ev p) (f₀ j) = (C p).f j := fun p j => HahnSeries.ext rfl
  have group_morphism_eq_of_hom_eq : ∀ y z : S⸨X⸩, (∀ p, map_data (ev p) y = map_data (ev p) z) → y = z := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (funext fun p => congrArg (·.coeff n) (h p)))
  refine ⟨⟨G, f₀⟩, ⟨(hC p₀).2 ▸ (hC p₀).1.card, (hC p₀).2 ▸ (hC p₀).1.range, group_morphism_eq_of_hom_eq _ _ fun p => ?_,
    fun j hj => group_morphism_eq_of_hom_eq _ _ fun p => ?_, fun j hj i hi => Subtype.ext (funext fun p => ?_), fun i j => ?_⟩, fun p => ?_⟩
  · rw [is_unit_preserved_under_ring_map, map_one, (hC p).1.one]
  · rw [is_unit_preserved_under_ring_map, map_zero, (hC p).1.zero j ((hC p).2 ▸ hj)]
  · refine ((hC p).1.valuation_subring_span_decomposition j ((hC p).2 ▸ hj) i ((hC p).2 ▸ hi)).trans ?_
    split_ifs <;> rfl
  · have h : f₀ i * f₀ j = ∑ l ∈ Finset.range ((i + 2 * g) + (j + 2 * g) + 1),
        (f₀ i * f₀ j).coeff (-(l : ℤ)) • f₀ l := group_morphism_eq_of_hom_eq _ _ fun p => by
      have hy : map_data (ev p) (f₀ i * f₀ j) = (C p).f i * (C p).f j := by rw [map_mul, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map]
      rw [hy, (cl g ℂ (C p) (hC p).1).2.1 _
        (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)) ((i + 2 * g) + (j + 2 * g))
        (by rw [Nat.cast_add]; exact (degree_bound_eq_2 p i).mul (degree_bound_eq_2 p j)), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hahn_series_map_ring_hom_smul, is_unit_preserved_under_ring_map, ← hy]; rfl
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · exact congrArg₂ step_function_structure_matrix_step_filtration_foundations.mk (hC p).2.symm (funext (is_unit_preserved_under_ring_map p))

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
