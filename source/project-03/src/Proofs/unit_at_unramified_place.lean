module
public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open NumberField

private theorem unit_at_unramified_place {K : Type} [Field K] [NumberField K]
    {ι : Type} [Finite ι] (γ : ι → Kˣ)
    (hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite)
    {v : FinitePlace K} (boolean_component_weight : v ∉ hfin.toFinset) (i : ι) : v (γ i : K) = 1 := by
  by_contra h
  exact boolean_component_weight (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, Function.mem_mulSupport.mpr h⟩))

theorem unit_product_valuation_bound_instance : unit_product_valuation_bound := by
  intro K _ _ ι _ γ
  classical
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (γ i).ne_zero
  refine ⟨hfin.toFinset, fun e => ⟨Units.ne_zero _, fun v boolean_component_weight => ?_⟩⟩
  have h1 := unit_at_unramified_place γ hfin boolean_component_weight
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, h1, one_zpow,
    Finset.prod_const_one]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
