module
public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

private theorem span_range_eq_top (n : ℕ) :
    Submodule.span K (Set.range (kaehler_differential_wedge k (K := K) n)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← exteriorPower.ιMulti_span_of_span (R := K) (n := n) (M := Ω[K⁄k])
    (KaehlerDifferential.span_range_derivation k K)]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, ha, rfl⟩
  choose z hz using fun i => ha (Set.mem_range_self i)
  exact ⟨z, by simp only [kaehler_differential_wedge, hz]⟩

private theorem span_tensor_product_eq_top (n m : ℕ) :
    Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k n (z e) : tensor_exterior_power k K n m)) = ⊤ := by
  have h : (Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k n (z e) : tensor_exterior_power k K n m))).mkQ = 0 :=
    PiTensorProduct.ext_of_span_eq_top (g := fun (_ : Fin m) (z : Fin n → K) => kaehler_differential_wedge k n z)
      (fun _ => span_range_eq_top k n) fun z => by
        rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨z, rfl⟩
  rw [← Submodule.ker_mkQ (Submodule.span K _), h, LinearMap.ker_zero]

theorem instance_kahler_differential_scheme_theory_3 : differential_form_universal_condition := by
  intro k K _ _ _ n m ω
  have hω : ω ∈ Submodule.span K (Set.range fun z : Fin m → Fin n → K =>
      (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k n (z e) : tensor_exterior_power k K n m)) := by
    rw [span_tensor_product_eq_top]
    trivial
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hω
  let e := c.support.equivFin
  refine ⟨c.support.card, fun a => c (e.symm a), fun a => (e.symm a : Fin m → Fin n → K),
    fun _ => trivial, fun _ _ _ => trivial, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort, ← Equiv.sum_comp e.symm]

end bounded_height_framework.V.extended_scheme_height_properties
