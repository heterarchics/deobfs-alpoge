import Proofs.valuation_axiom_hierarchy
import Proofs.monomial_linear_independence

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open Polynomial IntermediateField Module polynomial_subring_tensor
open scoped Polynomial.Bivariate

theorem integral_basis_base_change_valuation_ring_axioms_3 (_h : level_two_axiom_with_linear_independence_decomposition) : integral_basis_base_change_valuation_ring_axioms_2 := by
  unfold integral_basis_base_change_valuation_ring_axioms_2 alg_closed_char_zero_extension_quantifier
  intro K L _ _ _ _ _ _ m Q R c hc
  have hG : c.G ∈ T R := mem_T_iff_coeff_in_R.2 fun i j => (hc.coeff i j).1
  have hh : c.h ∈ T R := mem_T_iff_coeff_in_R.2 fun i j => (hc.coeff i j).2
  have n0 : c.G.natDegree ≠ 0 := by rw [hc.degree]; exact (quotient_module_positive_finite_rank c hc.monic hc.degree hc.root).ne'
  have hst : ({c.φ, c.z} : Set L) ⊆ {c.φ, c.z, (c.val c.h)⁻¹} :=
    Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have ht : ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) ⊆ insert (c.val c.h)⁻¹ {c.φ, c.z} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hinv : (c.val c.h)⁻¹ ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) := by simp
  refine ⟨val_eq_zero_iff_G_dvd c hc.tr hc.monic hc.degree hc.root hc.top,
    derivative_G_nonzero_polynomial_subring_tensor c hc.tr hc.monic hc.degree hc.root hc.top, fun y => ⟨fun hy => ?_, ?_⟩,
    fun y => localization_gen_equiv hst (val_poly_in_subring c hh) hc.ne hinv ht y, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := gen_surjective_from_T c hy
    obtain ⟨r, hr, hd, e⟩ := reduce c hc.monic hc.root hG hp
    exact ⟨r, hd, mem_T_iff_coeff_in_R.1 hr, e⟩
  · rintro ⟨p, -, hp, rfl⟩
    exact val_poly_in_subring c (mem_T_iff_coeff_in_R.2 hp)
  · intro R' _ _ hR
    apply tensor_product_ring_equiv_gen_R_prime R R' hR
    have hA : tensor_map_injective_polynomial_subring_tensor R R' hR {c.φ, c.z} := tensor_map_injective_under_linear_independence R R' hR _ (mono c) (fun p => mono_in_subring_gen c p)
      (fun y hy => element_as_monomial_combination c hc.monic hc.root hG n0 hy) (mono_linear_independent c hc.tr hc.monic hc.degree hc.root hc.top)
    exact integral_closure_transfer R R' hR (gen_mono_x le_rfl hst) hA (val_poly_in_subring c hh) hc.ne (mem_gen_of_mem_set hinv)
      (fun y hy => (localization_gen_equiv hst (val_poly_in_subring c hh) hc.ne hinv ht y).1 hy)

end bounded_height_framework.filter_structure_shift_lift_convexity
