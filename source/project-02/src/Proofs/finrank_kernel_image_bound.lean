import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

private theorem finrank_bound_via_kernel_and_image {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (W : Submodule k M) [FiniteDimensional k W] (f : M →ₗ[k] N) (T : Submodule k N)
    [FiniteDimensional k T] (h : W.map f ≤ T) :
    finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker f) + finrank k T := by
  have h1 := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank k ↥(W ⊓ LinearMap.ker f) = finrank k ↥((LinearMap.ker f).comap W.subtype) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 := Submodule.finrank_mono h
  omega

theorem opaque_prop_chain_h : prop_chain_to_lattice_reduction_valuation_main_results_3 := by
  intro cl hI prop_chain_lattice k F _ _ _ _ X j E hj hE
  have hg : 2 ≤ genus_2 k F := by nlinarith [hj, Nat.zero_le (j ^ 2)]
  have h_u_mem : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
  have : FiniteDimensional k (bounded_element_submodule k E) := cl.h_finite_dim_7 k F E
  have hLE := cl.finrank_degree k F E (by omega)
  obtain ⟨h_apply_2, fiber_value_set_finite⟩ := (hI k F F (bounded_element_submodule k E)).2 (bounded_element_submodule k E)
  have : FiniteDimensional k (box (bounded_element_submodule k E) (bounded_element_submodule k E)) := fiber_value_set_finite inferInstance inferInstance
  have hT : ∀ m : ℕ, (finrank k (bounded_element_submodule k (E + E + (m : ℤ) • X.K)) : ℤ) =
      7 * (genus_2 k F : ℤ) - 7 + m * (2 * genus_2 k F - 2) := by
    intro m
    have hd : (E + E + (m : ℤ) • X.K).degree_2 = 8 * (genus_2 k F : ℤ) - 8 + m * (2 * genus_2 k F - 2) := by
      rw [add_is_additive, add_is_additive, degree_smul, cl.rank_formula_3 k F X, hE]
      ring
    rw [cl.finrank_degree k F _ (by
      rw [hd]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ 2 * genus_2 k F - 2)]), hd]
    ring
  have key : ∀ m : ℕ, ((genus_2 k F : ℤ) - 1) * (9 * genus_2 k F - 9 - (m : ℤ) ^ 2 - 6 * m) ≤
      finrank k ↥(box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D m) := by
    intro m
    induction m with
    | zero =>
      rw [valuation_ge_zero_of_zero_poly, inf_top_eq, h_apply_2]
      push_cast
      rw [hLE, hE]
      exact le_of_eq (by ring)
    | succ m ih =>
      have hsucc : box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D (m + 1) =
          (box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D m) ⊓ LinearMap.ker (iterated_derivation_tensor_map X.D m) := by
        rw [iterated_derivation_succ_kernel, inf_assoc]
      have is_unit_preserved_under_ring_map : (box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D m).map (iterated_derivation_tensor_map X.D m) ≤ bounded_element_submodule k (E + E + (m : ℤ) • X.K) := by
        rintro _ ⟨s, hs, rfl⟩
        exact (prop_chain_lattice k F X m s hs.2).2 E E hs.1
      have : FiniteDimensional k (bounded_element_submodule k (E + E + (m : ℤ) • X.K)) := cl.h_finite_dim_7 k F _
      have hst := finrank_bound_via_kernel_and_image (box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D m) (iterated_derivation_tensor_map X.D m) _ is_unit_preserved_under_ring_map
      rw [← hsucc] at hst
      have hst' : (finrank k ↥(box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D m) : ℤ) ≤
          finrank k ↥(box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D (m + 1)) + finrank k (bounded_element_submodule k (E + E + (m : ℤ) • X.K)) := by
        exact_mod_cast hst
      have hTm := hT m
      have e : ((genus_2 k F : ℤ) - 1) * (9 * genus_2 k F - 9 - ((m : ℤ) + 1) ^ 2 - 6 * ((m : ℤ) + 1)) =
          ((genus_2 k F : ℤ) - 1) * (9 * genus_2 k F - 9 - (m : ℤ) ^ 2 - 6 * m) -
            (7 * (genus_2 k F : ℤ) - 7 + m * (2 * genus_2 k F - 2)) := by ring
      push_cast
      linarith
  have hpos := key j
  have hj' : (j : ℤ) ^ 2 + 6 * j + 9 < 9 * genus_2 k F := by exact_mod_cast hj
  have h1 : (0 : ℤ) < ((genus_2 k F : ℤ) - 1) * (9 * genus_2 k F - 9 - (j : ℤ) ^ 2 - 6 * j) :=
    mul_pos (by linarith) (by linarith)
  have hlt : 0 < finrank k ↥(box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D j) := by exact_mod_cast h1.trans_le hpos
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D j) (fun h => by
    rw [h, finrank_bot] at hlt
    exact lt_irrefl 0 hlt)
  exact ⟨s, hs, hs0⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
