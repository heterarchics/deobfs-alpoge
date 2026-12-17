import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem lattice_reduction_implies_stabilization : prop_implies_lattice_reduction_valuation_main_results_6 := by
  intro cl hK is_open_n k F _ _ _ _ X b i hg
  have h_u_mem : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
  have : FiniteDimensional k (X.R b 0) := cl.h_finite_dim_7 k F _
  have : Module.Free k (X.R b 0) := Module.Free.of_divisionRing _ _
  let countable_alg_closed := Module.finBasis k (X.R b 0)
  let M0 : Submodule F (F ⊗[k] F) := Submodule.span F (Set.range fun m => (1 : F) ⊗ₜ[k] (countable_alg_closed m : F))
  have omega1_relation : FiniteDimensional F M0 := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have norm_one_minus_er : ∀ q ∈ X.R b 0, (1 : F) ⊗ₜ[k] q ∈ M0 := by
    intro q hq
    have hq' : (⟨q, hq⟩ : X.R b 0) ∈ Submodule.span k (Set.range countable_alg_closed) := by
      rw [countable_alg_closed.span_eq]
      exact Submodule.mem_top
    have h_deformation := Submodule.mem_map_of_mem (f := (TensorProduct.mk k F F 1).comp (X.R b 0).subtype) hq'
    rw [Submodule.map_span, ← Set.range_comp] at h_deformation
    exact Submodule.span_le_restrictScalars k F _ h_deformation
  set W : Submodule k (F ⊗[k] F) := box ⊤ (X.R b 0) ⊓ kernel_intersection_below_degree X.D i with hW
  have main_hypothesis : ∀ e ∈ W, e ∈ M0 := by
    intro e he
    refine box_submodule_induction (p := fun e => e ∈ M0) (fun u _ q hq => ?_) (fun s t hs ht => M0.add_mem hs ht) he.1
    have : u ⊗ₜ[k] q = u • ((1 : F) ⊗ₜ[k] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact M0.smul_mem u (norm_one_minus_er q hq)
  let N : Submodule F (F ⊗[k] F) := Submodule.span F (W : Set (F ⊗[k] F))
  have hNM : N ≤ M0 := Submodule.span_le.2 main_hypothesis
  have : FiniteDimensional F N := Submodule.finiteDimensional_of_le hNM
  have : Module.Free F N := Module.Free.of_divisionRing _ _
  have cross_ratio_def : ∀ x ∈ N, x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul f x _ hx => exact ⟨smul_tmul_mem_box_left (fun g _ => Submodule.mem_top) hx.1, iterated_derivation_kernel_smul_mem f hx.2⟩
  let bN := Module.finBasis F N
  choose r u q hui h_inv_ge_one h_u_exists_3 q_ne_zero_x hsum using fun j => is_open_n k F F ⊤ (X.R b 0) (bN j : F ⊗[k] F) (cross_ratio_def _ (bN j).2).1
  let schwarz_lemma_monotonicity : divisor_data k F := ∑ x : (Σ j, Fin (r j)), Finsupp.mapRange (fun z : ℤ => |z|) abs_zero (property_closed_under_division k (u x.1 x.2))
  have h_e_eq_zero : ∀ (x : Σ j, Fin (r j)) Q, |property_closed_under_division k (u x.1 x.2) Q| ≤ schwarz_lemma_monotonicity Q := by
    intro x Q
    have hQ : schwarz_lemma_monotonicity Q = ∑ y : (Σ j, Fin (r j)), |property_closed_under_division k (u y.1 y.2) Q| := by
      simp only [schwarz_lemma_monotonicity, Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
    rw [hQ]
    exact Finset.single_le_sum (f := fun y : (Σ j, Fin (r j)) => |property_closed_under_division k (u y.1 y.2) Q|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have commutation_relation_product : ∀ x : (Σ j, Fin (r j)), u x.1 x.2 ∈ bounded_element_submodule k schwarz_lemma_monotonicity := by
    intro x
    rw [cl.valuation_ring_membership]
    intro Q
    by_cases h0 : u x.1 x.2 = 0
    · rw [h0]
      exact Q.zero_base_valuation_arithmetic_laurent_series _
    · refine Or.inr ?_
      have h1 := h_e_eq_zero x Q
      rw [valuation_agrees_with cl.valuation_finite_support_3 h0] at h1
      linarith [neg_abs_le (Q.to_fin_conversion (u x.1 x.2))]
  refine ⟨max 0 (schwarz_lemma_monotonicity.degree_2 + genus_2 k F), fun a ha e he => ?_⟩
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
  have imaginary_part_inequality : schwarz_lemma_monotonicity.degree_2 + genus_2 k F ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨η, hη, h_cc_nonzero⟩ := ((hK k F X).2 (a • X.K - schwarz_lemma_monotonicity)).2.2.2.1 (by
    rw [degree_sub, degree_smul, cl.rank_formula_3 k F X]
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℤ) ≤ genus_2 k F - 2)])
  have main_implication_20 : ∀ j, (bN j : F ⊗[k] F) ∈ Submodule.span F (box_kernel_intersection X a b i : Set (F ⊗[k] F)) := by
    intro j
    have hw : η • (bN j : F ⊗[k] F) ∈ box_kernel_intersection X a b i := by
      refine ⟨?_, iterated_derivation_kernel_smul_mem η (cross_ratio_def _ (bN j).2).2⟩
      rw [hsum j, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      refine pure_tensor_in_box_submodule ?_ (q_ne_zero_x j l)
      have := ((hK k F X).2 (a • X.K - schwarz_lemma_monotonicity)).2.1 schwarz_lemma_monotonicity η hη (u j l) (commutation_relation_product ⟨j, l⟩)
      simpa [Frame.R] using this
    have := Submodule.smul_mem (Submodule.span F (box_kernel_intersection X a b i : Set (F ⊗[k] F))) η⁻¹ (Submodule.subset_span hw)
    rwa [smul_smul, inv_mul_cancel₀ h_cc_nonzero, one_smul] at this
  have heN : e ∈ N := Submodule.subset_span he
  have hb : (⟨e, heN⟩ : N) ∈ Submodule.span F (Set.range bN) := by
    rw [bN.span_eq]
    exact Submodule.mem_top
  have is_unit_preserved_under_ring_map := Submodule.mem_map_of_mem (f := N.subtype) hb
  rw [Submodule.map_span, ← Set.range_comp] at is_unit_preserved_under_ring_map
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact main_implication_20 j) is_unit_preserved_under_ring_map

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
