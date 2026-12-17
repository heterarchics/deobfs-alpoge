import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem lattice_axioms_imply_adele_bound : prop_implies_lattice_reduction_valuation_main_results_5 := by
  intro cl hK k F _ _ _ _ X A B M h_in_z_a hbase total_coeff_degree f hf
  have hinf : Infinite k := by
    have := (‹alg_closed_char_zero_with_transcendental_ext k F›).char_zero_k
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Infinite (valuation_subring_data_reduced_basis_valuation k F) := cl.infinitely_many_valuations_2 k F
  obtain ⟨P0⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := inferInstance
  obtain ⟨s, b_mem_m, hs0, -⟩ := hbase P0
  have hsA := h_in_z_a b_mem_m
  have h_second_8 : {P : valuation_subring_data_reduced_basis_valuation k F | P.to_fin_conversion s + A P ≠ 0}.Finite := by
    refine ((cl.valuation_finite_support_3 k F s hs0).union A.support.finite_toSet).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h
    obtain ⟨h1, h2⟩ := h
    exact hP (by omega)
  let p : Option (valuation_subring_data_reduced_basis_valuation k F) → Submodule k M := fun i =>
    i.elim ⊥ fun P => (bounded_element_submodule k (A - Finsupp.single P 1)).comap M.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P)
    · intro h
      have hmem : (⟨s, b_mem_m⟩ : M) ∈ p none := by
        rw [h]
        exact Submodule.mem_top
      change (⟨s, b_mem_m⟩ : M) ∈ (⊥ : Submodule k M) at hmem
      rw [Submodule.mem_bot] at hmem
      exact hs0 (congrArg Subtype.val hmem)
    · intro h
      obtain ⟨s', h_base_exists, place_pos, h_base⟩ := hbase P
      have hmem : (⟨s', h_base_exists⟩ : M) ∈ p (some P) := by
        rw [h]
        exact Submodule.mem_top
      change s' ∈ bounded_element_submodule k (A - Finsupp.single P 1) at hmem
      rw [cl.valuation_ring_membership] at hmem
      have h1 := (P.iff_le_valuation place_pos).1 (hmem P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h1
      omega
  have hcard : (((insert none (h_second_8.toFinset.map Function.Embedding.some)).card : ℕ) : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.coe_lt_top _
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)
  have ht' : ∀ i ∈ insert none (h_second_8.toFinset.map Function.Embedding.some), t ∉ p i :=
    fun i hi hti => ht (Set.mem_iUnion₂.2 ⟨i, hi, hti⟩)
  have height_of_finite_family_nonneg : (t : F) ≠ 0 := by
    intro h0
    apply ht' none (Finset.mem_insert_self _ _)
    change t ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have htA := h_in_z_a t.2
  have submodule_morphism_sum : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion s + A P = 0 ∨ P.to_fin_conversion (t : F) + A P = 0 := by
    intro P
    by_cases hP : P.to_fin_conversion s + A P = 0
    · exact Or.inl hP
    right
    have h_poly_cond_2 : P ∈ h_second_8.toFinset := h_second_8.mem_toFinset.2 hP
    have hn : (t : F) ∉ bounded_element_submodule k (A - Finsupp.single P 1) := fun hmem => ht' (some P)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h_poly_cond_2)) hmem
    rw [cl.valuation_ring_membership] at hn
    obtain ⟨Q, hQ⟩ := not_forall.1 hn
    have gamma_inv_in_a := htA
    rw [cl.valuation_ring_membership] at gamma_inv_in_a
    have hQP : Q = P := by
      by_contra kernel_nonzero
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm kernel_nonzero] using gamma_inv_in_a Q
    subst hQP
    have h1 := (Q.iff_le_valuation height_of_finite_family_nonneg).1 (gamma_inv_in_a Q)
    have h2 : ¬ (-((A - Finsupp.single Q 1 : divisor_data k F) Q) ≤ Q.to_fin_conversion (t : F)) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  obtain ⟨u, hu, v, frame_derivative_formula, rfl⟩ := cl.module_gen_prop k F A B s t hsA htA hs0 height_of_finite_family_nonneg submodule_morphism_sum total_coeff_degree f hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul b_mem_m hu) (Submodule.mul_mem_mul t.2 frame_derivative_formula)

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
