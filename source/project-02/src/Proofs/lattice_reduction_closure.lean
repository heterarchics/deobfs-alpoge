import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical Pointwise

theorem opaque_theorem_lattice_reduction_valuation_main_results : prop_imp_chain_e := by
  intro hC h_bound_39 degree_upper_bound hK main_implication_20 closed_under_d hSU h_weighted_bound_6 k F _ _ _ _ X hg Q Δ hΔ a b a' b' i i' hb total_coeff_degree h_extra_hypothesis_7 hSp
  have h_q_y_k_zero : Q.Y.K Δ = 0 := ((hK k F X hg Q).2 Δ hΔ.1).1
  have hinj := (main_implication_20 k F X hg Q).1
  have j_range : ∀ (n : ℤ) (i0 : ℕ) s, s ∈ box ⊤ (X.R n 0) → s ∈ kernel_intersection_below_degree X.D i0 →
      Q.ι s ∈ bounded_element_submodule Q.Φ (n • Q.Y.K + -Finsupp.single Δ (i0 : ℤ)) := by
    intro n i0 s hs frame_derivative_formula
    have h1 := (hC.valuation_ring_membership Q.Φ Q.G _ _).1 ((main_implication_20 k F X hg Q).2.1 n s hs)
    have h2 := ((closed_under_d k F X hg Q Δ hΔ i0).1 s).1 frame_derivative_formula
    refine (hC.valuation_ring_membership Q.Φ Q.G _ _).2 fun P' => ?_
    by_cases hP : P' = Δ
    · rw [hP]
      simpa [h_q_y_k_zero] using h2
    · have := h1 P'
      simpa [Finsupp.single_apply, Ne.symm hP] using this
  have h_mul_closed : ∀ (n n' : ℤ) (f f' : F), f ∈ X.R n 0 → f' ∈ X.R n' 0 → f * f' ∈ X.R (n' + n) 0 := by
    intro n n' f f' hf hf'
    have := ((h_bound_39 k F X).2 (n • X.K + 0)).2.1 (n' • X.K + 0) f hf f' hf'
    have e : n • X.K + 0 + (n' • X.K + 0) = (n' + n) • X.K + 0 := by rw [add_smul]; abel
    rw [e] at this
    exact this
  have h_box_prop : ∀ s t, s ∈ box (X.R a' 0) (X.R b' 0) → t ∈ box (X.R a 0) (X.R b 0) →
      s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0) := by
    intro s t hs ht
    refine box_submodule_induction (p := fun s => s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0))
      (fun u hu q hq => ?_) (fun s1 s2 h1 h2 => ?_) hs
    · exact mul_tmul_mem_box (fun f hf => h_mul_closed a' a u f hu hf) (fun f hf => h_mul_closed b' b q f hq hf) ht
    · rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  have triple_interaction_mul : ∀ s t, s ∈ box_kernel_intersection X a' b' i' → t ∈ box_kernel_intersection X a b i → s * t ∈ box_kernel_intersection X (a + a') (b + b') (i + i') := by
    intro s t hs ht
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := Submodule.mem_inf.1 hs
    obtain ⟨height_eq_one_when_in_ring, height_of_pair_u_one⟩ := Submodule.mem_inf.1 ht
    refine Submodule.mem_inf.2 ⟨h_box_prop s t hs1 height_eq_one_when_in_ring, ((closed_under_d k F X hg Q Δ hΔ _).1 _).2 ?_⟩
    have := Δ.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (((closed_under_d k F X hg Q Δ hΔ i').1 s).1 pfaffian_as_determinant_of_submatrix) (((closed_under_d k F X hg Q Δ hΔ i).1 t).1 height_of_pair_u_one)
    rw [map_mul, Nat.cast_add, add_comm]
    exact this
  set A : divisor_data Q.Φ Q.G := b' • Q.Y.K + -Finsupp.single Δ (i' : ℤ) with hA
  set B : divisor_data Q.Φ Q.G := b • Q.Y.K + -Finsupp.single Δ (i : ℤ) with hB
  set M : Submodule Q.Φ Q.G := Submodule.span Q.Φ (Q.ι '' box_kernel_intersection X a' b' i') with hM
  have h_in_z_a : M ≤ bounded_element_submodule Q.Φ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact j_range b' i' s (join_monotone le_top le_rfl (Submodule.mem_inf.1 hs).1) (Submodule.mem_inf.1 hs).2
  have h_generic : ∀ P' : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G, ∃ s ∈ M, s ≠ 0 ∧ P'.to_fin_conversion s + A P' = 0 := by
    intro P'
    obtain ⟨s, hs, hs0, he⟩ := h_extra_hypothesis_7 P'
    exact ⟨Q.ι s, Submodule.subset_span ⟨s, hs, rfl⟩, fun h => hs0 (hinj (by rw [h, map_zero])), he⟩
  have h_pairing_eq : (B - A).degree_2 = (b - b') * (2 * genus_2 k F - 2) - i + i' := by
    rw [hA, hB, degree_sub, add_is_additive, add_is_additive, degree_smul, degree_smul, valuation_neg_reduced_basis_valuation, valuation_neg_reduced_basis_valuation, witt_vector_single_valuation, witt_vector_single_valuation,
      hC.rank_formula_3 Q.Φ Q.G Q.Y, Q.v_rank_eq_g]
    ring
  have h_coeff_degree_5 := degree_upper_bound Q.Φ Q.G Q.Y A B M h_in_z_a h_generic (by rw [h_pairing_eq, Q.v_rank_eq_g]; exact total_coeff_degree)
  have bound_monotone_exponent := hSU k F X hg Q Δ hΔ a b i hb hSp
  have hAB : A + B = (b + b') • Q.Y.K + -Finsupp.single Δ ((i + i' : ℕ) : ℤ) := by
    rw [hA, hB, add_smul, Nat.cast_add, Finsupp.single_add]
    abel
  intro e he
  obtain ⟨he1, e2_intertwining⟩ := Submodule.mem_inf.1 he
  apply h_weighted_bound_6 k F X hg Q
  have h1 := j_range (b + b') (i + i') e he1 e2_intertwining
  rw [← hAB] at h1
  have h2 := (mul_le_mul' (le_refl M) bound_monotone_exponent) (h_coeff_degree_5 h1)
  rw [hM, Submodule.span_mul_span] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨s * t, triple_interaction_mul s t hs ht, map_mul _ _ _⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
