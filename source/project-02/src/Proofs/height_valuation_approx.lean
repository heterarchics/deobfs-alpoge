import Proofs.valuation_reduction_map_2

namespace bounded_height_framework.reduced_basis_valuation.Height.height_bounded_element_construction

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) : divisor_data.degree_2 (Finsupp.single P n) = n := by
  simp [divisor_data.degree_2, Finsupp.sum_single_index]

theorem valuation_zero_mul (hC : conjecture_bundle_reduced_basis_valuation) {E : divisor_data k F} {f g : F} {P : valuation_subring_data_reduced_basis_valuation k F} (hf : f ∈ bounded_element_submodule k E)
    (hg : P.to_fin_conversion g = E P) : P.upper_tail_sup 0 (f * g) := by
  have h1 := (hC.valuation_ring_membership k F E f).mp hf P
  have h2 : P.upper_tail_sup (E P) g := Or.inr hg.ge
  have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h1 h2
  rwa [neg_add_cancel] at this

theorem exists_ideal_pow_exact (hC : conjecture_bundle_reduced_basis_valuation) (E : divisor_data k F) (hg : genus_2 k F = 0) (hE : E.degree_2 = 0) :
    ∃ s ∈ bounded_element_submodule k E, s ≠ 0 ∧ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion s = -E P := by
  have h1 := hC.finrank_degree k F E (by rw [hg, hE]; norm_num)
  rw [hg, hE] at h1
  have kernel_nonzero : bounded_element_submodule k E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  refine ⟨s, hs, hs0, fun P => ?_⟩
  have hP := hC.neg_degree_trivial k F (E - Finsupp.single P 1) (by rw [divisor_data.degree_sub, hE, witt_vector_single_valuation]; norm_num)
  have hsP : s ∉ bounded_element_submodule k (E - Finsupp.single P 1) := by rw [hP]; simpa using hs0
  rw [hC.valuation_ring_membership] at hs hsP
  push Not at hsP
  obtain ⟨Q, hQ⟩ := hsP
  by_cases hQP : Q = P
  · subst hQP
    have a := (Q.iff_le_valuation hs0).mp (hs Q)
    have b : ¬ (-(E Q - 1) ≤ Q.to_fin_conversion s) := fun h => hQ ((Q.iff_le_valuation hs0).mpr (by simpa using h))
    omega
  · exact absurd (by simpa [Finsupp.single_apply, Ne.symm hQP] using hs Q) hQ

theorem height_approximation_step (hC : conjecture_bundle_reduced_basis_valuation) (E B : divisor_data k F) (hB : ∀ P ∈ B.support, B P = 1)
    (total_coeff_degree : 2 * (genus_2 k F : ℤ) ≤ (E - B).degree_2 + 1) (P : valuation_subring_data_reduced_basis_valuation k F) (hP : P ∈ B.support) :
    ∃ f ∈ bounded_element_submodule k E, f ≠ 0 ∧ P.to_fin_conversion f = -E P ∧ ∀ Q ∈ B.support, Q ≠ P → Q.upper_tail_sup (-(E Q) + 1) f := by
  have hnb := hC.rank_decrease k F (E - B + Finsupp.single P 1) P (by rw [divisor_data.add_is_additive, witt_vector_single_valuation]; exact total_coeff_degree)
  rw [add_sub_cancel_right] at hnb
  have hle : bounded_element_submodule k (E - B) ≤ bounded_element_submodule k (E - B + Finsupp.single P 1) :=
    frame_rank_monotone hC.valuation_ring_membership (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hlt : bounded_element_submodule k (E - B) < bounded_element_submodule k (E - B + Finsupp.single P 1) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hnb; omega
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
  have h_matrix_action := hB P hP
  have hB0 : ∀ Q, 0 ≤ B Q := fun Q => by
    by_cases hQ : Q ∈ B.support
    · rw [hB Q hQ]; norm_num
    · rw [Finsupp.notMem_support_iff.mp hQ]
  rw [hC.valuation_ring_membership] at hf hf'
  push Not at hf'
  obtain ⟨vandermonde_and_nonvanishing, h_log_height_nonneg_2⟩ := hf'
  have h_eq_poly : vandermonde_and_nonvanishing = P := by
    by_contra kernel_nonzero
    exact h_log_height_nonneg_2 (by simpa [Finsupp.single_apply, Ne.symm kernel_nonzero] using hf vandermonde_and_nonvanishing)
  subst h_eq_poly
  have a := (vandermonde_and_nonvanishing.iff_le_valuation rational_in_zmultiples_implies_zero).mp (hf vandermonde_and_nonvanishing)
  have b : ¬ (-(E vandermonde_and_nonvanishing - B vandermonde_and_nonvanishing) ≤ vandermonde_and_nonvanishing.to_fin_conversion f) := fun h => h_log_height_nonneg_2 ((vandermonde_and_nonvanishing.iff_le_valuation rational_in_zmultiples_implies_zero).mpr (by simpa using h))
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, h_matrix_action] at a b
  refine ⟨f, ?_, rational_in_zmultiples_implies_zero, by omega, fun Q hQ hQP => ?_⟩
  · rw [hC.valuation_ring_membership]
    intro Q
    refine Q.val_mono_valuation_algebraic_properties_3 ?_ (hf Q)
    by_cases hQP : Q = vandermonde_and_nonvanishing
    · subst hQP; simp [h_matrix_action]
    · simp [Ne.symm hQP, hB0 Q]
  · have h := hf Q
    simp [Ne.symm hQP, hB Q hQ] at h
    exact Q.val_mono_valuation_algebraic_properties_3 (by omega) h

theorem valuation_zero_at_zero_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) : P.val (0 : F) = 0 := by
  simpa using P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (0 : k)

theorem height_prescribed_valuation (hC : conjecture_bundle_reduced_basis_valuation) (E B : divisor_data k F) (hB : ∀ P ∈ B.support, B P = 1)
    (total_coeff_degree : 2 * (genus_2 k F : ℤ) ≤ (E - B).degree_2 + 1) (g : valuation_subring_data_reduced_basis_valuation k F → F)
    (hg : ∀ P ∈ B.support, g P ≠ 0 ∧ P.to_fin_conversion (g P) = E P) (c : valuation_subring_data_reduced_basis_valuation k F → k) :
    ∃ f ∈ bounded_element_submodule k E, ∀ P ∈ B.support, P.upper_tail_sup 0 (f * g P) ∧ P.val (f * g P) = c P := by
  have hb : ∀ P ∈ B.support, ∃ f ∈ bounded_element_submodule k E, f ≠ 0 ∧ P.to_fin_conversion f = -E P ∧
      ∀ Q ∈ B.support, Q ≠ P → Q.upper_tail_sup (-(E Q) + 1) f := fun P hP => height_approximation_step hC E B hB total_coeff_degree P hP
  choose! e he using hb
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hC.multiplicative_to_additive_valuation
  have hunit : ∀ P ∈ B.support, P.to_fin_conversion (e P * g P) = 0 := fun P hP => by
    rw [hM k F P _ _ (he P hP).2.1 (hg P hP).1, (he P hP).2.2.1, (hg P hP).2]; ring
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P ∈ B.support, ∀ Q ∈ B.support, Q ≠ P → Q.upper_tail_sup 1 (e P * g Q) := fun P hP Q hQ hQP => by
    have := Q.field_valuation_mul hM ((he P hP).2.2.2 Q hQ hQP) (Or.inr (hg Q hQ).2.ge : Q.upper_tail_sup (E Q) (g Q))
    exact Q.val_mono_valuation_algebraic_properties_3 (by omega) this
  set a : valuation_subring_data_reduced_basis_valuation k F → k := fun P => P.val (e P * g P) with a_norm_sq
  have ha : ∀ P ∈ B.support, a P ≠ 0 := fun P hP => by
    have h0 : e P * g P ≠ 0 := mul_ne_zero (he P hP).2.1 (hg P hP).1
    exact (P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h0 (Or.inr (hunit P hP).ge)).mpr (hunit P hP)
  refine ⟨∑ P ∈ B.support, (c P * (a P)⁻¹) • e P,
    Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ (he P hP).1, fun Q hQ => ?_⟩
  have key : Q.upper_tail_sup 1 ((∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q)) := by
    have hsplit : (∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q) =
        (∑ P ∈ B.support.erase Q, algebraMap k F (c P * (a P)⁻¹) * (e P * g Q)) +
          algebraMap k F (c Q * (a Q)⁻¹) * (e Q * g Q - algebraMap k F (a Q)) := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hQ]
      have hc : algebraMap k F (c Q) = algebraMap k F (c Q * (a Q)⁻¹) * algebraMap k F (a Q) := by
        rw [← map_mul, inv_mul_cancel_right₀ (ha Q hQ)]
      rw [hc]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hsplit]
    refine hA k F Q 1 _ _ (Q.valuation_sum_of_each_ge hA _ 1 _ fun P hP => ?_) ?_
    · obtain ⟨hPQ, hP'⟩ := Finset.mem_erase.mp hP
      simpa using Q.field_valuation_mul hM (Q.zero_algebraMap hC.trivial_on_base (c P * (a P)⁻¹)) (house_zero_eq_zero_house_function_and_theta_polynomials P hP' Q hQ (Ne.symm hPQ))
    · simpa using Q.field_valuation_mul hM (Q.zero_algebraMap hC.trivial_on_base (c Q * (a Q)⁻¹))
        (Q.val_reduction_step hC (Or.inr (hunit Q hQ).ge))
  refine ⟨?_, Q.val_one_eq hM hA hC.trivial_on_base hC.val_residue_approx key⟩
  have h2 := hA k F Q 0 _ _ (Q.val_mono_valuation_algebraic_properties_3 (by norm_num) key) (Q.zero_algebraMap hC.trivial_on_base (c Q))
  rwa [sub_add_cancel] at h2

end bounded_height_framework.reduced_basis_valuation.Height.height_bounded_element_construction
