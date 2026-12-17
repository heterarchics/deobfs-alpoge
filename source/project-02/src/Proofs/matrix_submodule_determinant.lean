import Proofs.valuation_ring_smul

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
namespace matrix_valuation_submodule
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem matrix_mul_column_sum {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) :
    row_at_label (A * B) s = fun i => ∑ k, A i k • row_at_label B s k := by
  funext i
  simp only [row_at_label, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem identity_update_row_det {n : ℕ} (i0 : Fin n) (w : Fin n → E) :
    ((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w).det = w i0 := by
  have h : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) E) k) = w := by
    funext j; simp [Finset.sum_apply, Matrix.one_apply]
  have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) i0 w
  rw [h, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

theorem update_row_mul_column {n : ℕ} (e_base_sequence : Matrix (Fin n) (Fin n) E) (s : Fin n → K) (i0 : Fin n) (w : Fin n → E)
    (m : K) (hm : ∑ k, w k • row_at_label e_base_sequence s k = m) :
    row_at_label (((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w) * e_base_sequence) s = Function.update (row_at_label e_base_sequence s) i0 m := by
  rw [matrix_mul_column_sum]
  funext i
  by_cases hi : i = i0
  · rw [hi]; simp [Matrix.updateRow_self, hm]
  · simp [Matrix.one_apply, hi]

theorem submodule_extend_determinant (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (s : Fin n → K) (M0 : Submodule (𝓞 E) K) (m : K)
    (hm : m ∉ M0) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) (e_base_sequence : Matrix (Fin n) (Fin n) E)
    (h0 : good_function_structure_probabilistic_independence_bounds (FinitePlace.mk P) M0 s e_base_sequence) :
    ∃ B, good_function_structure_probabilistic_independence_bounds (FinitePlace.mk P) (M0 ⊔ Submodule.span (𝓞 E) {m}) s B ∧
      FinitePlace.mk P B.det = FinitePlace.mk P e_base_sequence.det * Ideal.absNorm P.asIdeal := by
  have h_degree_bound_11 := not_mem_span_if_annihilated_by_ideal P M0 m hm hP
  obtain ⟨π, h_log_norm_eq, h_val_lt_one⟩ := exists_uniformizer_with_abs_norm_inv P
  set v := FinitePlace.mk P with v_def_3
  set p : E := algebraMap (𝓞 E) E π with hp
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact_mod_cast (zero_lt_one.trans this)
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at h_val_lt_one; exact (inv_pos.mpr hN).ne' h_val_lt_one.symm
  have h2 : p • m ∈ Submodule.span (bounded_degree_set v) (Set.range (row_at_label e_base_sequence s)) := by
    rw [h0.2, ← integral_smul_eq_algebraMap_smul]; exact Submodule.subset_span (hP π h_log_norm_eq)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h2
  set c' : Fin n → E := fun i => (c i : E) with h_def_c
  have hc' : ∑ i, c' i • row_at_label e_base_sequence s i = p • m := by
    rw [← hc]; simp only [h_def_c, valuation_ring_smul_coe]
  have h_s_c_ne_zero : ∀ i, v (c' i) ≤ 1 := fun i => (valuation_ring_finite_place.local_integrality_iff v _).mp (c i).2
  have adjoint_map_commutes : ∑ i, (c' i / p) • row_at_label e_base_sequence s i = m := by
    have e : ∀ i, (c' i / p) • row_at_label e_base_sequence s i = p⁻¹ • (c' i • row_at_label e_base_sequence s i) := fun i => by
      rw [div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.smul_sum, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i0, v (c' i0) = 1 := by
    by_contra hno
    apply h_degree_bound_11
    rw [← h0.2, ← adjoint_map_commutes]
    refine Submodule.sum_mem _ fun i _ => valuation_ring_smul_mem ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [valuation_ring_finite_place.local_integrality_iff, map_div₀, h_val_lt_one, div_inv_eq_mul]
    have hlt : v (c' i) < 1 := lt_of_le_of_ne (h_s_c_ne_zero i) (fun h => hno ⟨i, h⟩)
    have := finite_place_lt_one_le_abs_norm_inv P hlt
    calc v (c' i) * (Ideal.absNorm P.asIdeal : ℝ)
        ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ * Ideal.absNorm P.asIdeal :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hc0 : c' i0 ≠ 0 := fun h => by rw [h, map_zero] at kernel_preservation_bounded_height_polynomials_and_eigenform_exi; exact zero_ne_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  refine ⟨(1 : Matrix (Fin n) (Fin n) E).updateRow i0 (fun i => c' i / p) * e_base_sequence, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, identity_update_row_det]
    exact mul_ne_zero (div_ne_zero hc0 hp0) h0.1
  · rw [update_row_mul_column e_base_sequence s i0 _ m adjoint_map_commutes]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
      · have hri : Function.update (row_at_label e_base_sequence s) i0 m i = row_at_label e_base_sequence s i := by simp [hi]
        rw [hri]
        have : row_at_label e_base_sequence s i ∈ Submodule.span (bounded_degree_set v) (M0 : Set K) := by
          rw [← h0.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)                 this
    · set S := Submodule.span (bounded_degree_set v) (Set.range (Function.update (row_at_label e_base_sequence s) i0 m)) with hS
      have h_mem_filter_5 : m ∈ S := Submodule.subset_span ⟨i0, by simp⟩
      have h_remainder_8 : ∀ i, i ≠ i0 → row_at_label e_base_sequence s i ∈ S := fun i hi =>
        Submodule.subset_span ⟨i, by simp [hi]⟩
      have hsplit : c' i0 • row_at_label e_base_sequence s i0 + ∑ k ∈ Finset.univ.erase i0, c' k • row_at_label e_base_sequence s k = p • m := by
        rw [← hc']; exact Finset.add_sum_erase Finset.univ (fun k => c' k • row_at_label e_base_sequence s k) (Finset.mem_univ i0)
      have e : row_at_label e_base_sequence s i0 = (c' i0)⁻¹ • (p • m - ∑ k ∈ Finset.univ.erase i0, c' k • row_at_label e_base_sequence s k) := by
        rw [← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hr0 : row_at_label e_base_sequence s i0 ∈ S := by
        rw [e]
        refine valuation_ring_smul_mem (unit_val_mem_valuation_ring kernel_preservation_bounded_height_polynomials_and_eigenform_exi) (sub_mem (valuation_ring_smul_mem (integral_closure_mem_valuation_ring v π) h_mem_filter_5)
          (Submodule.sum_mem _ fun k hk => valuation_ring_smul_mem (c k).2 (h_remainder_8 k (Finset.ne_of_mem_erase hk))))
      have hr : ∀ i, row_at_label e_base_sequence s i ∈ S := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hr0
        · exact h_remainder_8 i hi
      have omega1_relation : Submodule.span (bounded_degree_set v) (M0 : Set K) ≤ S := by
        rw [← h0.2, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine add_mem (omega1_relation (Submodule.subset_span hy)) ?_
      rw [integral_smul_eq_algebraMap_smul]; exact valuation_ring_smul_mem (integral_closure_mem_valuation_ring v r) h_mem_filter_5
  · rw [Matrix.det_mul, identity_update_row_det]
    simp only [map_mul, map_div₀, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, h_val_lt_one, one_div, inv_inv]
    ring

end matrix_valuation_submodule
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
