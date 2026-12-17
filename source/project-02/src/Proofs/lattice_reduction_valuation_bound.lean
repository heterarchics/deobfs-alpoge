import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem lattice_reduction_implies_bounded_valuation_instance : prop_imp_chain_i_lattice_reduction_valuation_main_results := by
  intro cl hK hSK main_implication_20 closed_under_d h_intro_133 cramer_rule_det k F _ _ _ _ X hg Q hS Δ hΔ o m i hm s hs hs0 P hP
  have extended_scheme_structure_instance := (hK k F X).2
  obtain ⟨inj, valuation_submodule_valuation_counting_bounds_2, -⟩ := main_implication_20 k F X hg Q
  obtain ⟨K0, -, unit, -⟩ := (hSK k F X hg Q).2 P hP
  have ad_double_root_element := (closed_under_d k F X hg Q Δ hΔ i).1
  have hg' : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
  have hι : Q.ι s ≠ 0 := (map_ne_zero_iff _ inj).2 hs0
  have reg : ∀ R, Q.list_not_in_image R → ∀ t, R.upper_tail_sup 0 (Q.ι t) := fun R hR t => box_submodule_induction (p := fun t => R.upper_tail_sup 0 (Q.ι t))
    (fun u _ q _ => by simpa [Q.iota_tmul_eq] using R.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (R.zero_algebraMap cl.trivial_on_base (Q.i u)) (hR q))
    (fun s s' h h' => by rw [map_add]; exact cl.multiplicative_to_additive_valuation _ _ R 0 _ _ h h') (tensor_product_in_full_box t)
  have lift : ∀ (n : ℤ) (E : divisor_data k F), ∀ t ∈ box (bounded_element_submodule k E) (bounded_element_submodule k E), genus_2 k F + E.degree_2 ≤ n * (2 * genus_2 k F - 2) →
      Δ.upper_tail_sup i (Q.ι t) → Q.ι t ≠ 0 → ∃ s' ∈ box_kernel_intersection X n n i, s' ≠ 0 ∧ P.to_fin_conversion (Q.ι s') = P.to_fin_conversion (Q.ι t) := by
    intro n E t ht hd h1 h2
    obtain ⟨η, hη, h_cc_nonzero⟩ := (extended_scheme_structure_instance (n • X.K + 0 - E)).2.2.2.1 (by rw [degree_sub, add_zero, degree_smul, cl.rank_formula_3]; omega)
    have mul : ∀ f ∈ bounded_element_submodule k E, η * f ∈ X.R n 0 := fun f hf => by
      simpa only [sub_add_cancel, Frame.R] using (extended_scheme_structure_instance _).2.1 E η hη f hf
    have h3 : Q.j η ≠ 0 := by simpa using h_cc_nonzero
    have h4 : Q.i η ≠ 0 := by simpa using h_cc_nonzero
    refine ⟨η ⊗ₜ η * t, ⟨mul_tmul_mem_box mul mul ht, (ad_double_root_element _).2 ?_⟩, fun h => ?_, ?_⟩
    · simpa only [map_mul, zero_add] using Δ.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (reg Δ hΔ.1 (η ⊗ₜ η)) h1
    · have := congrArg Q.ι h
      simp [Q.iota_tmul_eq, h_cc_nonzero, h2] at this
    · rw [map_mul, Q.iota_tmul_eq, mul_assoc, P.valuation_algebra_map_smul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.trivial_on_base h4, cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ P _ _ h3 h2, unit,
        zero_add]
  have low := (P.iff_le_valuation hι).1 (reg P hP s)
  have high : P.to_fin_conversion (Q.ι s) ≤ 6 * genus_2 k F - 6 := by
    obtain ⟨s', h1, h2, h3⟩ := lift 3 _ s hs.1 (by rw [witt_vector_single_valuation]; omega) ((ad_double_root_element _).1 hs.2) hι
    have := ((hK _ _ Q.Y).2 _).2.2.2.2.2.1 _ (valuation_submodule_valuation_counting_bounds_2 3 s' (join_monotone le_top le_rfl h1.1))
      ((map_ne_zero_iff _ inj).2 h2) {P}
    rw [Finset.sum_singleton, add_zero, degree_smul, cl.rank_formula_3, Q.v_rank_eq_g, Finsupp.smul_apply, K0, smul_zero, h3] at this
    omega
  refine ⟨⟨low, high⟩, lift 12 _ s hs.1 (by rw [witt_vector_single_valuation]; omega) ((ad_double_root_element _).1 hs.2) hι, fun kernel_nonzero => ?_⟩
  obtain ⟨tan, cross⟩ := cramer_rule_det k F X hg Q Δ hΔ
  obtain ⟨y, hy⟩ := cross P hP kernel_nonzero
  obtain ⟨d, a, ha⟩ := hS y
  obtain ⟨a', A, hA⟩ := Q.shift_deriv d a ha.1
  have iter : ∀ n : ℕ, n ≤ P.to_fin_conversion (Q.ι s) → ∃ t ∈ box (bounded_element_submodule k (.single o (m + n) + .single y (2 * n)))
      (bounded_element_submodule k (.single o (m + n) + .single y (2 * n))),
        Δ.upper_tail_sup i (Q.ι t) ∧ Q.ι t ≠ 0 ∧ P.to_fin_conversion (Q.ι t) = P.to_fin_conversion (Q.ι s) - n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, by simpa using hs.1, (ad_double_root_element _).1 hs.2, hι, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t', ht', e⟩ := h_intro_133 k F X hg Q o y d a a' A ha hA _ _ t ht
      obtain ⟨h4, h5⟩ := hy d a a' A ha hA (Q.ι t) (by omega)
      refine ⟨t', ?_, e ▸ tan a a' A hA _ _ h1, e ▸ h4, by rw [e]; omega⟩
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc] using ht'
  obtain ⟨t, ht, h1, h2, h3⟩ := iter (P.to_fin_conversion (Q.ι s)).toNat (by omega)
  obtain ⟨s', h4, h5, reduction_coordinate_height_dichotomy⟩ := lift 12 _ t ht (by rw [add_is_additive, witt_vector_single_valuation, witt_vector_single_valuation]; omega) h1 h2
  exact ⟨s', h4, h5, by omega⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
