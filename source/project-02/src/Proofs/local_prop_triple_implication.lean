import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_prop_imp_triple_b_holds : local_triple_implication_b := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n
  have hC := T.extended_scheme_structure_instance.def_X
  have sk := T.loc.skel L S
  have key : 2 ≤ n → ∀ y ∈ S.poly_degree_bound_structure n 0, ∃ s ∈ bounded_degree_set X b.1 n, ∀ β : S.dependent_pair_type, β.2.upper_tail_sup 0 (y β.1 * S.gen β ^ (n : ℤ)) ∧
      ∃ u, u ≠ 0 ∧ β.2.to_fin_conversion u = 0 ∧ (β ∈ S.count_in_N → β.2.val u = 1) ∧ construct_germ X M n β s = y β.1 * S.gen β ^ (n : ℤ) * u :=
    fun hn y hy => by
    obtain ⟨q, q_bracket_bound, pm_identity, rfl⟩ := T.extended_scheme_structure_instance.form.surjective_cover L Ω F t₀ hB hg X b S M hM hS n (by omega) y hy
    refine ⟨q, ⟨q_bracket_bound, pm_identity⟩, fun β => ⟨?_, ?_⟩⟩
    · have := β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hC.valuation_ring_membership _ _ _ _).mp (((sk.2.2.2.2.2.1 n 0 _ fun _ _ => rfl).mp hy).1 β.1) β.2)
        (.inr (β.2.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (sk.2.2.1 β).1 n).ge)
      refine β.2.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) this
      simp [(sk.2.2.1 β).2, mul_add]
    · obtain ⟨u, u0, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := (T.extended_scheme_structure_instance.form.gen_val_props L Ω F t₀ hB X b S M hM.pre β n q).2.2.2
      rw [(T.extended_scheme_structure_instance.form.frame_sup_norm_reduced_basis_valuation L Ω F t₀ hB X b S M hM.pre n (by omega) q q_bracket_bound).2, Finset.sup_le_iff] at pm_identity
      exact ⟨u, u0, u1, primrec_snd_unpair, by rw [construct_germ, ← zpow_natCast, witt_vector_generator_root_height_bounds_3_2 (pm_identity _ (Finset.mem_univ _))]⟩
  have vec_mul_matrix_col_expansion := fun (β : S.dependent_pair_type) {a a'} => β.2.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (a := a) (b := a')
  refine ⟨fun hn γ => ?_, fun hn E e1 e2 l => ?_, fun hn γ hγ => ?_⟩
  · obtain ⟨y, parameter_y_at_least_one, y2⟩ := h3 L S γ n hS (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y parameter_y_at_least_one
    obtain ⟨g, u, u0, u1, -, e⟩ := s2 γ
    refine ⟨s, s1, ?_⟩
    rw [e, vec_mul_matrix_col_expansion γ g (.inr u1.ge)]
    exact mul_ne_zero y2 ((γ.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC u0 (.inr u1.ge)).mpr u1)
  · obtain ⟨y, parameter_y_at_least_one, y2⟩ := h1 L S E n l hS e1 e2 (by omega)
    obtain ⟨s, s1, s2⟩ := key hn y parameter_y_at_least_one
    refine ⟨s, s1, fun β h => ?_⟩
    obtain ⟨g, u, -, u1, primrec_snd_unpair, e⟩ := s2 β
    rw [e, vec_mul_matrix_col_expansion β g (.inr u1.ge), primrec_snd_unpair (Finset.mem_filter.mp (e1 h)).1, mul_one, y2 β h]
  · obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := (h2 L S γ n hγ).2 (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y parameter_y_at_least_one
    refine ⟨s, s1, ?_, fun β h h' => ?_⟩
    · obtain ⟨-, u, u0, u1, -, e⟩ := s2 γ
      rw [e, hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (fun h => by simp only [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero, zero_ne_one] at y2) u0, y2, u1, add_zero]
    · obtain ⟨-, u, -, u1, -, e⟩ := s2 β
      rw [e]
      exact β.2.val_mono_valuation_algebraic_properties_3 (by omega) (β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (h_zero_set_cover β h h') (.inr u1.ge))

end bounded_height_framework.scheme_height_bounds.Loc
