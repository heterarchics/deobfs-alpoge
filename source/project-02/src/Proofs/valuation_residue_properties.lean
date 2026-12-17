import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module
open scoped NNReal Classical

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (cl : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := (P.val_eq_zero_iff_nonunit cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem nonzero_valued_implies_nonzero_argument {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.to_fin_conversion a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_alt_zero_maps_to_zero

theorem factorization_implies_property_S : factorization_property_S_statement := by
  intro cl hK L Ω F _ _ _ _ _ b hb _ X S M hM s
  have hV := hM.tocompatible_valuation_axioms
  have K := hK L Ω F b S M.tovaluation_reduction_data_reduced_basis_valuation hb hV
  induction hn : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro ⟨i₁, hi₁⟩ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  by_contra kernel_nonzero
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem s).1 kernel_nonzero
  have side : ∀ x (β : S.dependent_pair_type), M.Over x β → ((M.sp x).1 ∈ s ↔ β.1 ∈ s) := fun x β h => by
    rcases h with h | h <;> rw [h]
    exact ⟨fun h => by simpa only [S.involution_is_identity] using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ h, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat β⟩
  obtain ⟨P₀⟩ := (cl.infinitely_many_valuations_2 L (S.K i₀)).nonempty
  obtain ⟨P₁⟩ := (cl.infinitely_many_valuations_2 L (S.K i₁)).nonempty
  obtain ⟨x₀, hx₀⟩ := hM.is_match_at ⟨i₀, P₀⟩
  obtain ⟨y, hy⟩ := hM.is_match_at ⟨i₁, P₁⟩
  have off : ∀ x (β : S.dependent_pair_type), β.1 ∈ s → M.Over x β → x ≠ x₀ := fun x β hβ h e =>
    hi₀ ((side _ _ hx₀).1 (e ▸ (side _ _ h).2 hβ))
  have hp := y.valuation_uniformizer_val cl.h_val_surjective
  obtain ⟨a₀, h1, h2⟩ := cl.approx_one_extra_reg Ω F {y} x₀ (fun _ => y.frame_K_of_other_place) (fun _ => 2)
    (by simpa using (off y _ hi₁ hy).symm)
  replace h1 := h1 y (by simp)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [zero_sub, y.iff_le_valuation (neg_ne_zero.2 (y.valuation_uniformizer_is_nonzero cl.h_val_surjective)), y.valuation_neg_symmetry cl.valuation_log_index_multiplicative_height_valuation_decompositio] at h1
    omega
  have h3 : y.upper_tail_sup 1 a₀ := by simpa using cl.multiplicative_to_additive_valuation _ _ y 1 _ _ (y.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) (Or.inr hp.ge)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image s (fun i => M.v i a₀) s.toFinite ⟨i₁, hi₁⟩
  obtain ⟨c, hc⟩ := K.scale j a₀ ha₀
  have smul_2 : ∀ (x : valuation_subring_data_reduced_basis_valuation Ω F) m, x.upper_tail_sup m a₀ → x.upper_tail_sup m (c • a₀) := fun x m h => by
    simpa [Algebra.smul_def] using x.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap cl.trivial_on_base c) h
  have int : ∀ i ∈ s, M.v i (c • a₀) ≤ 1 := fun i hi => by
    rw [← hc, K.smul, K.smul]
    exact mul_le_mul_right (hmax i hi) _
  have hO : ∀ β : S.dependent_pair_type, β.1 ∈ s → c • a₀ ∈ M.computable_with_exp_bound β := fun β hβ => ⟨fun x hx => smul_2 x 0 (by
    by_cases h : x = y
    · exact h ▸ y.val_mono_valuation_algebraic_properties_3 (by norm_num) h3
    · exact h2 x (by simpa using h) (off x β hβ hx)), int _ hβ, int _ (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat β hβ)⟩
  have unit : ∀ β : S.dependent_pair_type, β.1 ∈ s → ∀ x, M.Over x β → (M.v β.1 (c • a₀) = 1 ↔ b (x.val (c • a₀)) = 1) := by
    intro β hβ x hx
    obtain ⟨l, hl⟩ := cl.valuation_ring_implies_base_2 L _ (M.red β.1 (c • a₀)) fun P => (hM.value ⟨β.1, P⟩ _ (hO _ hβ)).1
    rw [hb.valuation_eq_one_iff_nonzero ((hM.value β _ (hO _ hβ)).2 x hx), hV.red_ne_zero_iff_val_eq_one (int _ hβ), hl,
      β.2.val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx]
    simp
  have hout : i₁ ∉ {i ∈ s | M.v i (c • a₀) = 1} := fun h => by
    have := (unit ⟨i₁, P₁⟩ hi₁ y hy).1 h.2
    rw [(y.val_eq_zero_iff_nonunit cl (y.val_mono_valuation_algebraic_properties_3 (by norm_num) (smul_2 y 1 h3))).2 (smul_2 y 1 h3)] at this
    simp at this
  refine hout (Set.eq_univ_iff_forall.1 (ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => hout (h hi₁)⟩
    s.toFinite) {i ∈ s | M.v i (c • a₀) = 1} rfl ⟨j, hj, hc⟩ fun β hβ => ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat β hβ.1, ?_⟩) i₁)
  obtain ⟨x, hx⟩ := hM.is_match_at β
  have hx' : M.Over x (S.H_dominates_image β) := hx.symm.imp id fun h => by rw [S.involution_is_identity, h]
  exact (unit _ (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat β hβ.1) x hx').2 ((unit β hβ.1 x hx).1 hβ.2)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
