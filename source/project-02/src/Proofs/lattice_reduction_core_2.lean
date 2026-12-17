import Proofs.pushforward_finsupp

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem prop_g_holds_lattice_reduction_core : prop_g_lattice_reduction_core := by
  intro cl convolution_shift_identity_witt_vector_measure L ι _ S n z Y π D e r q hn hY hG ap hD he hq
  obtain ⟨-, curry_pair, ge, -, -, sec, -⟩ := convolution_shift_identity_witt_vector_measure.skel L S
  have sh : ∀ β ∈ S.count_in_N, ∀ i f, Y.G β (i - n) f → β.2.upper_tail_sup i (f β.1 * S.gen β ^ n) := fun β hβ i f h => by
    refine β.2.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) (β.2.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((hG _ _ _).1 h) (Or.inr le_rfl))
    rw [β.2.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio (ge β).1, (ge β).2, curry_pair, if_pos hβ]
    ring
  have s0 : ∀ β ∈ S.count_in_N, ∀ f, Y.G β (-n) f → β.2.upper_tail_sup 0 (f β.1 * S.gen β ^ n) := fun β hβ f h =>
    sh β hβ 0 f (by simpa using h)
  let Γ : Submodule L (∀ i, S.K i) :=
    { carrier := {f | (∀ β ∈ S.count_in_N, Y.G β (-n) f) ∧ ∀ β ∈ S.count_in_N,
        β.2.val (f β.1 * S.gen β ^ n) = (-1) ^ n * (S.H_dominates_image β).2.val (f (S.H_dominates_image β).1 * S.gen (S.H_dominates_image β) ^ n)}
      zero_mem' := ⟨fun _ _ _ _ => map_zero _, fun β _ => by
        simp [(valuation_subring_data_reduced_basis_valuation.val_eq_zero_iff_nonunit _ cl (valuation_subring_data_reduced_basis_valuation.zero_base_valuation_arithmetic_laurent_series _ 0)).2 (valuation_subring_data_reduced_basis_valuation.zero_base_valuation_arithmetic_laurent_series _ 1)]⟩
      add_mem' := fun {f g} hf hg => ⟨fun β hβ l hl => by rw [map_add, hf.1 β hβ l hl, hg.1 β hβ l hl, add_zero],
        fun β hβ => by
          have a := fun γ hγ => valuation_subring_data_reduced_basis_valuation.val_add_height_bound_valuation_framework _ cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx (s0 γ hγ f (hf.1 γ hγ))
            (s0 γ hγ g (hg.1 γ hγ))
          rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, a β hβ, a _ (S.action_membership_equiv.2 hβ), hf.2 β hβ, hg.2 β hβ,
            mul_add]⟩
      smul_mem' := fun c f hf => ⟨fun β hβ l hl => by rw [map_smul, hf.1 β hβ l hl, smul_zero], fun β hβ => by
        have a := fun γ hγ => valuation_subring_data_reduced_basis_valuation.smul_fst_commutes _ cl c (s0 γ hγ f (hf.1 γ hγ))
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, a β hβ, a _ (S.action_membership_equiv.2 hβ),
          hf.2 β hβ, mul_left_comm]⟩ }
  have mem : ∀ (E : ∀ i, divisor_data L (S.K i)) f, (∀ β ∈ S.count_in_N, E β.1 β.2 = 0) →
      (f ∈ S.poly_degree_bound_structure n E ↔ f ∈ Γ ∧ ∀ β ∉ S.count_in_N, Y.G β (-E β.1 β.2) f) := fun E f hE => by
    rw [sec n E f hE]
    simp only [frame_R_characterization cl, Finsupp.add_apply, Finsupp.smul_apply, curry_pair]
    refine ⟨fun h => ⟨⟨fun β hβ => (hG _ _ _).2 ?_, h.2⟩, fun β hβ => (hG _ _ _).2 ?_⟩, fun h => ⟨fun i P => ?_, h.1.2⟩⟩
    · simpa [hβ, hE β hβ] using h.1 β.1 β.2
    · simpa [hβ] using h.1 β.1 β.2
    · split_ifs with c
      · simpa [hE _ c] using (hG _ _ _).1 (h.1.1 _ c)
      · simpa using (hG _ _ _).1 (h.2 _ c)
  refine ⟨Γ, hn, hD.1, hD.2.1, fun f h => ⟨fun β hβ l hl => h β hβ l (by omega), fun β hβ => ?_⟩, fun f h => h.1, hq.1,
    fun f => by simpa [hq.2] using mem 0 f (by simp), fun x hx j => ?_, fun v => ?_⟩
  · have a := fun γ hγ => (valuation_subring_data_reduced_basis_valuation.val_eq_zero_iff_nonunit _ cl (valuation_subring_data_reduced_basis_valuation.val_mono_valuation_algebraic_properties_3 _ zero_le_one (sh γ hγ 1 f (h γ hγ)))).2
      (sh γ hγ 1 f (h γ hγ))
    rw [a β hβ, a _ (S.action_membership_equiv.2 hβ), mul_zero]
  · obtain ⟨h1, h2⟩ := (mem _ _ fun β hβ => by
      rw [push_single_eval, if_neg fun c : π x = β => hD.2.1 x hx (c ▸ hβ)]).1 (he x hx j).1
    refine ⟨h1, fun β hβ i => ?_⟩
    by_cases h : β = π x
    · simp [h, hY, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact h2 β hβ _ (by rw [push_single_eval, if_neg (Ne.symm h), neg_index_shift]; omega)
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.dependent_pair_type) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by convert hQ y.1.1)⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
