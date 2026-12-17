import Proofs.valuation_reduction_bounds
import Proofs.valuation_scaling_properties
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem hypotheses_implies_solution_conditions_holds : hypotheses_implies_solution_conditions := by
  intro hC L _ S
  have inj : ∀ i, Function.Injective fun P : valuation_subring_data_reduced_basis_valuation L (S.K i) => (⟨i, P⟩ : S.dependent_pair_type) := fun i _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2
  have curry_pair : ∀ i P, S.indicator_divisor i P = if ⟨i, P⟩ ∈ S.count_in_N then 1 else 0 := fun i P =>
    divisor_data.finite_support_sum_eval _ ((S.count_in_N.preimage _ (inj i).injOn).finite_toSet.subset fun Q h => by simpa using h) P
  have ge : ∀ β, S.gen β ≠ 0 ∧ β.2.to_fin_conversion (S.gen β) = (S.X β.1).K β.2 + S.indicator_divisor β.1 β.2 := fun β => by
    have p1 := β.2.valuation_uniformizer_val hC.h_val_surjective
    have p0 := β.2.valuation_uniformizer_is_nonzero hC.h_val_surjective
    obtain ⟨d0, d1⟩ := (S.X β.1).frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula β.2 p1
    rw [galois_frame_structure.gen, curry_pair, d1]
    split_ifs
    · exact ⟨div_ne_zero p0 d0, by rw [β.2.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio p0 d0, p1]; ring⟩
    · exact ⟨div_ne_zero one_ne_zero d0, by rw [β.2.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio one_ne_zero d0, β.2.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]; ring⟩
  refine ⟨fun i => ?_, curry_pair, ge, fun n E q hE => ?_⟩
  · rw [galois_frame_structure.d, divisor_data.add_is_additive, hC.rank_formula_3, divisor_data.degree_2, Finsupp.sum_of_support_subset _
      (s := S.count_in_N.preimage _ (inj i).injOn) (fun P h => by simpa [curry_pair] using h) _ fun _ _ => rfl,
      Finset.sum_congr rfl fun P h => (curry_pair i P).trans (if_pos (Finset.mem_preimage.mp h)), Finset.sum_const,
      Finset.card_preimage, nsmul_one, galois_frame_structure.val]
    congr 3
    exact Finset.filter_congr fun β _ => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨β.2, rfl⟩⟩
  have reg : ∀ {q : ∀ i, S.K i}, (∀ i, q i ∈ (S.X i).R n (n • S.indicator_divisor i + E i)) → ∀ β ∈ S.count_in_N,
      β.2.upper_tail_sup 0 (q β.1 * S.gen β ^ n) := fun h β hβ => by
    have := β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hC.valuation_ring_membership _ _ _ _).mp (h β.1) β.2) (.inr (le_refl (β.2.to_fin_conversion (S.gen β ^ n))))
    rw [β.2.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (ge β).1, (ge β).2] at this
    simpa [hE β hβ, mul_add] using this
  let U : Submodule L (∀ i, S.K i) :=
    { carrier := {q | (∀ i, q i ∈ (S.X i).R n (n • S.indicator_divisor i + E i)) ∧ ∀ β ∈ S.count_in_N,
        β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * S.gen (S.H_dominates_image β) ^ n)}
      add_mem' := fun h h' => ⟨fun i => add_mem (h.1 i) (h'.1 i), fun β hβ => by
        have va := fun γ hγ => valuation_subring_data_reduced_basis_valuation.val_add_height_bound_valuation_framework _ hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (reg h.1 γ hγ) (reg h'.1 γ hγ)
        rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, va β hβ, va _ (S.action_membership_equiv.mpr hβ), h.2 β hβ,
          h'.2 β hβ, mul_add]⟩
      zero_mem' := ⟨fun i => zero_mem _, fun β _ => by
        have z := fun γ : S.dependent_pair_type => (γ.2.val_eq_zero_iff_nonunit hC (.inl rfl)).mpr (.inl rfl)
        simp [z]⟩
      smul_mem' := fun c _ h => ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun β hβ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, valuation_subring_data_reduced_basis_valuation.smul_fst_commutes _ hC c (reg h.1 β hβ),
          valuation_subring_data_reduced_basis_valuation.smul_fst_commutes _ hC c (reg h.1 _ (S.action_membership_equiv.mpr hβ)), h.2 β hβ, mul_left_comm]⟩ }
  exact SetLike.ext_iff.mp (Submodule.span_eq U) q

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
