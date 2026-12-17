module

public import Proofs.shear_matrix_equidistribution
public import Proofs.additive_combinatorics_sieve
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem box_y_sum_pi_equiv_prod_pi {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, approximation_data_field_sieve_construction w (ZMod (Q s)))
    (X : product_finite_type → ∀ s, ZMod (Q s)) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inl i)) (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) = (approximation_data_field_sieve_construction.iInf_mem_x F).Y X := by
  have hZ' := (indep_pi_iff (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := finite_sum_sum_type_decompose hK hmem
  have hL : (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inl i)) (approximation_data_field_sieve_construction.iInf_mem_x fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) =
      span_of_finset_pairwise Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        span_of_finset_pairwise Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (approximation_data_field_sieve_construction.iInf_mem_x F).Y X = span_of_finset_pairwise Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit]

theorem pairing_is_injective {Q q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (q s)] :
    uniform_fiber_cardinality (fun z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) => zmod_shift_add z.1 z.2) := by
  intro c
  have e : {z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) // zmod_shift_add z.1 z.2 = c} ≃ (∀ s, ZMod (q s)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun s => c s - ((b s).val : ZMod (Q s)), b), by
        funext s; simp [zmod_shift_add]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext s; simp [zmod_shift_add]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

instance nezero_sum_elim_product_sum_tower_bounds {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem box_le_transfer {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)]
    (F : ∀ s, approximation_data_field_sieve_construction w (ZMod (Q s))) (y : approximation_data_field_sieve_construction w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) {δ : ℝ}
    (h : Le (fun (b : (∀ α, ZMod (Q (Sum.inl α))) × (∀ α, ZMod (Q (Sum.inr α))))
        (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zmod_shift_add b.1 d.1, zmod_shift_add b.2 d.2))
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inl α)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inr α))) y δ) :
    Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x F)
      (preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (probabilistic_independence_bounds.equiv_is_valid _) y) δ := by
  obtain ⟨-, hle⟩ := h
  refine ⟨fun d => ?_, fun A X h_mul_le_16 => ?_⟩
  · have e : (fun a : (∀ s, ZMod (Q s)) => zmod_shift_add a d) =
        ⇑(Equiv.addRight (fun s => ((d s).val : ZMod (Q s)))) := by
      funext a; rfl
    exact e ▸ Equiv.bijective _
  · have hU : uniform_random_variable (fun o => ((Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o),
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o))) :=
      composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.prodCongr (Equiv.sumPiEquivProdPi fun s => ZMod (Q s))
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)))) _ h_mul_le_16
    have key := hle (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o))
      (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) hU
    have hA : uniform_random_variable A := composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ h_mul_le_16
    have hA' : uniform_random_variable (fun o => zmod_shift_add (A o) (X o)) :=
      composition_preserves_property_predicate_height_bounds (pairing_is_injective (Q := Q) (q := Sum.elim q q')) _ h_mul_le_16
    rw [← box_y_sum_pi_equiv_prod_pi F A hA, ← box_y_sum_pi_equiv_prod_pi F (fun o => zmod_shift_add (A o) (X o)) hA']
    exact key

end spectral_character_approximation.product_sum_tower_bounds
