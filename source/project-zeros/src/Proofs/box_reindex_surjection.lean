module

public import Proofs.rescale_modulus_reindex

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.box_zmod_reindexing

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

section Blocks

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  [DecidableEq h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ)


variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def reindex_family_by_sum_decomposition {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) : ∀ β, approximation_data_field_sieve_construction w (partition_block e Q β)
  | .inl π => approximation_data_field_sieve_construction.iInf_mem_x fun α => F (inj e π α)
  | .inr i => F (e (Sum.inr i))


theorem product_family_eval_eq_sum {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) :
    (finite_sum_fold F).Y X = span_of_finset_pairwise Finset.univ fun i => (F i).Y X := by
  unfold finite_sum_fold span_of_finset_pairwise
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

omit [DecidableEq σ] [DecidableEq Pl] [DecidableEq h_pl_type] in
theorem sum_reindex_sum_elim {M : Type} [AddCommMonoid M] (f : σ → M) :
    ∑ α, f α = ∑ β : Pl ⊕ h_pl_type, Sum.elim (fun π => ∑ α₂ : auxiliary_type_unit_fin2_or_empty, f (inj e π α₂)) (fun i => f (e (Sum.inr i))) β := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1

theorem box_eval_reindex_eq {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (X : product_finite_type → Box Q)
    (hX : uniform_random_variable X) : (approximation_data_field_sieve_construction.iInf_mem_x F).Y X = (approximation_data_field_sieve_construction.iInf_mem_x (reindex_family_by_sum_decomposition e F)).Y fun o => box_to_family e Q (X o) := by
  have hU := (indep_pi_iff (E := fun α o => X o α)).mp hX
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hU.2 (x := fun α => (F α).Y fun o => X o α)
    fun α => ⟨zero_norm_implies_special_property ((F α).mean _ (hU.1 α)), (F α).fix _ (hU.1 α)⟩
  have boolean_component_weight : ∀ β, (reindex_family_by_sum_decomposition e F β).Y (fun o => box_to_family e Q (X o) β) =
      Sum.elim (fun π => span_of_finset_pairwise Finset.univ fun α₂ : auxiliary_type_unit_fin2_or_empty => (F (inj e π α₂)).Y fun o => X o (inj e π α₂))
        (fun i => (F (e (Sum.inr i))).Y fun o => X o (e (Sum.inr i))) β := by
    rintro (π | i) <;> rfl
  show span_of_finset_pairwise Finset.univ (fun α => (F α).Y fun o => X o α) =
    span_of_finset_pairwise Finset.univ fun β => (reindex_family_by_sum_decomposition e F β).Y fun o => box_to_family e Q (X o) β
  rw [funext boolean_component_weight]
  refine hK.sum_equality_from_pairing (fun α _ => hmem α) ?_ ?_
  · rintro (π | i) _
    · exact additive_combinatorics_sieve.cone_sum_in_cone hK _ fun α₂ _ => hmem _
    · exact hmem _
  · intro z hz
    rw [sum_reindex_sum_elim e]
    refine Finset.sum_congr rfl ?_
    rintro (π | i) _
    · exact (convex_finset_sum_and_digit_independence.pairing_with_sum hK hz fun α₂ _ => hmem _).symm
    · rfl

def box_first_coord_proj (a : ℕ) (Q : σ → ℕ) (π : Pl) (Y : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) : ZMod (e.rescale_modulus a Q (e.up π)) :=
  ((Y (.inl ((), 0))).val : ZMod (e.rescale_modulus a Q (e.up π)))

def zmod_eq_equiv {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : ZMod m ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun y := (y.val : ZMod m)
  left_inv x := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  right_inv y := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

theorem composed_with_equiv {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : uniform_fiber_cardinality f) (g : Δ ≃ Δ') : uniform_fiber_cardinality (g ∘ f) := by
  intro c
  have h1 := hf (g.symm c)
  have h2 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Equiv.eq_symm_apply])
  rw [h2, ← Fintype.card_congr g, h1]

theorem box_proj_surjective (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.rescale_modulus a Q α)] (π : Pl) :
    uniform_fiber_cardinality (box_first_coord_proj e a Q π) := by
  have h : box_first_coord_proj e a Q π = zmod_eq_equiv (inj_equiv e Q a π (Sum.inl ((), 0))).symm ∘ proj (Sum.inl ((), 0)) := rfl
  rw [h]
  exact composed_with_equiv (box_projection_surjective_box_surjectivity_constructions _) _

def box_sum_construction {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q)
    (J' : ∀ α, approximation_data_field_sieve_construction w (ZMod (e.rescale_modulus a Q α))) (h_approx_cond_12 : ∀ π, approximation_data_field_sieve_construction w (ZMod (Q (e.lo π)))) : ∀ β, approximation_data_field_sieve_construction w (box_or_zmod_family_shifted e a Q β)
  | .inl π => add (preimage_2 (box_first_coord_proj e a Q π) (box_proj_surjective e a Q π) (J' (e.up π)))
      (preimage_2 (e₂.box_to_zmod_lo a) (e₂.box_to_zmod_lo_nonzero (coprimality_preserved_under_reindex e ha π)) (h_approx_cond_12 π))
  | .inr i => J' (e (Sum.inr i))


omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] [DecidableEq h_pl_type] in
theorem zmod_val_roundtrip_eq {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    (((x.val : ZMod m)).val : ZMod n) = x := by
  subst h; simp

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] [DecidableEq h_pl_type] in
theorem zmod_val_roundtrip_nat {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    ((x.val : ZMod m)).val = x.val := by
  subst h; simp

theorem box_eval_at_up {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (π : Pl) (x : Box (e.rescale_modulus a Q)) :
    box_first_coord_proj e a Q π (box_to_family_forward e a Q x (.inl π)) = x (e.up π) :=
  zmod_val_roundtrip_eq (inj_equiv e Q a π (.inl ((), 0))) (x (e.up π))

theorem box_second_component_eq {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (π : Pl)
    (x : Box (e.rescale_modulus a Q)) :
    e₂.box_to_zmod_lo a (box_to_family_forward e a Q x (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) = lifted_coordinate_map e a π x := by
  have h1 : ((box_to_family_forward e a Q x (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) (e₂.up ())).val = (x (e.up π)).val :=
    zmod_val_roundtrip_nat (inj_equiv e Q a π (.inl ((), 0))) (x (e.up π))
  have h2 : ((box_to_family_forward e a Q x (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) (e₂.lo ())).val = (x (e.lo π)).val :=
    zmod_val_roundtrip_nat (inj_equiv e Q a π (.inl ((), 1))) (x (e.lo π))
  have h3 : e₂.lifted_coordinate a (box_to_family_forward e a Q x (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) () = e.lifted_coordinate a x π := by
    simp only [root_continuity_and_factorization.lifted_coordinate, h1, h2]
  show ((e₂.lifted_coordinate a (box_to_family_forward e a Q x (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) () : ℕ) : ZMod (Q (e.lo π))) = _
  rw [h3]
  rfl

theorem Y_component_compatibility {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q)
    (J' : ∀ α, approximation_data_field_sieve_construction w (ZMod (e.rescale_modulus a Q α))) (h_approx_cond_12 : ∀ π, approximation_data_field_sieve_construction w (ZMod (Q (e.lo π)))) (X' : product_finite_type → Box (e.rescale_modulus a Q))
    (hX' : uniform_random_variable X') : (encoding_sum_construction e ha J' h_approx_cond_12).Y X' = (approximation_data_field_sieve_construction.iInf_mem_x (box_sum_construction e ha J' h_approx_cond_12)).Y fun o => box_to_family_forward e a Q (X' o) := by
  have hW : uniform_random_variable fun o => box_to_family_forward e a Q (X' o) := composition_preserves_property_predicate_height_bounds (probabilistic_independence_bounds.equiv_is_valid (box_family_equiv e a Q)) X' hX'
  have hU := (indep_pi_iff (E := fun β o => box_to_family_forward e a Q (X' o) β)).mp hW
  set x : Pl ⊕ h_pl_type → w.A.M.F := fun β => (box_sum_construction e ha J' h_approx_cond_12 β).Y fun o => box_to_family_forward e a Q (X' o) β with hx
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hU.2 (x := x)
    fun β => ⟨zero_norm_implies_special_property ((box_sum_construction e ha J' h_approx_cond_12 β).mean _ (hU.1 β)), (box_sum_construction e ha J' h_approx_cond_12 β).fix _ (hU.1 β)⟩
  have intertwining_structured_decomposition_partition_3 : ∀ π, (add (preimage_2 (proj (e.up π)) (box_projection_surjective_box_surjectivity_constructions _) (J' (e.up π)))
      (preimage_2 (lifted_coordinate_map e a π) (lifted_coordinate_surjective e ha π) (h_approx_cond_12 π))).Y X' = x (.inl π) := by
    intro π
    show (J' (e.up π)).Y (fun o => X' o (e.up π)) ⊞₂ (h_approx_cond_12 π).Y (fun o => lifted_coordinate_map e a π (X' o)) =
      (J' (e.up π)).Y (fun o => box_first_coord_proj e a Q π (box_to_family_forward e a Q (X' o) (.inl π))) ⊞₂
        (h_approx_cond_12 π).Y (fun o => e₂.box_to_zmod_lo a (box_to_family_forward e a Q (X' o) (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))))
    simp only [box_eval_at_up, box_second_component_eq]
  have hA : span_of_finset_pairwise Finset.univ (fun π => x (.inl π)) ∈ K := additive_combinatorics_sieve.cone_sum_in_cone hK _ fun π _ => hmem _
  have hB : span_of_finset_pairwise Finset.univ (fun i => x (.inr i)) ∈ K := additive_combinatorics_sieve.cone_sum_in_cone hK _ fun i _ => hmem _
  have h2 := probabilistic_independence_bounds.fin_two_sum_eq_pair_add ![span_of_finset_pairwise Finset.univ (fun π => x (.inl π)), span_of_finset_pairwise Finset.univ (fun i => x (.inr i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  calc (encoding_sum_construction e ha J' h_approx_cond_12).Y X'
      = span_of_finset_pairwise Finset.univ (fun π => x (.inl π)) ⊞₂ span_of_finset_pairwise Finset.univ (fun i => x (.inr i)) := by
        show (finite_sum_fold _).Y X' ⊞₂ (finite_sum_fold _).Y X' = _
        rw [product_family_eval_eq_sum, product_family_eval_eq_sum]
        congr 1
        · congr 1
          funext π
          exact intertwining_structured_decomposition_partition_3 π
    _ = span_of_finset_pairwise Finset.univ x := by
        rw [← h2]
        refine hK.sum_equality_from_pairing ?_ (fun β _ => hmem β) ?_
        · intro j _
          fin_cases j
          · exact hA
          · exact hB
        · intro z hz
          rw [Fin.sum_univ_two, Fintype.sum_sum_type]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [convex_finset_sum_and_digit_independence.pairing_with_sum hK hz fun π _ => hmem _, convex_finset_sum_and_digit_independence.pairing_with_sum hK hz fun i _ => hmem _]


end Blocks

end spectral_character_approximation.box_zmod_reindexing
