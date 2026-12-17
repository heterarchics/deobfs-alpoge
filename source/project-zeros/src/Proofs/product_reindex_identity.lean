module

public import Proofs.sieve_predicate_ops
public import Proofs.product_bounded_by_sqrt_sum
public import Proofs.finite_sum_convex_fubini
public import Proofs.pairwise_independence_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

theorem product_index_reindexing {Γ : Fin N × σ → Type} [∀ p, Fintype (Γ p)] (G : ∀ p, approximation_data_field_sieve_construction w (Γ p))
    (Z : product_finite_type → ∀ p, Γ p) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    (approximation_data_field_sieve_construction.iInf_mem_x G).Y Z = (approximation_data_field_sieve_construction.iInf_mem_x fun i : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α : σ => G (i, α)).Y fun o i α => Z o (i, α) := by
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun p o => Z o p)).mp one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hI (x := fun p => (G p).Y fun o => Z o p)
    fun p => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((G p).mean _ (hU p)), (G p).fix _ (hU p)⟩
  show span_of_finset_pairwise Finset.univ (fun p => (G p).Y fun o => Z o p) =
    span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ fun α => (G (i, α)).Y fun o => Z o (i, α)
  have hswap := injective_reindex_sum hK (fun p => (G p).Y fun o => Z o p) hmem
    (Prod.swap : σ × Fin N → Fin N × σ) Finset.univ fun i _ j _ h => Prod.swap_injective h
  rw [Finset.image_univ_of_surjective Prod.swap_surjective] at hswap
  exact hswap.symm.trans (finite_sum_fubini hK (fun k : σ × Fin N => (G k.swap).Y fun o => Z o k.swap)
    fun k => hmem _)

theorem sqrt_sum_of_squares_identity (N c : ℕ) {e : ℝ} (h0 : 0 ≤ e * Real.sqrt c) :
    Real.sqrt (∑ _i : Fin N, (e * Real.sqrt c) ^ 2) = e * Real.sqrt ((N * c : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem box_condition_product_reindex {sc : sieve_parameter_context} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : approximation_data_field_sieve_construction w (Box q)}
    {lo U δ : ℝ} (hN1 : 1 ≤ N) (hA : zmod_equidistribution_main.lwe_rounding_error_bound sc p y lo U δ) :
    zmod_equidistribution_main.lwe_rounding_error_bound sc (fun r : Fin N × σ => p r.2) (lift_box_to_sum N y) lo U δ := by
  intro Q _ hQ log_p_le_bound J
  have card_bound_10 : (Fintype.card (Fin N × σ) : ℝ) = ((N * Fintype.card σ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hi : ∀ i : Fin N, Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J (i, α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y
      (δ * Real.sqrt (Fintype.card σ)) := fun i =>
    hA (fun α => Q (i, α)) (fun α => hQ (i, α)) (fun α => log_p_le_bound (i, α)) fun α => J (i, α)
  have hpi := product_leq_sqrt_sum_sq.le_pi_root_sum_square hi
  refine ⟨fun d => (Equiv.addRight fun r => ((d r).val : ZMod (Q r))).bijective, ?_⟩
  intro A X h_mul_le_16
  let e : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ i : Fin N, ∀ α : σ, ZMod (Q (i, α))) × (Fin N → Box q)) :=
    { toFun := fun V => (fun i α => V.1 (i, α), fun i α => V.2 (i, α))
      invFun := fun W => (fun r => W.1 r.1 r.2, fun r => W.2 r.1 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      (∀ i : Fin N, (∀ α : σ, ZMod (Q (i, α))) × Box q) :=
    { toFun := fun V i => (fun α => V.1 (i, α), fun α => V.2 (i, α))
      invFun := fun W => (fun r => (W r.1).1 r.2, fun r => (W r.1).2 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) :=
    { toFun := fun V => (V.1 + fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      invFun := fun V => (V.1 - fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      left_inv := fun V => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun V => Prod.ext (sub_add_cancel _ _) rfl }
  have lex_value_group : uniform_random_variable A := indep_fst (E := A) (E' := X) h_mul_le_16
  have hact : uniform_random_variable fun o => zmod_shift_add (A o) (X o) := indep_fst (E' := X) (indep_equiv_map h_mul_le_16 g)
  have h_pos_zero_two := ((indep_pi_iff (E := fun i o => ((fun α => A o (i, α)), fun α => X o (i, α)))).mp
    (indep_equiv_map h_mul_le_16 e₂)).1 ⟨0, hN1⟩
  have h0 : 0 ≤ δ * Real.sqrt (Fintype.card σ) := dist_nonneg.trans ((hi ⟨0, hN1⟩).2 _ _ h_pos_zero_two)
  have key := hpi.2 (fun o i α => A o (i, α)) (fun o => box_finite_product_slice N (X o)) (indep_equiv_map h_mul_le_16 e)
  rw [product_index_reindexing _ A lex_value_group, product_index_reindexing _ (fun o => zmod_shift_add (A o) (X o)) hact]
  exact key.trans_eq ((sqrt_sum_of_squares_identity N _ h0).trans (by rw [card_bound_10]))

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
