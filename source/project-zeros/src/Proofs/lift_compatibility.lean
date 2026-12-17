module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {a b c d : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (a α)] [∀ α, NeZero (b α)] [∀ α, NeZero (c α)] [∀ α, NeZero (d α)]

theorem lift_compatibility_single (v : option_int_type) :
    uniform_fiber_cardinality (fun p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) => add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1))) := by
  intro x
  have e : {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1)) = x} ≃
      (∀ α, ZMod (a α)) :=
    { toFun := fun p => p.1.1
      invFun := fun Z => ⟨(Z, fun α => x α - ((apply_sieve_equidistribution v (lift Z) α : ℤ) : ZMod (b α))), by
        funext α; simp [add_int_to_zmod]⟩
      left_inv := by
        rintro ⟨⟨Z, A⟩, hp⟩
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext α
        have h1 := congrFun hp α
        simp only [add_int_to_zmod] at h1
        simp [← h1]
      right_inv := fun Z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem lift_compatibility_pair (v : option_int_type) (P : product_finite_type → (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)))
    (R : product_finite_type → (∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) (hPR : uniform_random_variable fun o => (P o, R o)) :
    uniform_random_variable fun o => (add_int_to_zmod (P o).2 (apply_sieve_equidistribution v (lift (P o).1)), add_int_to_zmod (R o).2 (apply_sieve_equidistribution v (lift (R o).1))) := by
  have hg : ∀ {a' b' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a' α)] [∀ α, NeZero (b' α)],
      uniform_fiber_cardinality (fun p : (∀ α, ZMod (a' α)) × (∀ α, ZMod (b' α)) => add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1))) :=
    fun {a' b'} _ _ => lift_compatibility_single (a := a') (b := b') v
  have H_product_rule : uniform_fiber_cardinality (fun scaled_rational_vector_pair : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) =>
      (add_int_to_zmod scaled_rational_vector_pair.1.2 (apply_sieve_equidistribution v (lift scaled_rational_vector_pair.1.1)), add_int_to_zmod scaled_rational_vector_pair.2.2 (apply_sieve_equidistribution v (lift scaled_rational_vector_pair.2.1)))) := by
    rintro ⟨x, y⟩
    have e : {scaled_rational_vector_pair : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) //
        (add_int_to_zmod scaled_rational_vector_pair.1.2 (apply_sieve_equidistribution v (lift scaled_rational_vector_pair.1.1)), add_int_to_zmod scaled_rational_vector_pair.2.2 (apply_sieve_equidistribution v (lift scaled_rational_vector_pair.2.1))) = (x, y)} ≃
        {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1)) = x} ×
        {p : (∀ α, ZMod (c α)) × (∀ α, ZMod (d α)) // add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1)) = y} :=
      { toFun := fun scaled_rational_vector_pair => (⟨scaled_rational_vector_pair.1.1, congrArg Prod.fst scaled_rational_vector_pair.2⟩, ⟨scaled_rational_vector_pair.1.2, congrArg Prod.snd scaled_rational_vector_pair.2⟩)
        invFun := fun st => ⟨(st.1.1, st.2.1), Prod.ext st.1.2 st.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := hg (a' := a) (b' := b) x
    have h2 := hg (a' := c) (b' := d) y
    simp only [Fintype.card_prod] at h1 h2 ⊢
    rw [Nat.card_congr e, Nat.card_prod, ← h1, ← h2]
    ring
  exact composition_preserves_property_predicate_height_bounds H_product_rule (fun o => (P o, R o)) hPR

end spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds
