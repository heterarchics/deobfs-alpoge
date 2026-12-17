module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.fiber_partition_decomp
public import Proofs.group_action_distance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.twist_pair_equivalence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

omit [Fintype Φ] [DecidableEq Φ] in
theorem option_int_apply_is_additive (v : option_int_type) (x y : Φ × Fin (r + 1) → ℤ) :
    apply_sieve_equidistribution v (x + y) = apply_sieve_equidistribution v x + apply_sieve_equidistribution v y := by
  funext p
  cases v with
  | none => rfl
  | some s =>
    change (binomial_lower_triangular_matrix r s).mulVec ((fun l => x (p.1, l)) + fun l => y (p.1, l)) p.2 = _
    rw [Matrix.mulVec_add]
    rfl

def twist_pair_by_transfer (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (γ : Γ) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (add_int_to_zmod p.1 (T γ), add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1) - apply_sieve_equidistribution v (lift (add_int_to_zmod p.1 (T γ)))))

omit [DecidableEq Φ] [Fintype Γ] in
theorem twist_pair_bijective (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) (γ : Γ) :
    Function.Bijective fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => twist_pair_by_transfer v T p γ := by
  rw [← Finite.injective_iff_bijective]
  rintro ⟨Z₁, A₁⟩ ⟨Z₂, A₂⟩ h
  simp only [twist_pair_by_transfer, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have one_point_weighted_sum_probabilistic_independence_bounds : Z₁ = Z₂ := by
    funext α
    have := congrFun h1 α
    simpa [add_int_to_zmod] using this
  subst one_point_weighted_sum_probabilistic_independence_bounds
  refine Prod.ext rfl ?_
  funext α
  have := congrFun h2 α
  simpa [add_int_to_zmod] using this

def pred_B (v : option_int_type) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : ∀ α, ZMod (q α) :=
  add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1))

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [Fintype Γ] in
theorem twist_preserves_extracted_second (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) : pred_B v (twist_pair_by_transfer v T p γ) = pred_B v p := by
  funext α
  simp only [pred_B, twist_pair_by_transfer, add_int_to_zmod, Pi.sub_apply]
  push_cast
  ring

def shift_equiv_twist_pair_equivalence (v : option_int_type) :
    ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ≃ ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  toFun p := (p.1, add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1)))
  invFun p := (p.1, add_int_to_zmod p.2 (-apply_sieve_equidistribution v (lift p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [add_int_to_zmod]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext α
    simp [add_int_to_zmod]

theorem compose_preserves_nonvanishing (v : option_int_type) (X : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : uniform_random_variable X) :
    uniform_random_variable fun o => pred_B v (X o) :=
  composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ (composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (shift_equiv_twist_pair_equivalence v)) X hX)

def lift_nonvanishing_to_product (v : option_int_type) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) : approximation_data_field_sieve_construction w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :=
  Y.preimage_2 (pred_B v) (compose_preserves_nonvanishing v)

theorem twist_lipschitz_bound (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    Le (twist_pair_by_transfer v T) (lift_nonvanishing_to_product (q' := q') v Y) (zero_2 : approximation_data_field_sieve_construction w Γ) 0 := by
  refine ⟨twist_pair_bijective v T, fun A X _ => ?_⟩
  have e : (fun o => pred_B v (twist_pair_by_transfer v T (A o) (X o))) = fun o => pred_B v (A o) :=
    funext fun o => twist_preserves_extracted_second v T (A o) (X o)
  change dist (Y.Y (fun o => pred_B v (A o)) ⊞₂ _) (Y.Y (fun o => pred_B v (twist_pair_by_transfer v T (A o) (X o))) ⊞₂ _) ≤ 0
  rw [e, dist_self]

def correction_function (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) (p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (γ : Γ) :
    Φ × Fin (r + 1) → ℤ :=
  apply_sieve_equidistribution v (lift p.1) - apply_sieve_equidistribution v (lift (add_int_to_zmod p.1 (T γ))) + apply_sieve_equidistribution v (T γ)

end spectral_character_approximation.sieve_equidistribution.twist_pair_equivalence
