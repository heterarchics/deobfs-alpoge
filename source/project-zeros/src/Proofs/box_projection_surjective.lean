module
public import Proofs.sieve_reindex_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.partition_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

variable {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem surjective_product_map_surjective {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    (φ : G →+ K) (hφ : Function.Surjective φ) : uniform_fiber_cardinality φ := by
  intro c
  obtain ⟨a₀, rfl⟩ := hφ c
  have e1 : {a // φ a = φ a₀} ≃ φ.ker :=
    { toFun := fun a => ⟨a.1 - a₀, by simp [AddMonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨k.1 + a₀, by
        have hk : φ k.1 = 0 := k.2
        simp [hk]⟩
      left_inv := fun a => by simp
      right_inv := fun k => by simp }
  have e2 := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [Nat.card_congr e1, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_congr e2, mul_comm,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card]

theorem box_projection_surjective_partition_equidistribution (π : Pl) {Q : σ → ℕ} :
    Function.Surjective fun (x : Box Q) (i : Fin 2) => x (index_pair_from_pi e π i) := by
  classical
  intro y
  let p : σ → Prop := fun α => α ∈ Set.range (index_pair_from_pi e π)
  let g : ∀ a : Subtype p, ZMod (Q a) :=
    Equiv.piCongrLeft (fun b : Subtype p => ZMod (Q b)) (Equiv.ofInjective _ (index_pair_injective_partition_equidistribution e π)) y
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun α => ZMod (Q α))).symm (g, 0), ?_⟩
  funext i
  have hi : p (index_pair_from_pi e π i) := ⟨i, rfl⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, g]
  exact Equiv.piCongrLeft_apply_apply (fun b : Subtype p => ZMod (Q b))
    (Equiv.ofInjective _ (index_pair_injective_partition_equidistribution e π)) y i

theorem partition_preserves_property {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] {B' : product_finite_type → Box Q} {Z : product_finite_type → Box N}
    (h : uniform_random_variable (shifted_pair B' Z)) (π : Pl) :
    uniform_random_variable (shifted_pair (fun o i => B' o (index_pair_from_pi e π i)) (fun o i => Z o (index_pair_from_pi e π i))) := by
  let φ : Box Q × Box N →+ (∀ i : Fin 2, ZMod (Q (index_pair_from_pi e π i))) × (∀ i : Fin 2, ZMod (N (index_pair_from_pi e π i))) :=
    { toFun := fun x => (fun i => x.1 (index_pair_from_pi e π i), fun i => x.2 (index_pair_from_pi e π i))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := box_projection_surjective_partition_equidistribution e π (Q := Q) y.1
    obtain ⟨b, hb⟩ := box_projection_surjective_partition_equidistribution e π (Q := N) y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact matrix_word_data.composition_preserves_property_predicate_height_bounds (surjective_product_map_surjective φ hφ) _ h

end spectral_character_approximation.global_zeta_properties.partition_equidistribution
