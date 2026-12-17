module
public import Proofs.valuation_height_bound_2
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations.pair_nonvanishing_indexed_family
open Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem approximant_is_algebraic {τ L : Type} [Field L] [CharZero L] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : L} (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, h_alg_indep_apply⟩ := hx
  have hn : ¬AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_alg_indep_apply
  rw [hy.option_iff_transcendental] at hn
  exact IntermediateField.isAlgebraic_adjoin_iff.2 (not_not.1 hn)

private theorem derivation_vanishes_on_special_element {τ L M : Type} [Field L] [CharZero L] [Field M] [CharZero M] [Algebra L M] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (D : Derivation ℚ L M) (hD : ∀ i, D (y i) = 0) {g : ℕ} {x : L}
    (hx : bounded_dependence_with_constant g y x) : D x = 0 :=
  derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (by rintro _ ⟨i, rfl⟩; exact hD i) (approximant_is_algebraic hy hx)

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} {g : ℕ}

theorem phi_cardinality_equality (hΦ : Φ.setup_satisfies_conditions g c U T) : Φ.n = T.card := by
  classical
  obtain ⟨hgen, -, -, -, boolean_component_weight, hc, hξ⟩ := hΦ
  have hinj : ∀ D : Derivation k K K, (∀ t : T, D (ξ t) = 0) → D = 0 := by
    intro D hD
    have h_in_support_2 : ∀ l, D (ξ l) = 0 := fun l =>
      derivation_vanishes_on_special_element (M := K) boolean_component_weight (D.restrictScalars ℚ) (by
        rintro (j | t)
        · exact D.map_algebraMap (c j)
        · exact hD t) (hξ l).1
    ext x
    have hx : x ∈ IntermediateField.adjoin k (Set.range ξ) := Φ.adjoin ▸ IntermediateField.mem_top
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (by rintro _ ⟨l, rfl⟩; exact h_in_support_2 l)
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range ξ)))
  have h_matrix_identity_2 : ∀ t : T, ∃ D : Derivation k K K, ∀ s : T, D (ξ s) = if s = t then 1 else 0 := by
    intro t
    obtain ⟨δ, hδ⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (E := ℚ) (C := K) (K := K) boolean_component_weight
      fun a => if a = Sum.inr t then 1 else 0
    have hU : ∀ j : U, (δ.compAlgebraMap k) (c j) = 0 := fun j => by
      simpa [vars_avoiding_subgroup, Derivation.compAlgebraMap_apply] using hδ (Sum.inl j)
    have hcU : AlgebraicIndependent ℚ fun j : U => c j :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ k K) (boolean_component_weight.comp Sum.inl Sum.inl_injective)
    have cubic_diophantine_bound_for_helper_fn : ∀ j, (δ.compAlgebraMap k) (c j) = 0 := fun j => derivation_vanishes_on_special_element (M := K) hcU _ hU (hc j)
    obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := k) (K := K) δ fun f => by
      have hf : f ∈ gen c := hgen ▸ IntermediateField.mem_top
      simpa [Derivation.compAlgebraMap_apply] using derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure
        (δ.compAlgebraMap k) (by rintro _ ⟨j, rfl⟩; exact cubic_diophantine_bound_for_helper_fn j) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
    refine ⟨D, fun s => ?_⟩
    rw [hD]
    simpa [vars_avoiding_subgroup] using hδ (Sum.inr s)
  choose δ hδ using h_matrix_identity_2
  let φ : Derivation k K K →ₗ[K] (T → K) :=
    { toFun := fun D t => D (ξ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun D hD => hinj D fun t => congrFun hD t
  have hli : LinearIndependent K δ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha t
    have h := congrArg (fun D : Derivation k K K => D (ξ t)) ha
    simpa [Finset.sum_apply, hδ] using h
  have : Module.Finite K (Derivation k K K) := Module.Finite.of_basis Φ.D
  have hn : finrank K (Derivation k K K) = Φ.n := by simpa using finrank_eq_card_basis Φ.D
  have hle := LinearMap.finrank_le_finrank_of_injective hφ
  have independent_on_Z := hli.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle independent_on_Z
  omega

end valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations.pair_nonvanishing_indexed_family
