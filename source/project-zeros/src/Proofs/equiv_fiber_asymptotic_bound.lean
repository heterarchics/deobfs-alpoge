module

public import Proofs.galois_sieve_bound

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open scoped NNReal

namespace fintype_equiv_invariance

theorem nodup_lists_equiv {α β : Type} (l : List α) (l' : List β) (hl : l.Nodup) (hl' : l'.Nodup)
    (hm : ∀ a, a ∈ l) (hm' : ∀ b, b ∈ l') (hlen : l.length = l'.length) :
    ∃ f : α ≃ β, l' = l.map f := by
  classical
  let e₁ := List.Nodup.getEquivOfForallMemList l hl hm
  let e₂ := List.Nodup.getEquivOfForallMemList l' hl' hm'
  refine ⟨e₁.symm.trans ((finCongr hlen).trans e₂), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  have hi : i < l.length := hlen ▸ h₁
  have k : e₁.symm l[i] = ⟨i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [e₁]
  simp [k, e₂]

theorem fintype_fin_equiv (ν : Type) [Fintype ν] :
    ∃ f : Fin (Fintype.card ν) ≃ ν,
      (Finset.univ : Finset ν).toList = (Finset.univ : Finset (Fin (Fintype.card ν))).toList.map f :=
  nodup_lists_equiv _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.2 (Finset.mem_univ _)) (fun _ => Finset.mem_toList.2 (Finset.mem_univ _))
    (by simp [Finset.length_toList])

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equiv_invariance (w : main_construction_data_additive_combinatorics_sieve L) {σ τ : Type} [Fintype σ] [Fintype τ] (f : τ ≃ σ)
    (hf : (Finset.univ : Finset σ).toList = (Finset.univ : Finset τ).toList.map f) {sc : sieve_parameter_context}
    {q : ℕ} [NeZero q] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.valuation_lifting sc ((fun _ => q) α) (a α)) (X : ∀ α : σ, product_finite_type → vec_mod_q w.D ((fun _ => q) α)) :
    w.product_over_indexed_galois_families J X = w.product_over_indexed_galois_families (fun β => J (f β)) (fun β => X (f β)) := by
  unfold main_construction_data_additive_combinatorics_sieve.product_over_indexed_galois_families span_of_finset_pairwise
  rw [hf, List.map_map]
  rfl

end fintype_equiv_invariance

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
noncomputable def fiber_sum_definition_prime_sum_bounded_measurable {ν β : Type} [Fintype ν] (η : ℝ) (block_diagonal_matrix_house_bound_infrastructure : ν → β) (start : ν → ℕ)
    (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : β) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ n ∈ Finset.univ.filter (fun n => block_diagonal_matrix_house_bound_infrastructure n = b), stepped_function_value η (fun j => (ψ n τ j : ℝ)) (start n) u

open Classical in
theorem main_asymptotic_bound_prime_sum_bounded_measurable (hl : fiber_decomposition_bound_statement L) (w₀ : main_construction_data_additive_combinatorics_sieve L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ 1 / 10) :
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L), w.tomasking_structure = w₀.tomasking_structure → ∀ (sc : sieve_parameter_context) (h : ℝ), galois_siegel_lemma_conditions w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (ν β : Type) [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] (block_diagonal_matrix_house_bound_infrastructure : ν → β),
      (Fintype.card ν : ℝ) ≤ x ^ a → (Fintype.card β : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun n => block_diagonal_matrix_house_bound_infrastructure n = b).card : ℝ) ≤ x) →
    ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ n n', n ≠ n' → block_diagonal_matrix_house_bound_infrastructure n = block_diagonal_matrix_house_bound_infrastructure n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β₀ < start n' * η ∨ (start n' : ℝ) * η + β₀ < start n * η) →
    ∀ D : ℝ, ∀ J : ∀ n : ν, w.valuation_lifting sc ((fun _ => q) n) fun τ' =>
        grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index K (start n) (ψ n τ'))) h η,
      large_sieve_condition w J (x ^ a) D (x ^ (-A)) →
      ∑ b, prime_expansion_integral (arith_frob_density L) K₀ (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) +
          ∑ b, (weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) *
              top_val (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b)) +
          C * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
          Fintype.card β / Real.sqrt x := by
  obtain ⟨K₀, C, A, h_witness_30⟩ := hl w₀ β₀ hβ₀ hβ₁
  refine ⟨K₀, C, A, fun a => ?_⟩
  obtain ⟨c, hc⟩ := h_witness_30 a
  refine ⟨c, fun B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc B
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ K hK w hw sc h hS q _ hq₁ hq₂ ν β _ _ _ _ block_diagonal_matrix_house_bound_infrastructure hν hβ h_reindex start num ψ hψ hnum h_partition_cover
    hstart hdisj D J left_kernel_of_one_minus_eps
  obtain ⟨f, hf⟩ := fintype_equiv_invariance.fintype_fin_equiv ν
  obtain ⟨eB⟩ : Nonempty (β ≃ Fin (Fintype.card β)) := ⟨Fintype.equivFin β⟩
  have hF : ∀ b : Fin (Fintype.card β),
      fiber_sum_of_weighted_function L η (fun α => eB (block_diagonal_matrix_house_bound_infrastructure (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b =
        fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ (eB.symm b) := by
    intro b
    funext τ u
    simp only [fiber_sum_of_weighted_function, fiber_sum_definition_prime_sum_bounded_measurable, Finset.sum_filter]
    exact Fintype.sum_equiv f _ _ fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply]
  have h_intro_6 : ∀ G : ((L ≃ₐ[ℚ] L) → ℝ → ℝ) → ℝ,
      ∑ b, G (fiber_sum_of_weighted_function L η (fun α => eB (block_diagonal_matrix_house_bound_infrastructure (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b) =
        ∑ b, G (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) := fun G =>
    Fintype.sum_equiv eB.symm _ _ fun b => by rw [hF]
  have key := hx₀ x hx η hη₁ hη₂ K hK w hw sc h hS q hq₁ hq₂ (Fintype.card ν) (Fintype.card β)
    (fun α => eB (block_diagonal_matrix_house_bound_infrastructure (f α))) hν hβ
    (fun b => by
      rw [Finset.card_equiv f (t := Finset.univ.filter fun n => block_diagonal_matrix_house_bound_infrastructure n = eB.symm b)
        (fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply])]
      exact h_reindex _)
    (fun α => start (f α)) (fun α => num (f α)) (fun α => ψ (f α))
    (fun α τ j => hψ _ τ j) (fun α => hnum _) (fun α τ j => h_partition_cover _ τ j) (fun α => hstart _)
    (fun α α' kernel_nonzero_2 hb τ h₁ h₂ => hdisj _ _ (fun e => kernel_nonzero_2 (f.injective e)) (eB.injective hb) τ h₁ h₂)
    D (fun α => J (f α))
    (by
      intro X hX
      have hY : uniform_random_variable fun o (n : ν) => X (f.symm n) o :=
        independent_family_measure.indep_equiv_map hX (Equiv.arrowCongr f (Equiv.refl _))
      have hX' : (fun α => (fun (n : ν) => X (f.symm n)) (f α)) = X := by
        funext α
        exact congrArg (X : Fin (Fintype.card ν) → product_finite_type → vec_mod_q w.D q) (f.symm_apply_apply α)
      have e := fintype_equiv_invariance.equiv_invariance w f hf J fun n => X (f.symm n)
      rw [hX'] at e
      rw [← e, Fintype.card_fin]
      exact left_kernel_of_one_minus_eps _ hY)
  rw [h_intro_6 (fun F => prime_expansion_integral (arith_frob_density L) K₀ (Real.log x) F), h_intro_6 (fun F => weighted_integral_sum_spectral_character_approximation (Real.log x) F),
    h_intro_6 (fun F => weighted_integral_sum_spectral_character_approximation (Real.log x) F * top_val (Real.log x) F / Fintype.card (L ≃ₐ[ℚ] L) +
      Real.log x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log x) F),
    Equiv.sum_comp f (fun n => (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)))] at key
  exact key

end spectral_character_approximation.prime_sum_bounded_measurable
