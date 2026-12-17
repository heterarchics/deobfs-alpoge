module
public import Proofs.crt_triple_reconstruction
public import Proofs.cell_distance_bound
public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.admissible_density_projection
public import Proofs.additive_combinatorics_sieve
public import Proofs.cone_tendsto_product_dist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_transform_stability

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation spectral_character_approximation.matrix_word_data

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' ceiling_of_N : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

theorem map_preserves_coverage {Γ Δ : Type} {A : product_finite_type → Γ} (f : Γ → Δ) {y : w.A.M.F} (h : stabilizer_of_coloring (fun o => f (A o)) y) :
    stabilizer_of_coloring A y := by
  intro g hg
  refine h g (funext fun o => ?_)
  have h2 : A (g.1.symm o) = A o := congrFun hg o
  show f (A (g.1.symm o)) = f (A o)
  rw [h2]

theorem sum_decomposition_via_equiv_product_transform_stability {τ τ₁ τ₀ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁]
    [DecidableEq τ₁] [Fintype τ₀] [DecidableEq τ₀] (e : τ ≃ τ₁ ⊕ τ₀) {Γ : τ → Type} [∀ α, Fintype (Γ α)]
    (A : product_finite_type → ∀ α, Γ α) (hA : uniform_random_variable A) (u : τ → w.A.M.F)
    (hu : ∀ α, stabilizer_of_coloring (fun o => A o α) (u α) ∧ (u α).step_mean = 0) :
    span_of_finset_pairwise Finset.univ u =
      span_of_finset_pairwise Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ span_of_finset_pairwise Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant)
    ((indep_pi_iff (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨zero_norm_implies_special_property (hu α).2, (hu α).1⟩)
  rw [cone_indep_bounds.finset_sum_embedding e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact finite_sum_sum_type_decompose cone_indep_bounds (u := u ∘ e.symm) (fun s => hmem _)

theorem box_product_factorization {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α)) (Z : product_finite_type → crt_frame_approximation.weight_function_bounds N ch q q')
    (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
    (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)) (hU : uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (hch : ∀ k (hk : k.1 ∈ ch) ω, X' k ω = (Z ω).1 ⟨k, hk⟩)
    (hoff : ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩) :
    (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
        (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)).Y Z =
      span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k) := by
  have hc := ((indep_pi_iff (E := fun k ω => (X₁ k ω, E k ω, X' k ω))).1 hU).1
  have hX' : ∀ k, uniform_random_variable (X' k) := fun k => uniform_random_variable.comp (uniform_random_variable.comp (hc k) prod_snd_is_valid) prod_snd_is_valid
  have hX₁ : ∀ k, uniform_random_variable (X₁ k) := fun k => uniform_random_variable.comp (hc k) prod_fst_is_valid
  let e : σ × Fin N ≃ {k : σ × Fin N // k.1 ∈ ch} ⊕ {k : σ × Fin N // k.1 ∉ ch} :=
    (Equiv.sumCompl fun k : σ × Fin N => k.1 ∈ ch).symm
  have hsplit := sum_decomposition_via_equiv_product_transform_stability e (fun o k => (X₁ k o, E k o, X' k o)) hU
    (fun k => if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) (fun k => by
      by_cases h : k.1 ∈ ch
      · simp only [dif_pos h]
        exact ⟨map_preserves_coverage (fun t : ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) => t.2.2)
          ((ζ' k.1 h).toapproximation_data_field_sieve_construction.fix _ (hX' k)), (ζ' k.1 h).toapproximation_data_field_sieve_construction.mean _ (hX' k)⟩
      · simp only [dif_neg h]
        exact ⟨map_preserves_coverage (fun t : ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) => t.1)
          ((J k.1).fix _ (hX₁ k)), (J k.1).mean _ (hX₁ k)⟩)
  rw [hsplit]
  show span_of_finset_pairwise Finset.univ (fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction.Y (fun o => (Z o).1 k)) ⊞₂
      span_of_finset_pairwise Finset.univ (fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction.Y (fun o => (Z o).2 k)) = _
  congr 1
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_pos i.2]
    have hx : (fun o => (Z o).1 i) = X' i.1 := funext fun o => (hch i.1 i.2 o).symm
    rw [hx]
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_neg i.2]
    have hx : (fun o => (Z o).2 i) = X₁ i.1 := funext fun o => (hoff i.1 i.2 o).symm
    rw [hx]
    rfl

end spectral_character_approximation.product_transform_stability
