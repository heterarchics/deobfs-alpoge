module

public import Proofs.product_equivariance_map
import Proofs.probabilistic_independence_bounds_4
import Proofs.independent_family_props
import Proofs.convex_finsum_properties

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.pi_congr_invariance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem pi_congr_equiv_invariance {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {Γ : ι → Type} [∀ i, Fintype (Γ i)] (F : ∀ i, approximation_data_field_sieve_construction w (Γ i)) (X : product_finite_type → ∀ i, Γ i) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.iInf_mem_x fun k : κ => F (e.symm k)).Y (fun o => Equiv.piCongrLeft' Γ e (X o)) = (approximation_data_field_sieve_construction.iInf_mem_x F).Y X := by
  classical
  show approximation_data_field_sieve_construction.max_of_equivariance_maps (fun k : κ => F (e.symm k)) (fun o => Equiv.piCongrLeft' Γ e (X o)) = approximation_data_field_sieve_construction.max_of_equivariance_maps F X
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
  have h_bound_100 := (indep_pi_iff (E := fun α o => X o α)).1 hX
  have hN : ∀ α, is_nonpositive_on_special_set ((F α).Y fun o => X o α) ∧ stabilizer_of_coloring (fun o => X o α) ((F α).Y fun o => X o α) := fun α =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F α).mean _ (h_bound_100.1 α)), (F α).fix _ (h_bound_100.1 α)⟩
  obtain ⟨K, hK, term_llixxv, -⟩ := exists_normed_set_containing_family h_bound_100.2 hN
  conv_rhs => rw [← Finset.map_univ_equiv e.symm]
  rw [convex_finset_sum_and_digit_independence.sum_embedding_map hK e.symm.toEmbedding (fun i _ => term_llixxv _)]
  rfl

end spectral_character_approximation.sieve_construction_estimates.pi_congr_invariance
