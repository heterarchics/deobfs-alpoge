import Proofs.derivation_approximation
import Proofs.derivation_along_embedding

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.injective_reindex_bounded_degree
open IntermediateField Set
theorem equiv_of_same_kernel (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (pow : derivation_approximation_framework.steinberg_definition) (vec : derivation_approximation_framework.derivation_matrix_scalar) (implies_valuation_derivation_transfer_3 : derivation_approximation_framework.matrix_rank_condition) : derivation_approximation_framework.eventual_algebraicity := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ spanning_set_from_cardinality_bound_main gt
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine ⟨r + 4, fun s hs L _ _ _ _ ι power_2 => ?_⟩
  obtain ⟨poly_f, li, top⟩ := spanning_set_from_cardinality_bound_main
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι power_2
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (implies_valuation_derivation_transfer_3 k Ω R fg ge r ψ ⟨poly_f, li, top⟩ (Fin s) L ι power_2).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, main_composite_result_from_isomorphism, tb⟩ := transcendence_basis_extraction _ top
  have amf_construction : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := main_composite_result_from_isomorphism h; ⟨(i, j), q.symm⟩
  have := amf_construction.fintype
  choose u u' hu using fun a : t => main_composite_result_from_isomorphism a.2
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval Ω R fg t _ tb).1
  have exists_derivative_operator : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := combined_construction ψ ⟨0, poly_f⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (exists_derivative_operator ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => linear_map_preserves_reduction δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, poly_f⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (derivation_compose_embedding (AlgHom.id Ω L) δ).add_params := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (power_2.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, bound_n_H⟩ := transcendence_basis_extraction _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (lifted_char_poly_eval E L ⟨S, hS'⟩ w _ bound_n_H).1
  refine bound_n_H.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
end derivation_approximation_framework.injective_reindex_bounded_degree
