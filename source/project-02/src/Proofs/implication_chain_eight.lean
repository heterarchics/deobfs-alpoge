import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

theorem implication_chain_eight_proof : nonmembership_linear_independence_implies_weight_function := by
  intro k a_in_o L Ω F _ _ _ _ _ _ t hB C N ν W h_intro_var_32 h_intro_var_49 hG
  have hM := k.local_existence_main hB
  obtain ⟨b₀⟩ := k.nonempty_scheme_height_bounds hB
  obtain ⟨r, e, h_deformation, h_witness_3⟩ := h_intro_var_32 b₀
  have hli : LinearIndependent Ω e := h_witness_3.linear_independent_preserved
  have euler_eval_in_span : ∀ i, e i ∈ W := fun i => h_deformation ▸ Submodule.subset_span ⟨i, rfl⟩
  choose star_direction_dichotomy h_n_ne_zero using fun i => C.cont (e i)
  have := C.N.2
  have := N.2
  have : ∀ i, FiniteDimensional L⟮t⟯ (star_direction_dichotomy i).1 := fun i => (star_direction_dichotomy i).2
  let N' : finite_intermediate_fields L t := ⟨C.N.1 ⊔ N.1 ⊔ ⨆ i, (star_direction_dichotomy i).1, inferInstance⟩
  refine ⟨h_intro_var_32, N', r, e, h_deformation, ?_, ?_⟩
  · intro γ b b' alg_hom_result a
    have hfix : ∀ c ∈ N'.1, γ c = c := fun c hc => γ.commutes ⟨c, hc⟩
    let γ' : Ω ≃ₐ[C.N.1] Ω := AlgEquiv.ofRingEquiv (f := (γ : Ω ≃+* Ω))
      (fun c => hfix _ ((le_sup_left.trans le_sup_left : C.N.1 ≤ N'.1) c.2))
    have hγ' : ∀ c, γ' c = γ c := fun _ => rfl
    have h_gamma_fixes : ∀ c ∈ N.1, γ' c = c := fun c hc =>
      (hγ' c).trans (hfix c ((le_sup_right.trans le_sup_left : N.1 ≤ N'.1) hc))
    have h_trans_bound : b.row_op_closed_property γ' b' := fun c => by rw [hγ']; exact alg_hom_result c
    have h_factorization_4 : ∀ i, C.ρ γ' (e i) = e i := fun i => h_n_ne_zero i γ' fun c hc => (hγ' c).trans
      (hfix c (((le_iSup (fun j => (star_direction_dichotomy j).1) i).trans le_sup_right : (star_direction_dichotomy i).1 ≤ N'.1) hc))
    have hρ : C.ρ γ' (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.aeval_intertwining, h_factorization_4, hγ', Algebra.smul_def]
    have hmem : ∀ a' : Fin r → Ω, ∑ i, a' i • e i ∈ W := fun a' =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (euler_eval_in_span i)
    have h := h_intro_var_49 γ' b b' h_gamma_fixes h_trans_bound _ (hmem a) (hρ ▸ hmem _)
    rw [h, hρ]
  · have hx : ∀ c, C.X.x ≠ algebraMap Ω F c := by
      intro c h
      have h1 := C.X.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    obtain ⟨a, ha, hab⟩ := hM.both _ _ hG (a_in_o L Ω F t hB C.X.x r e hx hli)
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨⟨w, hw, remaining_component⟩, hw'⟩ := hab b hb
    intro a'
    rw [remaining_component _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (euler_eval_in_span i))]
    exact hw' w hw a'

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
