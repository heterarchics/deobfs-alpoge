import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem main_result_c : long_chain_implies_uniform_derivation_witness := by
  intro k hA hF hC hM hS hB theta_in_nonunits hP hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y n hy hex
  have extended_model := k.local_existence_main hb
  obtain ⟨⟨N₀, hN₀⟩, hy0⟩ := hy
  obtain ⟨N, j, hN, ha⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  refine hG L Ω t hb (ExtData Ω F ρ) N ExtData.smul_2 (fun γ => ExtData.map_4 (j γ)) (fun b d => good_function_structure_probabilistic_independence_bounds L t E n b.1 d (y b))
    (fun b d i => val_subring_condition b.1 d i) (fun i => ?_) (fun γ b b' d hm h => ?_) hex (fun b d h => ?_)
    (fun b d d' h => hM L Ω F t hb hg ρ r E η ξ hE b n d d' _ h)
    (fun b d c hc h => hS L Ω F t hb hg ρ r E η ξ hE b n d _ c hc h)
    fun b₀ b₁ d d' h h' => hB L Ω F t hb hg ρ r E η ξ hE b₀ n d d' h.1 h'.1.adm
  · choose lv hlv using ha.cont
    obtain ⟨N', -, h1, h2, -⟩ := bracketing_existence_bound extended_model (Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
      (insert i.c (Finset.univ.image i.e))
    refine ⟨N', fun γ γ' h => ?_⟩
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j γ).σ f = (j γ').σ f :=
      fun f hf => hlv f γ γ' fun a ha' => h a (h1 f hf ha')
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j γ).τ a = (j γ').τ a :=
      fun a ha' => by rw [ha.base, ha.base, h a (h2 a ha')]
    simp only [ExtData.map_4, ExtData.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  · have hm' : b.row_op_closed_property (j γ).τ b' := fun a => by rw [ha.base, hm a]
    obtain ⟨h1, z, μ, 𝒱, h2, h3⟩ := h
    obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ   hE _ (ha.fixed γ) b b' n d hm'
    obtain ⟨μ', sub_index_family, two_pow_le_ack_three, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (ha.fixed γ) b b' n d μ 𝒱 z hm' h3
    have e : y b = y b' := hN₀ b b' fun a ha' => by
      rw [hm a]
      exact congrArg b.1 (γ.commutes ⟨a, hN ha'⟩).symm
    exact ⟨p1 h1, z, μ', sub_index_family, e ▸ p2 z _ h2, two_pow_le_ack_three⟩
  · refine nonempty_prop_monotone (extended_model.both _ _ hy0 (extended_model.both _ _ (hP L Ω F t hb hg ρ r E η ξ hE b n d h.1)
      (theta_in_nonunits L Ω F t hb hg ρ r E η ξ hE n d h.1.adm))) fun b' ⟨h0, h1, _, h2, _, h3, _⟩ => ?_
    exact ⟨h1, 0, 0, ∅, h0 ▸ h2, h3⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
