import Proofs.reduced_basis_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.galois_reduction_stability

open IntermediateField
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}

theorem orthogonality_monotone_in_N {N N' : finite_intermediate_fields L t} (hle : N.1 ≤ N'.1) {ν : ring_hom_data L t → V → ℝ≥0} {e : Fin r → V}
    (hR : number_field_p_adic_transfer N ν e) : number_field_p_adic_transfer N' ν e := fun γ b b' hm a =>
  hR (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, hle x.2⟩) b b' hm a

theorem alg_hom_maps_into_submodule {N N' : finite_intermediate_fields L t} (hG : IsGalois L⟮t⟯ N'.1) (γ : Ω ≃ₐ[N.1] Ω) {x : Ω}
    (hx : x ∈ N'.1) : γ x ∈ N'.1 := by
  have : Normal L⟮t⟯ N'.1 := hG.to_normal
  let σ : Ω ≃ₐ[L⟮t⟯] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y =>
    γ.commutes ⟨algebraMap L⟮t⟯ Ω y, N.1.algebraMap_mem y⟩
  rw [← AlgHom.fieldRange_of_normal (E := N'.1) ((σ : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val)]
  exact ⟨⟨x, hx⟩, rfl⟩

theorem sum_smul_swap (a : Fin r → Ω) (G : Fin r → Fin r → Ω) (e : Fin r → V) :
    ∑ i, a i • ∑ j, G i j • e j = ∑ j, (∑ i, a i * G i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem galois_equiv_preserves_relation {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {e : Fin r → V} (hR : number_field_p_adic_transfer N ν e)
    (γ : Ω ≃ₐ[N.1] Ω) {b b' : ring_hom_data L t} (hm : b.row_op_closed_property γ b') (G : Fin r → Fin r → Ω)
    (h_witness_3 : orthogonal_basis b'.1 (ν b') fun i => ∑ j, G i j • e j) :
    orthogonal_basis b.1 (ν b) fun i => ∑ j, γ (G i j) • e j := by
  intro a
  have hsum : ∀ j, (∑ i, a i * γ (G i j)) = γ (∑ i, γ.symm (a i) * G i j) := fun j => by
    simp [map_sum, map_mul]
  rw [sum_smul_swap]
  simp only [hsum]
  rw [← hR γ b b' hm, ← sum_smul_swap, h_witness_3]
  congr 1
  funext i
  rw [hm, AlgEquiv.apply_symm_apply]

end bounded_height_framework.reduced_basis_valuation.galois_reduction_stability

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField

theorem opaque_prop_chain_without_sixth_hypothesis : five_hypotheses_imply_good_lattice_existence := by
  intro _ h_intro_112 _ h_phi_3 h_intro_var_46 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ N ν r e he hR hA
  classical
  have hM := h_intro_112 L Ω t hB
  obtain ⟨-, -, -, last_witness⟩ := h_phi_3 L Ω t hB V V V ν r e hA he
  obtain ⟨s, hs⟩ := hM.finite N _ last_witness
  have hD : ∀ b : ring_hom_data L t, ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
      orthogonal_basis b.1 (ν b) fun i => c i • ∑ j, g i j • e j :=
    fun b => h_intro_var_46 L Ω t hB V V V N ν r e b he hR (hA.1 b)
  choose g c hg h_witness_3 using hD
  obtain ⟨N', hle, hmem, l_prime_exists⟩ := hM.level N (s.biUnion fun b => Finset.univ.image (c b))
  refine ⟨N', hle, galois_reduction_stability.orthogonality_monotone_in_N hle hR, fun b => ?_⟩
  rcases hs b with hb | ⟨b', hb', h_c_prime_3⟩
  · refine ⟨1, fun i j => ?_, ?_⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, N'.1.one_mem, N'.1.zero_mem]
    · simpa [Matrix.one_apply] using hb
  · obtain ⟨γ, hγ⟩ := hM.conj N b b' h_c_prime_3
    have hc : ∀ i, c b' i ∈ N'.1 := fun i =>
      hmem _ (Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨fun i j => γ (c b' i * g b' i j),
      fun i j => galois_reduction_stability.alg_hom_maps_into_submodule l_prime_exists γ (N'.1.mul_mem (hc i) (hle (hg b' i j))), ?_⟩
    refine galois_reduction_stability.galois_equiv_preserves_relation hR γ hγ _ ?_
    simpa [Finset.smul_sum, smul_smul] using h_witness_3 b'

end bounded_height_framework.reduced_basis_valuation
