import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter

theorem instance_transcendence_main_implications_2 : statement_d_alias := by
  intro K _ A
  have h : almost_everywhere_ring_hom_scheme_height_bounds (gen K) (B := fun τ : valuation_data_valuation_norm_height_bounds K => τ.k) fun τ => τ.φ := phi_converges_to_ring_hom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro f g ⟨a, ha, hf⟩ hfg
    refine ⟨a, ha, ?_⟩
    filter_upwards [hf, hfg] with τ h1 h2
    rw [← h2, h1]
  · exact fun a ha => ⟨a, ha, .of_forall fun _ => rfl⟩
  · intro n
    refine ⟨n, natCast_mem A n, ?_⟩
    filter_upwards [h.natCast n] with τ hτ
    exact hτ.symm
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a + b, A.add_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.add a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a - b, A.sub_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.sub_2 a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a * b, A.mul_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.mul a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a / b, A.div_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.property_closed_under_division a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · intro r M hM
    choose a ha hf using hM
    have hmem : (Matrix.of a).det ∈ A := by
      have e : Matrix.of a = A.subtype.mapMatrix (Matrix.of fun i j => (⟨a i j, ha i j⟩ : A)) := by
        ext i j
        rfl
      rw [e, ← RingHom.map_det]
      exact SetLike.coe_mem _
    refine ⟨(Matrix.of a).det, hmem, ?_⟩
    filter_upwards [h.det (Matrix.of a), eventually_all.mpr fun i => eventually_all.mpr fun j => hf i j]
      with τ h1 h2
    rw [h1]
    congr 1
    ext i j
    exact h2 i j

end bounded_height_framework.scheme_height_bounds.binary_tree
