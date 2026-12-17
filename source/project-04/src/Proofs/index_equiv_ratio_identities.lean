import Proofs.subalgebra_saturation_lifting

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting.span_structure

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : presentation_data_descent_data_frobenius_lifting k K} (G : span_structure Y)

def index : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin (G.make_instance.M + 1) := G.fin_prod_equiv

abbrev fst_component (j : Fin (G.make_instance.M + 1)) : Fin (Y.M + 1) := (G.index.symm j).1

abbrev snd_component (j : Fin (G.make_instance.M + 1)) : Fin (G.R + 1) := (G.index.symm j).2

@[simp]
theorem fst_component_roundtrip (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.fst_component (G.index p) = p.1 := by
  simp [fst_component]

@[simp]
theorem snd_component_roundtrip (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.snd_component (G.index p) = p.2 := by
  simp [snd_component]

theorem index_at_origin_is_zero : G.index (0, 0) = 0 := G.fin_prod_equiv_zero_zero

theorem Y_set_le_G_set (j : Fin (G.make_instance.M + 1)) : Y.invert_coordinate (G.fst_component j) ≤ G.make_instance.invert_coordinate j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [fst_component_roundtrip]
  exact G.subalgebra_inclusion p.1 p.2

theorem ratio_in_G_set (j : Fin (G.make_instance.M + 1)) (m : Fin (G.R + 1)) :
    G.g m / G.g (G.snd_component j) ∈ G.make_instance.invert_coordinate j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [snd_component_roundtrip]
  exact G.g_ratio_in_subalgebra p.1 p.2 m

theorem x_ratio_decomposition (j j' : Fin (G.make_instance.M + 1)) :
    G.make_instance.x j' / G.make_instance.x j =
      Y.x (G.fst_component j') / Y.x (G.fst_component j) * (G.g (G.snd_component j') / G.g (G.snd_component j)) := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  obtain ⟨p', rfl⟩ := G.index.surjective j'
  simp only [fst_component_roundtrip, snd_component_roundtrip]
  exact G.cross_ratio_identity_valuation_construction_and_ratio_identities p.1 p'.1 p.2 p'.2

theorem G_set_in_adjoin (j : Fin (G.make_instance.M + 1)) :
    ∀ y ∈ G.make_instance.invert_coordinate j,
      y ∈ Algebra.adjoin (Y.invert_coordinate (G.fst_component j))
        (Set.range fun m => G.g m / G.g (G.snd_component j)) := by
  set S := Algebra.adjoin (Y.invert_coordinate (G.fst_component j)) (Set.range fun m => G.g m / G.g (G.snd_component j))
  have hgen : ∀ j', G.make_instance.x j' / G.make_instance.x j ∈ S := by
    intro j'
    rw [x_ratio_decomposition]
    have h1 : G.g (G.snd_component j') / G.g (G.snd_component j) ∈ S := Algebra.subset_adjoin ⟨G.snd_component j', rfl⟩
    have hm : Y.x (G.fst_component j') / Y.x (G.fst_component j) ∈ Y.invert_coordinate (G.fst_component j) :=
      Algebra.subset_adjoin ⟨G.fst_component j', rfl⟩
    have h2 : Y.x (G.fst_component j') / Y.x (G.fst_component j) ∈ S :=
      S.algebraMap_mem (⟨_, hm⟩ : Y.invert_coordinate (G.fst_component j))
    exact S.mul_mem h2 h1
  have hle : G.make_instance.invert_coordinate j ≤ S.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨j', rfl⟩; exact hgen j')
  exact fun y hy => hle hy

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting.span_structure
