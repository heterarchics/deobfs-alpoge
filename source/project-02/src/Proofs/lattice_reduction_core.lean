import Proofs.valuation_subspace_map

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem split_2.split (la : has_derivative_axioms) {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (X : Frame k F) (n : ℤ) (f q : F) : twisted_derivation_apply_lattice_reduction_core X n (node_image X f) q + twisted_derivation_apply_lattice_reduction_core X n (node_image X f) q =
      twisted_derivation_apply_lattice_reduction_core X n (node_image X 1) (twisted_derivation_apply_lattice_reduction_core X n (node_image X (X.x * f)) q) - twisted_derivation_apply_lattice_reduction_core X n (node_image X (X.x * f)) (twisted_derivation_apply_lattice_reduction_core X n (node_image X 1) q) +
        (twisted_derivation_apply_lattice_reduction_core X n (node_image X f) (twisted_derivation_apply_lattice_reduction_core X n (node_image X X.x) q) - twisted_derivation_apply_lattice_reduction_core X n (node_image X X.x) (twisted_derivation_apply_lattice_reduction_core X n (node_image X f) q)) := by
  rw [(la k F X).2.2.1, (la k F X).2.2.1]
  simp [twisted_derivation_apply_lattice_reduction_core, X.hD]
  ring

theorem is_lattice_reduction_core : main_implication_5_lattice_reduction_core := by
  intro cl co la pointwise_eq_of_family_eq cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.char_zero_k
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : valuation_subring_data_reduced_basis_valuation k F → F, (∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.frame_K_of_other_place := by
    refine ⟨fun P => if P ∈ D then z P else P.frame_K_of_other_place, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.valuation_uniformizer_val cl.h_val_surjective
  let α : F → valuation_subring_data_reduced_basis_valuation k F → ℤ → k := fun g P i => P.basis_enum (z' P) i (g * X.D (z' P))
  refine ⟨(determinant_wronskian_lattice_reduction_core (α 1) (α (X.x * f)) + determinant_wronskian_lattice_reduction_core (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT cross_term_matrix using hT
  have := pointwise_eq_of_family_eq k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [hq.2, frame_R_characterization cl, hG], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, fun v => ?_⟩
    (cross_term_matrix f) (cross_term_matrix 1) (cross_term_matrix X.x) (cross_term_matrix (X.x * f)) (LinearMap.ext fun g => by simpa [hT] using split_2.split la X n f g)
    (fun P i hi => ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi) ⟨m, fun i => ?_, ?_⟩
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (frame_R_characterization cl).1 (he x hx j).1 P) _
        (by rw [neg_index_shift]; omega)
  · obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by simp [h, hQ])⟩
  · by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  · rw [hT]
    refine (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx]
  · refine hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx, hT]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
