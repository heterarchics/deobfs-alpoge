import Proofs.filtration_null_space

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_eval_commute

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem ev_commutes_with_alg_hom_graded_ideal_witt_constructions {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : triplet_structure p κ S) (G : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem witt_map_commutes_with_eval_witt_vector_eval_commute (h₂ : evaluation_index_map_compatibility_filtration_height_bounds_3) (f : ι → ι') (e : κ → κ') (r : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n))
    (r' : triplet_structure p κ' (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (free_algebra_rename_map K n f).toRingHom (r i))
    (G : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : κ => n) :
    free_algebra_rename_map K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (free_algebra_rename_map K n e G) := by
  rw [h₂ p K (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι' => n) κ κ' n e r' G, ev_commutes_with_alg_hom_graded_ideal_witt_constructions]
  have hasFDeriv_re_of_hasDerivAt : (fun i => r' (e i)) = fun i => WittVector.map (free_algebra_rename_map K n f).toRingHom (r i) := funext hr
  rw [hasFDeriv_re_of_hasDerivAt]

end witt_vector_eval_commute

open witt_vector_eval_commute in
theorem filtration_under_index_map_theorem (h₁ : filtration_scaling_compatibility) (h₂ : evaluation_index_map_compatibility_filtration_height_bounds_3) : witt_vector_eval_commute := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨const_fn_bound, h_measure_bound_4⟩ := hG
  refine ⟨free_algebra_rename_map K n e G, ⟨?_, ?_⟩, (witt_map_commutes_with_eval_witt_vector_eval_commute h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, const_fn_bound, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_measure_bound_4, rfl⟩
    rw [one_mul] at h
    have hmono : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold weight_le_submodule_graded_ideal_witt_constructions_2
      exact restrictSupport_mono K fun a (ha : degree_2 p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
