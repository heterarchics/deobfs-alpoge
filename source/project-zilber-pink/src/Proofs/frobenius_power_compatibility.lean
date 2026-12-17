import Proofs.ring_map_equivalence_transfer
import Proofs.bounded_field_degree_2
import Proofs.frobenius_lift_compatibility
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic K
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound multiplicative_submultiplicative has_good_index refined_local_solution_data)
section
variable {n l m : ℕ} {H : frobenius_lift_framework.graded_structure n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q P' Q' : triplet_structure e} {y y' : vec_2 D.n ℝ}
  {a u η : sq_matrix D.n (contraction_like_map p)} {c : refined_local_solution_data e.w C e.s 3} {h : sq_matrix e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (h3 : 3 < p) (fn : homomorphism_compatibility) (G : hypothesis_structure_nonzero_weights e τ τ')
include h3 fn G
omit h3 fn G
theorem from_group_and_fn (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (fn : homomorphism_compatibility) : frobenius_power_compatibility := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, ad_cubed_eq_ad, form_preservation_diophantine, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := sigma_iterate_existence h3 fn form_preservation_diophantine
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (exists_equivariant_conjugate h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨eq_respects_isomorphism h3 fn G s s', relation_preserved_under_equiv h3 fn G s s', relation2_preserved_under_equiv h3 fn G s s'⟩, fun η g => equiv_respects_evaluation h3 fn G (lifting_property_sufficient_condition ad_cubed_eq_ad) s (G2 g),
    relation_preserved_under_field_automorphism s _ (co f), fun P'' s' => by rw [pow_succ']; exact equiv_trans_composition h3 fn G G' s s', fun h b => equiv_under_field_automorphism h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
