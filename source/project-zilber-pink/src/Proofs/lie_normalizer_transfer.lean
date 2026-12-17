import Proofs.rational_span_characterization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module

theorem exists_normalizer_submodule {n : ℕ} (L : structure_alt_jac n) {R : Type} [Field R] (U : Submodule R (vec_2 n R)) :
    ∃ N : Submodule R (vec_2 n R), Lie.Sub L N ∧ ∀ z, z ∈ N ↔ ∀ x ∈ U, ad L R z *ᵥ x ∈ U :=
  ⟨⟨⟨⟨{z | ∀ x ∈ U, ad L R z *ᵥ x ∈ U}, fun a b x c => by
      rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem (a x c) (b x c)⟩, fun x c => by
      rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact zero_mem _⟩, fun t z a x c => by
      rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact U.smul_mem t (a x c)⟩, fun z a w b x c =>
    (congrArg (· ∈ U) (eq_sub_of_add_eq (twisted_discriminant z w x).symm)).mpr (sub_mem (a _ (b x c)) (b _ (a x c))), fun _ => Iff.rfl⟩

theorem lie_property_transfer (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (le_H_plus_one_times_pi : F.gram_matrix_determinant) : F.axiom_dimension_formula := by
  refine fun D U y => ⟨fun h => ⟨fun x a => ⟨a.1, h.2.1, sub_add_cancel x y ▸ add_mem a.2 h.2.2⟩, Nat.div_le_div_right
    (Submodule.finrank_mono (inf_le_inf_right _ (real_span_mono.2 (sInf_le h.2)))), fun x a _ => ⟨a.1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := submodule_finite_support_basis hc co h.1 a.1
    obtain ⟨N, height_bound_implications, N2⟩ := exists_normalizer_submodule D.L (real_span_lie U)
    have s := sub_implies_lie_sub h.2.1 y h.2.2
    have k := s _ ((N2 b).1 ((k_leq_R_bound N height_bound_implications (height_bound_implications y ((N2 y).2 s))).1 (sub_mem ((N2 x).2 (ad_real_span_closure a.2.2)) ((N2 y).2 s))) y h.2.2)
    rw [Lie.commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie b, mulVec_neg, ad_y_squared_neg_one h.1 bound_iterated, neg_neg] at k
    exact (k_leq_R_bound _ (sub_implies_lie_sub h.2.1) s).2 k
  obtain ⟨N, height_bound_implications, N2⟩ := exists_normalizer_submodule D.L U
  have M := projection_satisfies_relation h.1
  have m : D.minimal_sub_object y ≤ N := sInf_le ⟨height_bound_implications, toR_mem_span_toR.2 fun φ => (N2 _).2 fun x a => ad_map_linear_eq φ y x ▸ toR_mem_span_toR.1 (h.2.2 x a) φ⟩
  have A : D.good_sequence_properties (U ⊔ D.minimal_sub_object y) y := ⟨h.1, fun x a z b => by
    obtain ⟨x, x1, x', c0_prime_bound, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨z, integer_matrix_one, z', total_scale, rfl⟩ := Submodule.mem_sup.1 b
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ← add_assoc, ad_antisymmetric_simultaneous_diagonalization_lie x z']
    exact Submodule.add_mem_sup (add_mem (add_mem (h.2.1 x x1 z integer_matrix_one) (neg_mem ((N2 _).1 (m total_scale) x x1)))
      ((N2 _).1 (m c0_prime_bound) z integer_matrix_one)) (M.2.1 x' c0_prime_bound z' total_scale), real_span_mono.2 le_sup_right M.2.2⟩
  have I := inter_simultaneous_diagonalization_lie h (strong_implies_weak_condition M)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (real_span_lie U ⊓ D.pp y) (real_span_lie (D.minimal_sub_object y) ⊓ D.pp y)
  rw [← inf_inf_distrib_right, ← real_span_inf, le_antisymm (sup_le (inf_le_inf_right (D.pp y) (real_span_mono.2 (le_sup_left (b := D.minimal_sub_object y))))
    (inf_le_inf_right _ (real_span_mono.2 le_sup_right))) fun w a => ?_, finrank_meet_eq_double_dim (strong_implies_weak_condition A), finrank_meet_eq_double_dim I,
    finrank_meet_eq_double_dim h, finrank_meet_eq_double_dim (strong_implies_weak_condition M), ← (le_H_plus_one_times_pi D _ y I).2.2.2.2.2.2.1, data_bundle_almost_complex_lattice_automorphic.slice, complex_span_inf, inf_inf_distrib_right] at e
  · exact ⟨A, by unfold data_bundle_almost_complex_lattice_automorphic.sd data_bundle_almost_complex_lattice_automorphic.slice; omega⟩
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (real_span_sup.le a.1)
  rw [← neg_mem_iff, ← ad_y_squared_neg_one h.1 a.2, mulVec_add, mulVec_add]
  exact Submodule.add_mem_sup ⟨ad_real_span_closure h.2.2 _ (ad_real_span_closure h.2.2 u u1), _, rfl⟩
    ⟨ad_real_span_closure (strong_implies_weak_condition M).2.2 _ (ad_real_span_closure (strong_implies_weak_condition M).2.2 v v1), _, rfl⟩

end almost_complex_lattice_automorphic.L
