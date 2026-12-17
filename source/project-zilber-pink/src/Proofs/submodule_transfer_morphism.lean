import Proofs.adjoin_root_transfer

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (ℓ : Nat.Primes) {T' : ring_like_structure_on_relation}
  (h : tensor_extension_data (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def filter_extension_data.submodule_transfer_morphism (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.conjugate_tau ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.conjugate_tau ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace filter_extension_data

@[simp] theorem submodule_transfer_simp (S : E.B.M.Sub ι) : h.e ι (E.submodule_transfer_morphism ℓ h ι S) = A.conjugate_tau ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem submodule_transfer_properties (S : E.B.M.Sub ι) : T'.is_admissible_sub (E.submodule_transfer_morphism ℓ h ι S) ∧ T'.rank_in_subset (E.submodule_transfer_morphism ℓ h ι S) = finite_strict_complete_distance.theta_log_map S := by
  refine ⟨(h.sub_iff_under_equiv _).2 (by rw [submodule_transfer_simp]; exact (A.approx_dual_basis ℓ _).1), ?_⟩
  have key := h.cardinality_scaling_under_equiv (E.submodule_transfer_morphism ℓ h ι S)
  rw [submodule_transfer_simp, (A.approx_dual_basis ℓ _).2, E.st.theta_log_map] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem submodule_transfer_additive (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.submodule_transfer_morphism ℓ h (ι ⊕ κ) (S.sum_submodule S') = (E.submodule_transfer_morphism ℓ h ι S).sum_submodule (E.submodule_transfer_morphism ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.equiv_sup_decomposition, submodule_transfer_simp, submodule_transfer_simp, submodule_transfer_simp, E.st.equiv_sup_decomposition, ← top_inf_eq ((E.st.e ι S).preimage_2 _),
    ← closed_sub_lattice_presentation.change_ring_map_index (R := ℚ), ← closed_sub_lattice_presentation.change_ring_map_index (R := ℚ), A.image_intersection, A.image_intersection,
    show A.conjugate_tau ℓ ⊤ = _ from (A.T_structure_bundle ℓ).matrix_sub_top_eq_pow A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  have h1 := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem.1 hx.1)
  have h2 := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem.1 hx.2)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow]
  rintro ⟨j | j, m⟩
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 ((A.approx_dual_basis ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 ((A.approx_dual_basis ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem submodule_transfer_meet_matrix (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.submodule_transfer_morphism ℓ h ι (S ⊓ S'.preimage_2 (matrix_map_int_to_ring 𝔽 t)) = E.submodule_transfer_morphism ℓ h ι S ⊓ (E.submodule_transfer_morphism ℓ h κ S').preimage_2 t := by
  apply (h.e ι).injective
  rw [submodule_transfer_simp, map_inf, E.st.e_vmap_commute, A.image_intersection, map_inf, h.comap, submodule_transfer_simp, submodule_transfer_simp]

theorem submodule_transfer_group_action (a : T'.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.universal_parametrization_main ℓ).app g (h.e ι S)) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.submodule_transfer_morphism ℓ h ι S) = E.submodule_transfer_morphism ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, submodule_transfer_simp, submodule_transfer_simp, A.param_eq_average, E.act]

theorem submodule_transfer_rank_relation (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.submodule_transfer_morphism ℓ h κ (S.map (matrix_map_int_to_ring 𝔽 t))) ((E.submodule_transfer_morphism ℓ h ι S).map t) =
      A.local_relation_at_prime ℓ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.submodule_transfer_morphism ℓ h κ (S.map (matrix_map_int_to_ring 𝔽 t))) ((E.submodule_transfer_morphism ℓ h ι S).map t)
  rw [Fintype.card_fin, submodule_transfer_simp, h.map, submodule_transfer_simp, E.st.e_map_commute] at key
  exact key

end filter_extension_data
end bounded_height_framework.algebraic_number_theory_minkowski
