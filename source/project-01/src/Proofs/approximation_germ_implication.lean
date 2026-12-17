import Proofs.coprime_factorization_divisibility
import Proofs.algebraic_independence_forms
import Proofs.algebraic_over_transcendental
import Proofs.homogeneous_degree_rename
import Proofs.conjecture_contradiction
import Proofs.transcendental_algebraic_criterion
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425
open reduction_valuation_roth (ratio_in_field)
variable {κ : Type} [Field κ]

theorem implication_a_c_to_k_approximation_germ_main_2 : implication_a_c_to_k_approximation_germ_main_3 := fun frobenius_composition scaled_pair_construction_from_families κ _ _ _ f d2 T O E sum_is_type_fn hE lift_to_zmod_p_pow alg_closed_val_extension_root hT => by
  classical
  have cp : ∀ i j, i ≠ j → IsRelPrime ((f.pow i).pull E) ((f.pow j).pull E) := fun i j ne => by
    wlog l : i < j generalizing i j
    · exact (this j i ne.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc, pullback_composition_of_powers]
    exact (frobenius_composition.1 κ 2 _).2 _ _ (hE.irreducible.isRelPrime_iff_not_dvd.2 fun h => alg_closed_val_extension_root ⟨lift_to_zmod_p_pow, fun E' _ d =>
      ⟨E, 0, ⟨hE, lift_to_zmod_p_pow, k + 1, k.succ_pos, h⟩, by rwa [homogeneous_injective_system.pow_zero_morphism_pullback_composition, homogeneous_injective_system.pull_identity_morphism_pullback_composition]⟩⟩)
  obtain ⟨H, hH⟩ : ∃ H, H = fun i : Fin 4 => (f.pow i).pull E ^ f.d ^ (3 - i : ℕ) := ⟨_, rfl⟩
  have H0 : ∀ i, H i ≠ 0 := fun i => hH ▸ pow_ne_zero _ ((f.pow i).pull_preserves_irreducibility_and_degree lift_to_zmod_p_pow).1.1
  have H1 : ∀ i j, i ≠ j → IsRelPrime (H i) (H j) := fun i j ne => hH ▸ (cp i j (Fin.val_ne_of_ne ne)).pow
  have H2 : ∀ i, ¬ IsUnit (H i) := fun i u => by
    have := (isUnit_iff_totalDegree_of_isReduced.1 ((isUnit_pow_iff (pow_pos f.d_pos _).ne').1 (hH ▸ u :))).2
    rw [((f.pow i).pull_preserves_irreducibility_and_degree lift_to_zmod_p_pow).2, mul_eq_zero, or_iff_right (f.pow i).d_pos.ne', totalDegree_eq_zero_iff_eq_C] at this
    exact hE.not_unit (this ▸ (Ne.isUnit fun z => hE.ne_zero (this.trans (by simp [z]))).map C)
  have hh : ∀ i, (H i).IsHomogeneous (f.d ^ 3 * E.totalDegree) := fun i => by
    have := ((f.pow i).pull_preserves_homogeneity lift_to_zmod_p_pow.2).pow (f.d ^ (3 - i : ℕ))
    rwa [f.pow_degree, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2), ← congrFun hH i] at this
  have hG : ∀ i, H i ∣ (∏ i ∈ Finset.range 4, (f.pow i).pull E) ^ f.d ^ 3 := fun i => by
    rw [congrFun hH i]
    exact (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => (f.pow i).pull E) (Finset.mem_range.2 i.2)) _).trans
      (pow_dvd_pow _ (Nat.pow_le_pow_right f.d_pos (Nat.sub_le _ _)))
  obtain ⟨m, A, B, hA, hB, e_base_sequence, valuation_subring_from_family, nonarchimedean_valuation_sum_bound⟩ := coprime_divisors_factorization_existence sum_is_type_fn hh H0 H1 H2 hG fun A n h => hT A (f.d ^ 3 * n) 4 (by rwa [pow_mul])
  have inj := IsFractionRing.injective (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ)
  have unit_type_decidable : Transcendental κ (adjugate_matrix_from_b A B) := fun h => by
    obtain ⟨a, z⟩ := alg_elem_in_algebra_map_image h
    refine nonarchimedean_valuation_sum_bound a (inj ?_)
    rw [map_mul]
    exact ((eq_div_iff ((map_ne_zero_iff _ inj).2 e_base_sequence)).1 ((IsScalarTower.algebraMap_apply κ (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ) a).symm.trans z)).symm
  have modular_e6 : cross_ratio_field κ ≤ adjoin κ (ratio_in_field fun i : Fin (2 + 1) => algebraMap (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ) (X i)) :=
    adjoin.mono κ _ _ fun a ⟨i, h⟩ => ⟨i.1, i.2, h.symm⟩
  exact transcendental_algebraic_criterion (AlgebraicClosure (dual_basis_structure_galois_valuation_descent κ)) frobenius_composition scaled_pair_construction_from_families d2 hA hB unit_type_decidable (section_eval_compat_ring_hom (IsScalarTower.toAlgHom κ (dual_basis_structure_galois_valuation_descent κ) (AlgebraicClosure (dual_basis_structure_galois_valuation_descent κ)))
    (algebraic_over_field_extension sum_is_type_fn.lt sum_is_type_fn.orbit_set_is_closed (fun a m => adjoin_elements_not_algebraically_independent _ a fun i => modular_e6 (m i)) valuation_subring_from_family (sum_is_type_fn.pull _ _ valuation_subring_from_family) unit_type_decidable))

theorem implication_chain_to_final_approximation_germ_main_2 : implication_chain_to_final_approximation_germ_main_3 := no_counterexample_to_main_conjecture no_such_function_on_set

end height_chain_conjectures.approximation_germ_main
