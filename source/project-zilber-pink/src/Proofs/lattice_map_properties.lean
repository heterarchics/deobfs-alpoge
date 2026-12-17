module
public import Proofs.submodule_reduction_mod_p
public import Proofs.basis_matrix_lift_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P)

theorem matrix_map_mul_commutation (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * basis_ring_hom_matrix h.ω ι κ = basis_ring_hom_matrix h.ω ι κ' * (at_4 h.ω t).map (Int.castRingHom (algebraic_closure_zmod P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : algebraic_closure_zmod P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, basis_ring_hom_matrix, at_4, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem lattice_map_subgroup_le (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.reduce_submodule_mod_p_field_valuation_galois ι S).map (t.map ι) ≤ h.reduce_submodule_mod_p_field_valuation_galois ι (S.map (toF t)) := by
  unfold reduce_submodule_mod_p_field_valuation_galois
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matrix_map_mul_commutation, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_trans (h.A.image_map_matrix_compatibility P (at_4 h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
  rw [h.e_map, field_matrix_toF_int_cast_map h.ω h.b h.b_eq]

theorem lattice_map_subgroup_monotone {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.reduce_submodule_mod_p_field_valuation_galois ι S ≤ h.reduce_submodule_mod_p_field_valuation_galois ι S' :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem lattice_map_top_is_top : h.reduce_submodule_mod_p_field_valuation_galois ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold reduce_submodule_mod_p_field_valuation_galois
  rw [map_top (h.e Unit), matroid_structure_entropy_decomposition_determinant_3.red_top_is_top_ring_hom_reduction_properties]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (algebraic_closure_zmod P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : algebraic_closure_zmod P)
  have hs : basis_ring_hom_matrix h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [basis_ring_hom_matrix, s, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, if_true,
      eq_self_iff_true, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (basis_ring_hom_matrix h.ω ι Unit * s) := by
        rw [hs, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (basis_ring_hom_matrix h.ω ι Unit) := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (basis_ring_hom_matrix h.ω ι Unit) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ le_top

theorem lattice_map_inf_le (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.reduce_submodule_mod_p_field_valuation_galois ι (S ⊓ S'.preimage_2 (toF t)) ≤ h.reduce_submodule_mod_p_field_valuation_galois ι S ⊓ (h.reduce_submodule_mod_p_field_valuation_galois ι S').preimage_2 (t.map ι) := by
  refine le_inf (h.lattice_map_subgroup_monotone ι inf_le_left) ?_
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
  exact le_trans (h.lattice_map_subgroup_le ι t _) (h.lattice_map_subgroup_monotone ι (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right))

end Ext

end additive_combinatorics_sieve.Field
