module
public import Proofs.field_reduction_structure
public import Proofs.scalar_matrix_subobject_map
public import Proofs.galois_filtration_valuation_ext
public import Proofs.basis_matrix_lift_properties
public import Proofs.matrix_map_submodule_elimination

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : ring_like_structure_on_relation}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem is_good_submodule_inf {A B : T.Sub (κ × D)} (hA : stable_under_scalars T ω A) (hB : stable_under_scalars T ω B) :
    stable_under_scalars T ω (A ⊓ B) := fun a =>
  le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans (hA a)) ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (hB a))

theorem is_good_submodule_sup {A B : T.Sub (κ × D)} (hA : stable_under_scalars T ω A) (hB : stable_under_scalars T ω B) :
    stable_under_scalars T ω (A ⊔ B) := fun a => by
  have e : scalar_matrix_subobject_map T ω a (A ⊔ B) = scalar_matrix_subobject_map T ω a A ⊔ scalar_matrix_subobject_map T ω a B := matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _
  rw [e]
  exact sup_le_sup (hA a) (hB a)

theorem is_good_submodule_matrix_map [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : stable_under_scalars T ω A) :
    stable_under_scalars T ω (subobject_map_matrix T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold scalar_matrix_subobject_map subobject_map_matrix
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_multiplicative_on_matrix_product, hc, map_multiplicative_on_matrix_product, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (hA a)

end Stable

theorem pow_map_matrix_bound {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  funext
  simp [mulVec_apply_x, Finset.sum_apply]

namespace field_reduction_structure
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O}
  {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (reduction_data : field_reduction_structure T ω P 𝔓 u f)

theorem J_maps_to_good_submodule (A : reduction_data.T'.Sub κ) : stable_under_scalars T ω (reduction_data.J κ A) := (reduction_data.field_reduction_3 _).1 ⟨A, rfl⟩

theorem J_left_inverse_on_good {S : T.Sub (κ × D)} (hS : stable_under_scalars T ω S) : reduction_data.J κ (reduction_data.J_inverse_jacobian_operator S) = S := by
  obtain ⟨A, hA⟩ := (reduction_data.field_reduction_3 S).2 hS
  have h : ∃ A, reduction_data.J κ A = S := ⟨A, hA⟩
  unfold J_inverse_jacobian_operator
  rw [dif_pos h]
  exact h.choose_spec

theorem J_preserves_inf_submodule_embedding_lattice_preservation (A B : reduction_data.T'.Sub κ) : reduction_data.J κ (A ⊓ B) = reduction_data.J κ A ⊓ reduction_data.J κ B := by
  have hC := reduction_data.J_left_inverse_on_good (is_good_submodule_inf (reduction_data.J_maps_to_good_submodule A) (reduction_data.J_maps_to_good_submodule B))
  have key : A ⊓ B = reduction_data.J_inverse_jacobian_operator (reduction_data.J κ A ⊓ reduction_data.J κ B) := by
    apply le_antisymm
    · apply (reduction_data.J κ).le_iff_le.1
      rw [hC]
      exact le_inf ((reduction_data.J κ).monotone inf_le_left) ((reduction_data.J κ).monotone inf_le_right)
    · apply le_inf
      · apply (reduction_data.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_left
      · apply (reduction_data.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_right
  rw [key, hC]

theorem J_preserves_sup_submodule_embedding_lattice_preservation (A B : reduction_data.T'.Sub κ) : reduction_data.J κ (A ⊔ B) = reduction_data.J κ A ⊔ reduction_data.J κ B := by
  have hC := reduction_data.J_left_inverse_on_good (is_good_submodule_sup (reduction_data.J_maps_to_good_submodule A) (reduction_data.J_maps_to_good_submodule B))
  have key : A ⊔ B = reduction_data.J_inverse_jacobian_operator (reduction_data.J κ A ⊔ reduction_data.J κ B) := by
    apply le_antisymm
    · apply sup_le
      · apply (reduction_data.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_left
      · apply (reduction_data.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_right
    · apply (reduction_data.J κ).le_iff_le.1
      rw [hC]
      exact sup_le ((reduction_data.J κ).monotone le_sup_left) ((reduction_data.J κ).monotone le_sup_right)
  rw [key, hC]

end field_reduction_structure

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem pl_prime_property (ℓ : Nat.Primes) : (h.A.pl ℓ).T.scalar_map_padic_val_property ℓ := fun S hS q hq => h.A.cross_rel ℓ S hS q hq

theorem toF_scalar_identity_matrix {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, Matrix.one_apply, hij]

theorem map_smul_le {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, entropy_decomposition_determinant.matrix_vec_mul_smul, entropy_decomposition_determinant.gl_rep_one]
  exact S.1.smul_mem c hx

theorem scalar_matrix_map_eq_submodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.map_smul_le S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (h.map_smul_le S _)

theorem e_commutes_with_matrix_map {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (matrix_map_int_to_ring ℚ (at_4 h.ω t)) := by
  rw [h.e_map, field_matrix_toF_int_cast_map h.ω h.b h.b_eq]

theorem e_commutes_with_preimage {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ') :
    h.e κ (S.preimage_2 (toF t)) = (h.e κ' S).preimage_2 (matrix_map_int_to_ring ℚ (at_4 h.ω t)) := by
  rw [h.filter_extension, field_matrix_toF_int_cast_map h.ω h.b h.b_eq]

theorem localized_e_is_good (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    stable_under_scalars (h.A.pl ℓ).T h.ω (h.A.conjugate_tau ℓ (h.e κ S)) := fun a => by
  unfold scalar_matrix_subobject_map subobject_map_matrix
  calc (h.A.conjugate_tau ℓ (h.e κ S)).map (at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.conjugate_tau ℓ ((h.e κ S).map (matrix_map_int_to_ring ℚ (at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.op_commutes_with ℓ _ _
    _ = h.A.conjugate_tau ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.e_commutes_with_matrix_map]
    _ ≤ h.A.conjugate_tau ℓ (h.e κ S) := by
        apply (h.A.conjugate_tau ℓ).monotone
        apply OrderHomClass.mono
        rw [toF_scalar_identity_matrix]
        exact h.map_smul_le S _

theorem field_ext_join_apply_eq (ℓ : Nat.Primes) {U U' : h.W.M.Sub Unit} (hU : U ∈ h.W.step_family) (hU' : U' ∈ h.W.step_family) :
    h.A.conjugate_tau ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.conjugate_tau ℓ (h.e Unit U) ⊔ h.A.conjugate_tau ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.step_agree x a hx, h.step_agree x' a' hx', h.poly_eq_of_sum_type, h.poly_eq_of_sum_type, h.A.eq_submodule_elimination_and_entropy, h.A.eq_submodule_elimination_and_entropy]
  have hs : matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (fun _ : h.D => (h.A.F x).step a) ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (fun _ : h.D => (h.A.F x').step a') =
      matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (fun _ : h.D => (h.A.F x).step a ⊔ (h.A.F x').step a') :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.pi_sup_distrib (fun _ : h.D => (h.A.F x).step a) (fun _ : h.D => (h.A.F x').step a')).symm
  rw [hs, h.A.eq_submodule_elimination_and_entropy, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.pi_sup_distrib (fun _ : h.D => h.A.conjugate_tau ℓ ((h.A.F x).step a)) (fun _ : h.D => h.A.conjugate_tau ℓ ((h.A.F x').step a'))

end Ext

end additive_combinatorics_sieve.Field
