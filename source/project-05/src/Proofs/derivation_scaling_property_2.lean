module
public import Proofs.derivation_height_bounds
public import Proofs.derivation_linear_combination_2
public import Proofs.derivation_annihilator
public import Proofs.embedding_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial

namespace derivation_decomposition

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_sum_equals_kernel_evaluation (ω : gluing_data_structure_derivation_height_main ρ) {E C L : Type} [Field E] [Field C] [Field L] [Algebra k C]
    [Algebra E C] [Algebra k L] [Algebra C L] [Algebra E L] [IsScalarTower k C L] [IsScalarTower E C L]
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → L) (D : L → L) (i : Fin p) :
    ∑ l, aeval z (∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)) * D (z l) =
      ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o z D := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum, map_smul, aeval_map_algebraMap, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E C L, mul_assoc]

theorem evaluation_agrees_with_map_on_stalk (ω : gluing_data_structure_derivation_height_main ρ) {C L : Type} [Field C] [Field L] [Algebra k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] (a : Fin ω.g) (o : Fin (r + 1)) (y : Fin (r + 1) → C) (D' : C → C) (D : L → L)
    (h : ∀ f, D (algebraMap C L f) = algebraMap C L (D' f)) :
    ω.gen_element_of_index_schanuel_main_existence a o (fun l => algebraMap C L (y l)) D = algebraMap C L (ω.gen_element_of_index_schanuel_main_existence a o y D') := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algebraMap_apply]
  rfl

end derivation_decomposition

theorem trace_product_def : derivation_decomposition := by
  intro k _ _ r ι ρ hρ ω G hω E C K _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC p lam is_homogeneous_2
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨m, y, t, ht⟩ := derivation_decomposition.derivation_linear_combination ω hω hξ hK hC lam is_homogeneous_2
  let q : Fin p → Fin (r + 1) → MvPolynomial (Fin (r + 1)) C := fun i l =>
    ∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)
  obtain ⟨C₁, _, _, _, x, hxs, hxD⟩ := derivation_decomposition.existence_specialized_roots hK q y t fun D i => by
    rw [derivation_decomposition.aeval_sum_equals_kernel_evaluation ω lam o ξ D i]; exact ht D i
  letI : Algebra k C₁ := ((algebraMap C C₁).comp (algebraMap k C)).toAlgebra
  haveI : IsScalarTower k C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : ω.base_point_condition o x := by
    refine ⟨hξ.1, ?_, fun i => ?_⟩
    · have := hxs (X o - 1) (by simp [hξ.2.1])
      simpa [sub_eq_zero] using this
    · have := hxs (map (algebraMap k C) (ρ i)) (by rw [aeval_map_algebraMap]; exact hξ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  obtain ⟨s, o', indexed_scalar_family, hs, hy, complex_sign_to_zmod2⟩ := derivation_decomposition.main_existence_theorem (C := C) hρ G hx
  refine ⟨s.card, o', indexed_scalar_family, hs, hy, fun D D' h_eq_13 i => ?_⟩
  haveI : IsScalarTower k E (AlgebraicClosure C) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C (AlgebraicClosure C), IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨approximation_admissibility, h_diff_det⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := E) (C := C) (K := (AlgebraicClosure C)) D'
  have h1 : algebraMap C (AlgebraicClosure C) (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' indexed_scalar_family D') =
      ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' (fun l => algebraMap C (AlgebraicClosure C) (indexed_scalar_family l)) approximation_admissibility := by
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      derivation_decomposition.evaluation_agrees_with_map_on_stalk ω _ o' indexed_scalar_family D' approximation_admissibility h_diff_det]
  have h2 : ∀ σ : C₁ →ₐ[C] (AlgebraicClosure C), ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o (fun l => σ (x l)) approximation_admissibility =
      ∑ j, algebraMap C (AlgebraicClosure C) (t i j) * approximation_admissibility (algebraMap C (AlgebraicClosure C) (y j)) := fun σ => by
    rw [← derivation_decomposition.aeval_sum_equals_kernel_evaluation (C := C) ω lam o (fun l => σ (x l)) approximation_admissibility i, ← hxD (AlgebraicClosure C) σ approximation_admissibility i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [comp_aeval_apply]
  have h3 : ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' indexed_scalar_family D' = s.card • ∑ j, t i j * D' (y j) := by
    apply (algebraMap C (AlgebraicClosure C)).injective
    rw [h1, map_nsmul]
    have boolean_component_weight := fun a => complex_sign_to_zmod2 (approximation_admissibility.restrictScalars k) a
    simp only [Derivation.coe_restrictScalars] at boolean_component_weight
    simp only [boolean_component_weight, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h2, Finset.sum_const, map_sum, map_mul, h_diff_det]
  rw [h3, map_nsmul, ht D i]
  simp only [map_sum, map_mul, h_eq_13]

end valuation_height_bounds_4.derivation_height_main
