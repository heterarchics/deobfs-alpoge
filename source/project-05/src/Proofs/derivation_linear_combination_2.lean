module
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_decomposition
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace derivation_linear_combination

def weighted_sum_of_generators (ω : gluing_data_structure_derivation_height_main ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) : Derivation E K K →ₗ[K] K where
  toFun D := ∑ a, lam a • ω.gen_element_of_index_schanuel_main_existence a o ξ D
  map_add' D D' := by
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c D := by
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

theorem derivation_linear_combination_apply_derivation_linear_combination (ω : gluing_data_structure_derivation_height_main ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) (D : Derivation E K K) :
    weighted_sum_of_generators ω o ξ lam D = ∑ a, lam a • ω.gen_element_of_index_schanuel_main_existence a o ξ D := rfl

end derivation_linear_combination

open derivation_linear_combination in
theorem derivation_linear_combination [CharZero k] (ω : gluing_data_structure_derivation_height_main ρ) (hω : ω.ring_like_structure_on_relation)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.base_point_condition o ξ)
    (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (is_homogeneous_2 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0) :
    ∃ (m : ℕ) (y : Fin m → C) (t : Fin p → Fin m → C), ∀ (D : Derivation E K K) i,
      ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j)) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E C x, IsScalarTower.algebraMap_apply k E K x,
      IsScalarTower.algebraMap_apply E C K]
  obtain ⟨m, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := C) hK
  have y_hyp : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  choose degree_bound_with_growth h_deriv_bound_4 using fun j =>
    derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (C := K) (K := K) y_hyp fun l => if l = j then (1 : K) else 0
  have deriv_along_emb_eval : ∀ j l, degree_bound_with_growth j (algebraMap C K (y l)) = if l = j then 1 else 0 := h_deriv_bound_4
  have h_forall_b_y : ∀ d : Derivation E K K, (∀ l, d (algebraMap C K (y l)) = 0) → ∀ i, weighted_sum_of_generators ω o ξ (lam i) d = 0 := by
    intro d hd i
    have h_bound_34 : ∀ f : C, d (algebraMap C K f) = 0 := fun f =>
      derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (d.compAlgebraMap C) (S := Set.range y)
        (by rintro _ ⟨l, rfl⟩; exact hd l) (hy.isAlgebraic_field.isAlgebraic f)
    obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime d h_bound_34
    have h_sum_elim_eq_2 : (⇑v : K → K) = ⇑d := funext boolean_component_weight
    have h := is_homogeneous_2 v i
    rw [h_sum_elim_eq_2] at h
    exact h
  have hconst : ∀ i j, ∃ c : C, algebraMap C K c = weighted_sum_of_generators ω o ξ (lam i) (degree_bound_with_growth j) := by
    intro i j
    refine RingHom.mem_range.mp (hC _ fun v => ?_)
    set v' : Derivation k K K := v.restrictScalars k
    set D' : Derivation k K K := (degree_bound_with_growth j).restrictScalars k
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := fun a => hω K o ξ hξ a v' D'
    obtain ⟨w, hw⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := k) (C := E) (K := K) ⁅v', D'⁆ fun f => by
      rw [Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [(degree_bound_with_growth j).map_algebraMap, map_zero, IsScalarTower.algebraMap_apply E C K, v.map_algebraMap, map_zero,
        sub_zero]
    have hw0 := h_forall_b_y w (fun l => by
      rw [hw, Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [deriv_along_emb_eval, v.map_algebraMap, map_zero, sub_zero]
      split_ifs <;> simp) i
    have h_derivation_eq : (⇑w : K → K) = ⇑(⁅v', D'⁆ : Derivation k K K) := funext hw
    have cons_le_sum_pairs := is_homogeneous_2 v i
    calc v (weighted_sum_of_generators ω o ξ (lam i) (degree_bound_with_growth j)) = ∑ a, lam i a • v (ω.gen_element_of_index_schanuel_main_existence a o ξ (degree_bound_with_growth j)) := by
          rw [derivation_linear_combination_apply_derivation_linear_combination, map_sum]
          exact Finset.sum_congr rfl fun a _ => v.map_smul_of_tower _ _
      _ = ∑ a, lam i a • (degree_bound_with_growth j (ω.gen_element_of_index_schanuel_main_existence a o ξ v) + ω.gen_element_of_index_schanuel_main_existence a o ξ w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [h_derivation_eq, ← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a]
          simp only [v', D', Derivation.coe_restrictScalars]
          ring_nf
      _ = degree_bound_with_growth j (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ v) + weighted_sum_of_generators ω o ξ (lam i) w := by
          rw [derivation_linear_combination_apply_derivation_linear_combination, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_add, (degree_bound_with_growth j).map_smul]
      _ = 0 := by rw [cons_le_sum_pairs, map_zero, hw0, zero_add]
  choose t ht using hconst
  refine ⟨m, y, t, fun D i => ?_⟩
  have happ : ∀ x, (∑ j, D (algebraMap C K (y j)) • degree_bound_with_growth j) x = ∑ j, D (algebraMap C K (y j)) * degree_bound_with_growth j x := by
    intro x
    change Derivation.coeFnAddMonoidHom (∑ j, D (algebraMap C K (y j)) • degree_bound_with_growth j) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hd := h_forall_b_y (D - ∑ j, D (algebraMap C K (y j)) • degree_bound_with_growth j) (fun l => by
    rw [Derivation.sub_apply, happ]
    simp [deriv_along_emb_eval, Finset.sum_ite_eq]) i
  rw [map_sub, map_sum, sub_eq_zero] at hd
  simp only [map_smul, smul_eq_mul] at hd
  rw [← derivation_linear_combination_apply_derivation_linear_combination, hd]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, mul_comm]

end valuation_height_bounds_4.derivation_height_main.derivation_decomposition
