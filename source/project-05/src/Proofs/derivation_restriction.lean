module
public import Proofs.trivial_index_gluing
public import Proofs.jacobian_derivation_vanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial derivations_and_power_series_independence

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def restrict_derivation_to_subalgebra_derivation_height_main {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    rw [Algebra.smul_def, Derivation.leibniz, derivative_of_polys_vanishes, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem restrict_derivation_applies_same_derivation_height_main {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) (y : K) :
    restrict_derivation_to_subalgebra_derivation_height_main (k := k) δ y = δ y := rfl

theorem gluing_data_structure_derivation_height_main.derivation_span_is_full (ω : gluing_data_structure_derivation_height_main ρ) (homogeneous_submodule_as_span : ω.derivation_vanishing_property_good_points_derivations) (Z : number_field_data_structure_derivations_and_power_series_independence k r) (morphism_evaluation_at_points : ω.base_point_condition Z.o Z.ξ) :
    Submodule.span Z.K (Set.range fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) = ⊤ := by
  by_contra kernel_nonzero
  obtain ⟨f, rational_in_zmultiples_implies_zero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr kernel_nonzero)
  set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, v i * w i := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
    intro u
    simp
  have group_convolution_form : ∀ a, Z.submodule_x ω.trivial_index_instantiation a (∑ i, v i • Z.D i) = 0 := by
    intro a
    have h : Z.submodule_x ω.trivial_index_instantiation a (∑ i, v i • Z.D i) = f (fun i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) := by
      rw [hf]
      simp only [number_field_data_structure_derivations_and_power_series_independence.submodule_x, hδ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
  have h_forall_b_y := homogeneous_submodule_as_span Z.K Z.o Z.ξ morphism_evaluation_at_points (restrict_derivation_to_subalgebra_derivation_height_main (∑ i, v i • Z.D i)) fun a => group_convolution_form a
  have h_delta_nonneg : ∑ i, v i • Z.D i = 0 :=
    derivation_zero_on_generating_set_is_zero Z.ξ Z.adjoin _ fun l => h_forall_b_y l
  have cons_le_sum_pairs : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v h_delta_nonneg
  exact rational_in_zmultiples_implies_zero (LinearMap.ext fun w => by simp [hf, cons_le_sum_pairs])

theorem gluing_data_structure_derivation_height_main.derivation_commutator_identity_derivation_height_main (ω : gluing_data_structure_derivation_height_main ρ) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ω.ring_like_structure_on_relation) (Z : number_field_data_structure_derivations_and_power_series_independence k r) (morphism_evaluation_at_points : ω.base_point_condition Z.o Z.ξ)
    (a : Fin ω.g) (δ δ' : Derivation ℚ Z.K Z.K) :
    δ (Z.submodule_x ω.trivial_index_instantiation a δ') - δ' (Z.submodule_x ω.trivial_index_instantiation a δ) = Z.submodule_x ω.trivial_index_instantiation a ⁅δ, δ'⁆ := by
  have h := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat Z.K Z.o Z.ξ morphism_evaluation_at_points a (restrict_derivation_to_subalgebra_derivation_height_main δ) (restrict_derivation_to_subalgebra_derivation_height_main δ')
  simpa [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, number_field_data_structure_derivations_and_power_series_independence.submodule_x, Derivation.commutator_apply] using h

end valuation_height_bounds_4.derivation_height_main
