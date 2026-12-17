module
public import Proofs.submodule_matrix_evaluation
public import Proofs.counting_function_matrix
import Proofs.scaled_power_increment_density
import Proofs.matrix_subobject_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.lattice_integral_bounds
open ring_like_structure_on_relation matroid_structure_entropy_decomposition_determinant_4.Sub

variable {T : ring_like_structure_on_relation} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem o_in_C_unit : T.o ∈ T.C Unit := ring_like_structure_on_relation.sub_pow_unit_eq_id T.o ▸ ring_like_structure_on_relation.pow_in_class

omit [Fintype ρ] in
theorem integer_matrix_condition_implication [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : has_standard_column_property v) : surjective_pair_condition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hc j' j]
  split_ifs <;> simp_all

theorem scaling_commutes_with_vmap (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.nat_poly_bound_growth_bound_predicates t (U.vec_single_of_vanishing v) = (T.nat_poly_bound_growth_bound_predicates t U).vec_single_of_vanishing v :=
  ring_like_structure_on_relation.phi_map_matrix_commutes t (Matrix.of fun i _ => v i) hU

theorem orbit_monotone_irreducible_component_dimension_3 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.theta_image_set S ≤ T.theta_image_set S' :=
  ring_like_structure_on_relation.extreme_closure_le hS (ring_like_structure_on_relation.extreme_closure_properties hS' ho).1 (le.trans (ring_like_structure_on_relation.extreme_closure_properties hS' ho).2.1)

theorem id_on_special (h : T.is_admissible_sub S) : T.theta_image_set S = S :=
  le_antisymm (ring_like_structure_on_relation.extreme_closure_le h.1 h le_rfl) (ring_like_structure_on_relation.extreme_closure_properties h.1 h.2.1).2.1

theorem ratio_bound_by_lattice_integral_bounds (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.cross_rel S φ / φ ≤ T.rank_in_subset (T.theta_image_set S) :=
  ge_of_tendsto (ring_like_structure_on_relation.extreme_closure_properties hS ho).2.2 (Filter.eventually_atTop.2 ⟨φ, fun _ hψ =>
    symmetric_excess_distance.monotone_ratio_on_positive hS ho hφ (hφ.trans_le hψ) hψ⟩)

theorem trans_degree_le_card (ho : S ≤ T.o.pow ρ) : T.rank_in_subset S ≤ Fintype.card ρ := by
  have h := scaled_increment_density.rel_scaled_sub_full_space_bound ho (φ := 1) zero_le_one
  rw [one_mul] at h
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) h

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.is_admissible_sub (U i))
include hU

theorem norm_bound_by_pow : matrix_image v U ≤ T.o.pow ρ :=
  symmetric_excess_distance.matrix_sub_le_pow v fun i => ring_like_structure_on_relation.sub_pow_unit_eq_id T.o ▸ (hU i).2.1

theorem norm_subadditivity_lattice_integral_bounds : T.rank_in_subset (T.theta_image_set (matrix_image v U)) ≤ ∑ i, T.rank_in_subset (U i) := by
  have h := symmetric_excess_distance.integer_matrix_length_difference v hU (fun _ => (ring_like_structure_on_relation.bottom_is_valid (T := T)).1) fun _ => bot_le
  have hb : matrix_image v (fun _ : κ => (⊥ : T.Sub Unit)) = ⊥ := by simp [matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing]
  rw [hb, id_on_special ring_like_structure_on_relation.bottom_is_valid.1] at h
  simpa [(ring_like_structure_on_relation.bottom_is_valid (T := T) (ι := ρ)).2, (ring_like_structure_on_relation.bottom_is_valid (T := T) (ι := Unit)).2] using h

theorem orthogonal_decomposition_bound [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.rank_in_subset (U (c j)) ≤ T.cross_rel (matrix_image v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => U (c j)).preimage_2 (ite_choice ℤ e) ≤ matrix_image v U := by
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup] at hx
    have hx' : x = ∑ j, fun i => v i (c j) • x j := by
      funext i; simp [Finset.sum_apply, hc]
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => symmetric_excess_distance.column_bound_single v U (c j) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨x j, hx j, by
      funext i; exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have h_submodule_pow_le : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ρ) = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : ρ => T.nat_poly_bound_growth_bound_predicates φ (T.o.pow Unit)).preimage_2 (ite_choice ℤ e) := by
    rw [ring_like_structure_on_relation.power_le_exp_ge_two φ o_in_C_unit, ring_like_structure_on_relation.sub_pow_unit_eq_id]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]; rfl
  have h₁ : ite_choice ℤ e * ite_choice ℤ e.symm = 1 := by rw [diagonal_matrix_mul, Equiv.symm_comp_self, diagonal_matrix_id]
  have h₂ : ite_choice ℤ e.symm * ite_choice ℤ e = 1 := by rw [diagonal_matrix_mul, Equiv.self_comp_symm, diagonal_matrix_id]
  have key : T.cross_rel ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => U (c j)).preimage_2 (ite_choice ℤ e)) φ = ∑ j, T.cross_rel (U (c j)) φ := by
    unfold ring_like_structure_on_relation.cross_rel
    rw [h_submodule_pow_le, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 h₂ h₁, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 h₂ h₁, distance_structure_entropy_decomposition_determinant.rel_map_left_inverse _ h₁, distance_structure_entropy_decomposition_determinant.rel_pi_eq_sum_submodule_relation_properties,
      ENNReal.toReal_sum fun j _ => scaled_increment_density.rel_finite_for_pow_element (hU (c j)).2.1 hφ.le]
  have hell : ∀ j, T.cross_rel (U (c j)) φ = φ * T.rank_in_subset (U (c j)) := fun j =>
    (ring_like_structure_on_relation.linear_iff_weight_is_linear (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le
  calc ∑ j, T.rank_in_subset (U (c j)) = T.cross_rel ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => U (c j)).preimage_2 (ite_choice ℤ e)) φ / φ := by
        rw [key, Finset.sum_congr rfl fun j _ => hell j, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (symmetric_excess_distance.monotone_in_subset (norm_bound_by_pow hU) hD φ) hφ.le

omit hU in
theorem weighted_sum_upper_bound_lattice_integral_bounds {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.is_infimum_in_C (Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.nat_poly_bound_growth_bound_predicates (-b) ((A b).vec_single_of_vanishing w) ≤ S) : U.vec_single_of_vanishing w ≤ S := by
  obtain ⟨complement_exists_2, bound_monotone_exponent, h_cover_4⟩ := h
  have hB := T.inf_map_2 (Matrix.of fun i (_ : Unit) => w i) U complement_exists_2 S hS
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 ((h_cover_4 _ hB ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (bound_monotone_exponent _ ⟨b, rfl⟩) (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ?_)
  rw [← ring_like_structure_on_relation.phi_map_matrix_commutes (-b) _ (hA b)]
  exact le b

end entropy_decomposition_determinant.lattice_integral_bounds
