import Proofs.transfer_structure_congruence
import Proofs.lie_algebra_ad_stability
import Proofs.arc_relation_property
import Proofs.orthogonality_matrix_construction
import Proofs.lie_algebra_normalizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
open Matrix almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y z : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {a : vec_2 D.n ℚ}
theorem bilinear_form_vanishes_on_ker (d : D.shift_deriv U = U) : ∀ a ∈ real_span_lie U, ∀ z ∈ real_span_lie (D.exists_commute U), fixed_subfield_def D a z = 0 := fun a m z c => by
  refine (toBilin'_apply' _ _ _).symm.trans ((real_span_le_iff (W := LinearMap.ker (toBilin' (transpose_relation D.L ℝ) a))).2 (fun w k =>
    (toBilin'_apply' _ _ _).trans ((dot_product_symmetry _ _).trans (rational_orthogonality_lifts_to_real (fun x hx => ?_) a m))) c)
  have : D.shift_deriv U ≤ LinearMap.ker (toBilin' (transpose_relation D.L ℚ) w) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, u', -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [← neg_eq_zero, ← ad_skew_orthogonality, mem_iff_ad_zero.1 k u hu, zero_dotProduct])
  exact (toBilin'_apply' _ _ _).symm.trans (this (d.ge hx))
theorem ad_kernel_is_subalgebra (a : vec_2 D.n ℚ) : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun x m x' m' => by
  rw [LinearMap.mem_ker, mulVecLin_apply] at m m' ⊢
  rw [twisted_discriminant, m, m', ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
theorem dual_annihilation_implies_ad_kernel_membership (h : spectral_sl2_analytic D y a) : y ∈ real_span_lie (LinearMap.ker (ad D.L ℚ a).mulVecLin) := toR_mem_span_toR.2 fun φ => by
  rw [LinearMap.mem_ker, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, show ad D.L ℝ y *ᵥ int_to_rat_coe a = 0 from h, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem ker_contains_implies_in_preimage (h : U ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin) : a ∈ D.exists_commute U := mem_iff_ad_zero.2 fun x m => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℚ a *ᵥ x = 0 from h m, neg_zero]
theorem positive_form_kernel_trivial (h : y ∈ D.X) (e : ad D.L ℝ y *ᵥ z = 0) (p : 0 ≤ fixed_subfield_def D z z) : z = 0 := by_contra fun d => by
  have := quadratic_form_negativity h d
  rw [e, mulVec_zero, smul_zero, add_zero] at this
  exact this.not_ge p
theorem norm_zero_implies_element_zero (h : int_to_rat_coe a = 0) : a = 0 := funext fun i => Rat.cast_eq_zero.1 (congrFun h i)
theorem top_contains_X (h : y ∈ D.X) : D.compatible_tau_lie ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
theorem M_of : step_2_commutator_property := fun D => by
  have le_H_plus_one_times_pi := main_result_assembly_simultaneous_diagonalization_lie lie_algebra_property_instance lie_instance arc_relation_property_instance eventual_algebraicity_holds
  have field_descent_valuation_3 := lie_algebra_normalizer_from_invariant lie_algebra_property_instance lie_instance le_H_plus_one_times_pi (main_existence_result_simultaneous_diagonalization_lie lie_algebra_property_instance lie_instance arc_relation_property_instance)
  refine ⟨?_, fun y h => ⟨fun a => ⟨fun k => mem_span_iff_ad_zero.1 (coe_mem_real_span k) y (projection_satisfies_relation h).2.2, fun k =>
    ker_contains_implies_in_preimage (sInf_le ⟨ad_kernel_is_subalgebra a, dual_annihilation_implies_ad_kernel_membership k⟩)⟩, fun _ => positive_form_kernel_trivial h, fun _ => bilinear_form_vanishes_on_ker⟩⟩
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨U, -, t0, w_is_grade_zero⟩ := (field_descent_valuation_3 D ⊤ D.y₀).1 (top_contains_X y0_in_domain_X)
  have w : ∀ y ∈ D.X, y ∈ D.shifted_set U D.y₀ := fun y m => w_is_grade_zero ▸ ⟨m, mem_real_span_top⟩
  obtain ⟨tt, entrywise_differentiability_quadratic_form_factorization, -⟩ := (field_descent_valuation_3 D U _).2 t0
  have fiber_norm_scaling : ∀ y V, D.compatible_tau_lie V y → (∀ x ∈ D.X, x - y ∈ real_span_lie V) → D.pp y ≤ real_span_lie V := fun y V v k b p => by
    obtain ⟨x, -, a, e⟩ := local_subalgebra_separation lie_algebra_property_instance lie_instance arc_relation_property_instance v.1 Filter.univ_mem p
    exact (e _ (sub_implies_lie_sub v.2.1) (ad_real_span_closure v.2.2)).1 (k x a)
  have torus_element : ∀ y ∈ D.X, ∀ v, ad D.L ℝ y *ᵥ v ∈ real_span_lie U := fun y m v => fiber_norm_scaling y U (tt y (w y m)).1 (fun x a => by
    simpa using sub_mem (w x a).2 (w y m).2) ⟨v, rfl⟩
  have unit_is_type_valued : ∀ y ∈ D.X, y ∈ real_span_lie U := fun y m => by
    obtain ⟨a, ha, c⟩ := (le_H_plus_one_times_pi D U y (tt y (w y m)).1).2.2.1
    have z : ad D.L ℝ (y - a) * ad D.L ℝ y = 0 := matrix_bilinear_form_injective fun u v => by
      rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 c _ (torus_element y m v), neg_zero, zero_mulVec]
    have e := ad_self_zero (L := D.L) (y - a)
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mem_span_iff_ad_zero.1 c a ha, sub_zero] at e
    rwa [sub_eq_zero.1 (positive_form_kernel_trivial m e (by
      rw [fixed_subfield_def, sub_dotProduct, show a ⬝ᵥ _ = 0 from bilinear_form_vanishes_on_ker entrywise_differentiability_quadratic_form_factorization a ha _ c, dot_product_symmetry, ad_trace_bilinear_form, z, trace_zero, sub_zero]))]
  have param_bound : ∀ a, a ∈ D.exists_commute U ↔ ∀ x ∈ D.X, spectral_sl2_analytic D x a := fun a => ⟨fun k x m => mem_span_iff_ad_zero.1 (coe_mem_real_span k) x (unit_is_type_valued x m), fun k =>
    ker_contains_implies_in_preimage (t0.2 _ (ad_kernel_is_subalgebra a) (inf_le_right.trans (fiber_norm_scaling _ _ (strong_implies_weak_condition ⟨y0_in_domain_X, ad_kernel_is_subalgebra a, dual_annihilation_implies_ad_kernel_membership (k _ y0_in_domain_X)⟩) fun x b =>
      sub_mem (dual_annihilation_implies_ad_kernel_membership (k x b)) (dual_annihilation_implies_ad_kernel_membership (k _ y0_in_domain_X)))))⟩
  refine ⟨U, ⟨Submodule.disjoint_def.2 fun a m k => norm_zero_implies_element_zero (nondegenerate_on_span t0.1 _ (coe_mem_real_span m) fun x b =>
    (dot_product_symmetry _ _).trans (bilinear_form_vanishes_on_ker entrywise_differentiability_quadratic_form_factorization x b _ (coe_mem_real_span k))), codisjoint_iff_le_sup.2 fun z _ => ?_⟩, param_bound, fun y m =>
      ⟨tt y (w y m), unit_is_type_valued y m, fun V v => ((field_descent_valuation_3 D V y).2 v).2.2 U _ t0.1 fun x a => w x a.1⟩⟩
  obtain ⟨b, m, k⟩ := orthogonal_complement_projection (L := D.L) U (fun w a k => norm_zero_implies_element_zero (nondegenerate_on_span t0.1 _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k))) z
  refine Submodule.mem_sup.2 ⟨b, m, z - b, (param_bound _).2 fun x a => nondegenerate_on_span (top_contains_X a) _ mem_real_span_top fun v _ => ?_, add_sub_cancel _ _⟩
  rw [ad_skew_orthogonality, rational_orthogonality_lifts_to_real k _ (torus_element x a v), neg_zero]

end almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
