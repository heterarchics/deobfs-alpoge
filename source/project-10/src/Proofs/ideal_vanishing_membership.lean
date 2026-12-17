import Proofs.tower_equidistribution_conjectures
import Proofs.graded_ideal_witt_constructions

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem ideal_trivial_if_degree_nonpositive {I : grid_index_type dep} (h : dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : tree_node_tree_pullback_submodule dep, 0 < indicator_function_graded_ideal_witt_constructions Finset.univ v.1.1 * monomial_weight p v := fun v => by
    simp only [indicator_function_graded_ideal_witt_constructions, Finset.mem_univ, ↓reduceIte, one_mul, monomial_weight]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (indicator_function_graded_ideal_witt_constructions Finset.univ v.1.1 * monomial_weight p v) :=
    Finset.sum_pos (fun v boolean_component_weight => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 boolean_component_weight))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem ev_zero_implies_comap_submodule_membership {z : ι → ℤ} {F : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep}
    (h : ev (alg_closure_zmod_p_unitary_approximation_setup p) dep (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) F = 0) :
    F ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) (indicator_function_graded_ideal_witt_constructions Finset.univ) 0 := by
  rw [ideal_membership_iff_vanishing_derivatives]
  intro I hI
  rw [ideal_trivial_if_degree_nonpositive hI, diameter_zero, Module.End.one_apply, h]

theorem polynomial_vanishing_membership_power_of_two_bounds_2 : polynomial_vanishing_membership_power_of_two_bounds_3 := by
  intro p _ ι _ _ dep π E hD N x z ws T _ h_intro_20 hz
  set S := ⨆ w ∈ ws, (weight_le_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (indicator_function_graded_ideal_witt_constructions T) x).map (LinearMap.mulLeft (alg_closure_zmod_p_unitary_approximation_setup p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N := by
      rw [← hD.ker N h_intro_20, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.lifting_bound N h_intro_20]
  set b := ⨆ w ∈ ws, dual_annihilator_of_submodule p dep (alg_closure_zmod_p_unitary_approximation_setup p) N (comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) w) (indicator_function_graded_ideal_witt_constructions T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v boolean_component_weight
  have hw : ∀ w ∈ ws, v.1 ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) w) (indicator_function_graded_ideal_witt_constructions T) x := fun w hw => by
    have hle : dual_annihilator_of_submodule p dep (alg_closure_zmod_p_unitary_approximation_setup p) N (comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) w) (indicator_function_graded_ideal_witt_constructions T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle boolean_component_weight
    rwa [dual_annihilator_of_submodule, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have house_one_le_one_house_function_and_theta_polynomials :
      E z ∈ (weight_le_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (indicator_function_graded_ideal_witt_constructions Finset.univ) 0).map (LinearMap.mulLeft (alg_closure_zmod_p_unitary_approximation_setup p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, weight_le_submodule_graded_ideal_witt_constructions_3, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions Finset.univ) 0 ≤ 0
    rw [weighted_finsupp_weight_graded_ideal_witt_constructions, map_zero]
  have h_radius_bound_2 := Submodule.mem_map_of_mem (f := π N) house_one_le_one_house_function_and_theta_polynomials
  rw [hD.lifting_bound N h_intro_20, dual_annihilator_of_submodule, Submodule.mem_dualAnnihilator] at h_radius_bound_2
  exact h_radius_bound_2 v (ev_zero_implies_comap_submodule_membership (hz v.1 v.2 hw))

end bounded_height_framework.power_of_two_bounds_2
