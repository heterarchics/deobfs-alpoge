module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private def coeffs_to_mv_polynomial {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem coeffs_to_mv_polynomial_coeff {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (coeffs_to_mv_polynomial S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem coeffs_to_mv_polynomial_coeff_in_subfield {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (coeffs_to_mv_polynomial S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem coeffs_to_mv_polynomial_support_subset {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (coeffs_to_mv_polynomial S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem coeffs_to_mv_polynomial_eq_self {X : Type*} (Q : MvPolynomial X ℂ) :
    coeffs_to_mv_polynomial Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem bivariate_degree_filter
    {Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, left_degree m = d ∧ right_degree m = e) (d' e' : ℕ) :
    double_weighted_homogeneous_component d' e' Q = Q ∨ double_weighted_homogeneous_component d' e' Q = 0 := by
  unfold double_weighted_homogeneous_component
  by_cases hde : d' = d ∧ e' = e
  · left
    obtain ⟨rfl, rfl⟩ := hde
    rw [Finset.filter_true_of_mem hQ]
    exact support_sum_monomial_coeff Q
  · right
    rw [Finset.filter_false_of_mem]
    · simp
    · rintro m hm ⟨h1, h2⟩
      exact hde ⟨h1.symm.trans (hQ m hm).1, h2.symm.trans (hQ m hm).2⟩

private theorem vanishing_implies_membership_gaussian_theta_transformations
    (hcomp : vanishing_characterization_gaussian_theta_transformations g M) (exp_nilpotent_intertiner : polynomial_summability g M) (hM : 0 < M)
    {Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, left_degree m = d ∧ right_degree m = e)
    (hF : ∀ A v, mv_poly_theta_eval Q A v = 0) : Q ∈ vanishing_ideal_gaussian_theta_transformations_2 g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have ratio_le_sum_cross : eval (sum_elim_theta_map M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := exp_nilpotent_intertiner hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases bivariate_degree_filter hQ d' e' with h | h
  · rw [h]; exact ratio_le_sum_cross
  · rw [h]; exact map_zero _

private theorem complex_vanishing_implies_rational_vanishing
    (hfin : finite_solution_set_gaussian_theta_transformations g M) (exp_nilpotent_intertiner : polynomial_summability g M)
    (huniq : rational_matrix_uniqueness g) (h_det_bound : denominator_bound_property_gaussian_theta_transformations g M) (hM : 0 < M)
    {Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      eval (sum_elim_theta_map M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : mv_poly_theta_eval Q A v = 0 := by
  have h := huniq (M ^ 2) (fun galois_representation_structure_sigma_decomposition_and_lattice => mv_poly_theta_eval Q galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro galois_representation_structure_sigma_decomposition_and_lattice kernel_nonzero
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
    exact (h_det_bound hfin hM m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := exp_nilpotent_intertiner hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem span_membership_from_vanishing_gaussian_theta_transformations
    (hcomp : vanishing_characterization_gaussian_theta_transformations g M) (hfin : finite_solution_set_gaussian_theta_transformations g M)
    (exp_nilpotent_intertiner : polynomial_summability g M) (h_det_bound : denominator_bound_property_gaussian_theta_transformations g M)
    (existence_of_differentiable_determinant_function : subfield_span_property) (hM : 0 < M)
    {Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, left_degree m = d ∧ right_degree m = e)
    (hF : ∀ A v, mv_poly_theta_eval Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ |
      P ∈ vanishing_ideal_gaussian_theta_transformations_2 g M ∧ ∀ m, P.coeff m ∈ cyclotomic_subfield M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun galois_representation_structure_sigma_decomposition_and_lattice m =>
      theta_series_at_point (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2
  have ha : ∀ j s, a j s ∈ cyclotomic_subfield M := fun j s => (h_det_bound hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ galois_representation_structure_sigma_decomposition_and_lattice, mv_poly_theta_eval (coeffs_to_mv_polynomial S q) galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 =
      ∑ s, q s * a galois_representation_structure_sigma_decomposition_and_lattice s := by
    intro q galois_representation_structure_sigma_decomposition_and_lattice
    unfold mv_poly_theta_eval
    rw [Finset.sum_subset (coeffs_to_mv_polynomial_support_subset S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeffs_to_mv_polynomial_coeff]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, coeffs_to_mv_polynomial_eq_self]
    exact hF j.1 j.2
  have h_deformation := existence_of_differentiable_determinant_function (cyclotomic_subfield M) S _ a ha _ hp
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := Submodule.mem_map_of_mem (f := coeffs_to_mv_polynomial S) h_deformation
  rw [Submodule.map_span, coeffs_to_mv_polynomial_eq_self] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  refine Submodule.span_mono ?_ map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  rintro _ ⟨q, ⟨h_q_eval_y_in_k, zero_character_bounded_denominator⟩, rfl⟩
  refine ⟨vanishing_implies_membership_gaussian_theta_transformations hcomp exp_nilpotent_intertiner hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (coeffs_to_mv_polynomial_support_subset S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact zero_character_bounded_denominator (A, v)
  · exact coeffs_to_mv_polynomial_coeff_in_subfield S q h_q_eval_y_in_k

theorem alternative_main_conclusion : alternative_main_conclusion_2 := by
  intro g M hcomp hfin exp_nilpotent_intertiner huniq h_det_bound existence_of_differentiable_determinant_function hM P hP
  classical
  set B := P.support.image fun m => (left_degree m, right_degree m)
  have hsum : ∑ de ∈ B, double_weighted_homogeneous_component de.1 de.2 P = P := by
    unfold double_weighted_homogeneous_component
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => left_degree m = de.1 ∧ right_degree m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (left_degree m, right_degree m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine span_membership_from_vanishing_gaussian_theta_transformations hcomp hfin exp_nilpotent_intertiner h_det_bound existence_of_differentiable_determinant_function hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact complex_vanishing_implies_rational_vanishing hfin exp_nilpotent_intertiner huniq h_det_bound hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end bounded_height_framework_2.gaussian_theta_transformations
