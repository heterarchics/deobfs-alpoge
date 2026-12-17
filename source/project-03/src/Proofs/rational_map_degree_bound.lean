module
public import Proofs.monomial_degree_cardinality
public import Proofs.weighted_homogeneous_vanishing_4
public import Mathlib.Data.Fintype.Option
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

private theorem totalDegree_bound_under_hom {σ : Type} (p : MvPolynomial σ ℤ) : (int_to_ring_map ℚ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem rational_map_linear_combination {g M : ℕ} {η : Type} [DecidablePred (parity_preserving_map (g := g) (M := M))]
    (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) (hn : ∀ σ, n σ ≠ 0 → parity_preserving_map σ) :
    int_to_ring_map ℚ (polynomial_from_integer_function (η := η) n) =
      ∑ i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ},
        n i.1 • int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := η) i.1) := by
  have log_height_bound_2 : ∀ σ, int_to_ring_map ℚ (C (n σ) * monomial_product_gaussian_theta_transformations (η := η) σ) = n σ • int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := η) σ) := by
    intro σ
    rw [map_mul, int_to_ring_map, map_C, zsmul_eq_mul]
    congr 1
  rw [polynomial_from_integer_function, map_sum]
  simp_rw [log_height_bound_2]
  rw [← Fintype.sum_subtype_add_sum_subtype (parity_preserving_map (g := g) (M := M))]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // ¬ parity_preserving_map σ},
      n i.1 • int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := η) i.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : n i.1 = 0 := by
      by_contra h
      exact i.2 (hn i.1 h)
    rw [this, zero_smul]
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, add_zero]

theorem main_theorem_14 : lift_preserves_pair := by
  classical
  intro G G' hL hT g M s P hg hP
  have h_bounded_3 : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨σ₀, n₂, h_lift_preserves_pair⟩ := hg.2.2.2.2.2.2.2.2 P
  obtain ⟨f, hf, hgen⟩ := hP.multivariate_polynomial_ideal_generation hT
  have h_deformation : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f) := fun F hF => by
    obtain ⟨a, ha⟩ := hgen F hF
    exact ⟨(G s)! ^ a, pow_pos (Nat.factorial_pos _) _, ha⟩
  have hfP : ∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := fun j => (hf j).1
  obtain ⟨h_convolution, hn₂, h₀, -, hreg⟩ := (main_equivalence_characterization f hfP h_deformation σ₀ n₂).1 h_lift_preserves_pair
  have hidx : card P.witt_polynomial_data_index_type ≤ s := by
    obtain ⟨τ, _, y, hy, weighted_monomial_function⟩ := hP.sized
    exact le_trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective) weighted_monomial_function.2.1
  let ν := {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ}
  have hν : card ν ≤ G^[2] s := (Fintype.card_subtype_le _).trans (cardinality_bound_by_growth_composition h_bounded_3 (hP.level))
  have h4 : 4 ^ g ≤ G s := four_pow_le_two_pow h_bounded_3 (by have := hP.level; omega)
  have hs1 : s ≤ G^[2] s := h_bounded_3.le_iterate_self 2 s
  have pfaffian_as_determinant_of_submatrix : G s + 1 ≤ G^[2] s := by
    have := h_bounded_3.g_lower_bound_linear (G s)
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
    omega
  have hsum : card P.witt_polynomial_data_index_type + card (Option (Fin (G s))) + card ν ≤ G^[4] s := by
    rw [Fintype.card_option, Fintype.card_fin]
    have h3 : card P.witt_polynomial_data_index_type + (G s + 1) ≤ G^[3] s := h_bounded_3.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hidx.trans hs1) pfaffian_as_determinant_of_submatrix
    have h_g3_fixed : card ν ≤ G^[3] s := h_bounded_3.up hν (by norm_num)
    exact h_bounded_3.norm_add_le_of_le_padic_norm_bounds_and_embeddings h3 h_g3_fixed
  have h_q_2 : G s ≤ G^[4] s := h_bounded_3.up (x := G s) (i := 1) (by simp) (by norm_num)
  let eval_mv_poly_times_discriminant_power : Option (Fin (G s)) → MvPolynomial P.witt_polynomial_data_index_type ℚ := fun o =>
    o.elim (int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) σ₀)) fun j => int_to_ring_map ℚ (f j)
  let h : ν → MvPolynomial P.witt_polynomial_data_index_type ℚ := fun i => int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) i.1)
  have h_eq_aeval : ∀ o, (eval_mv_poly_times_discriminant_power o).totalDegree ≤ G^[4] s := by
    rintro (_ | j)
    · exact (totalDegree_bound_under_hom _).trans ((monomial_product_total_degree_bound σ₀).trans (h4.trans h_q_2))
    · exact (totalDegree_bound_under_hom _).trans (((hf j).2.1).trans h_q_2)
  have h_middle : ∀ i, (h i).totalDegree ≤ G^[4] s := fun i =>
    (totalDegree_bound_under_hom _).trans ((monomial_product_total_degree_bound i.1).trans (h4.trans h_q_2))
  have h_level_bounds : ∀ x, (∑ i, n₂ i.1 • h i) * x ∈ Ideal.span (Set.range eval_mv_poly_times_discriminant_power) → x ∈ Ideal.span (Set.range eval_mv_poly_times_discriminant_power) := by
    intro x hx
    rw [← rational_map_linear_combination n₂ hn₂] at hx
    exact hreg x hx
  obtain ⟨n', h_infinite_place_4, hn'⟩ := hT.2.1.2.2.2.2.2.2.2.1 (G^[4] s) P.witt_polynomial_data_index_type (Option (Fin (G s))) ν eval_mv_poly_times_discriminant_power h
    (fun i => n₂ i.1) hsum h_eq_aeval h_middle h_level_bounds
  let n₃ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ := fun σ =>
    if hσ : parity_preserving_map σ then n' ⟨σ, hσ⟩ else 0
  have hn₃ : ∀ σ, n₃ σ ≠ 0 → parity_preserving_map σ := fun σ kernel_nonzero => by
    by_contra hσ
    simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ)] at kernel_nonzero
    exact kernel_nonzero rfl
  have ring_map_eq_sum : int_to_ring_map ℚ (polynomial_from_integer_function (η := P.η) n₃) = ∑ i, n' i • h i := by
    rw [rational_map_linear_combination n₃ hn₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₃ i.1 = n' i from dite_eq_left_of_eq_true (eq_true i.2)]
  have h_torus_ideal_mul : ∀ x, int_to_ring_map ℚ (polynomial_from_integer_function (η := P.η) n₃) * x ∈ extended_ideal_span P f σ₀ → x ∈ extended_ideal_span P f σ₀ := by
    intro x hx
    rw [ring_map_eq_sum] at hx
    exact hn' x hx
  refine ⟨σ₀, n₃, (main_equivalence_characterization f hfP h_deformation σ₀ n₃).2 ⟨h_convolution, hn₃, h₀,
    nonvanishing_of_regularized_sum f hfP h_deformation σ₀ n₃ h_torus_ideal_mul, h_torus_ideal_mul⟩, fun σ => ?_⟩
  have hb : (n₃ σ).natAbs ≤ G (G^[4] s) := by
    by_cases hσ : parity_preserving_map σ
    · simp only [n₃, dite_eq_left_of_eq_true (eq_true hσ)]
      exact h_infinite_place_4 _
    · simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ), Int.natAbs_zero]
      exact Nat.zero_le _
  exact hL.le (i := 5) (hb.trans (le_of_eq (Function.iterate_succ_apply' G 4 s).symm)) (by norm_num)

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
