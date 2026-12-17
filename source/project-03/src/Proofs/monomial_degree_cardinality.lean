module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.cyclotomic_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

theorem problem_structure.multivariate_polynomial_ideal_generation {G : ℕ → ℕ} (hG : group_hypotheses_conjunction G) {P : structure_weighted_generators g M} {s : ℕ}
    (hP : problem_structure P s) : ∃ f : Fin (G s) → MvPolynomial P.witt_polynomial_data_index_type ℤ,
      (∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ main_estimates_and_descent (G s) (f j)) ∧
        ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f) := by
  obtain ⟨τ, _, y, h, hcard, hι, hw⟩ := hP.sized
  have weighted_monomial_function : (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y h).good_tuple_structure_truncated_gauge_approximation s fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l) := by
    refine ⟨hcard, ?_, fun l => hw (Sum.inl l)⟩
    rw [Fintype.card_sum] at hι
    exact le_trans (Nat.le_add_right _ _) hι
  obtain ⟨f, hf, h_deformation⟩ := hG.2.2.1 (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y h) s P.witt_polynomial_data_index_type (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) weighted_monomial_function
  have hcomp : ∀ F : MvPolynomial P.witt_polynomial_data_index_type ℤ,
      aeval (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) F = fraction_ring_lift_to_target g (aeval P.eval_map_cyclotomic_quotient_ring_construction F) := by
    intro F
    exact (comp_aeval_apply P.eval_map_cyclotomic_quotient_ring_construction (fraction_ring_lift_to_target g).toIntAlgHom F).symm
  have hrel : kernel_eval_hom (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) = P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    ext F
    rw [RingHom.mem_ker, structure_weighted_generators.homogeneous_vanishing_ideal_matrix_quadratic_forms, RingHom.mem_ker]
    rw [hcomp]
    exact map_eq_zero_iff _ (fraction_ring_lift_to_target g).injective
  rw [hrel] at hf h_deformation
  exact ⟨f, hf, h_deformation⟩

theorem monomial_product_total_degree_bound {η : Type} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) :
    (monomial_product_gaussian_theta_transformations (η := η) σ).totalDegree ≤ 4 ^ g := by
  unfold monomial_product_gaussian_theta_transformations
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_of_eq ?_
  calc ∑ i : derivation_rank_kernel_structure g 2, (X (Sum.inl (σ i)) : MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℤ).totalDegree
      = ∑ _i : derivation_rank_kernel_structure g 2, 1 := by simp [totalDegree_X]
    _ = 4 ^ g := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, derivation_rank_kernel_structure,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
      norm_num

private theorem four_pow_n_times_linear_le_power (n : ℕ) : 4 ^ n * (2 * n + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by nlinarith)

theorem four_pow_le_two_pow {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {s : ℕ} (hs : g ≤ s) : 4 ^ g ≤ G s := by
  have h := four_pow_n_times_linear_le_power s
  calc 4 ^ g ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ 4 ^ s * (2 * s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (s + 2) ^ (s + 2) := h
    _ ≤ G s := hG.2 s

theorem cardinality_bound_by_growth_composition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {s : ℕ} (hs : g + M ≤ s) :
    card (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) ≤ G (G s) := by
  set B := G s
  have hB : (s + 2) ^ (s + 2) ≤ B := hG.2 s
  have hsB : s ≤ B := le_trans (le_trans (Nat.le_add_right s 2) (Nat.le_self_pow (by omega) _)) hB
  have he : 2 * g * 4 ^ g ≤ B + 2 := by
    have h1 : 2 * g * 4 ^ g ≤ 4 ^ s * (2 * s + 1) := by
      calc 2 * g * 4 ^ g ≤ (2 * s + 1) * 4 ^ s :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ s * (2 * s + 1) := mul_comm _ _
    have := four_pow_n_times_linear_le_power s
    omega
  have hcard : card (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) = M ^ (2 * g * 4 ^ g) := by
    simp only [derivation_rank_kernel_structure, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    rw [← pow_two, ← pow_mul, ← pow_mul]
    ring_nf
  rw [hcard]
  calc M ^ (2 * g * 4 ^ g) ≤ (B + 2) ^ (2 * g * 4 ^ g) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G B := hG.2 B

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
