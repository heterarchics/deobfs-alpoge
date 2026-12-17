import Proofs.witt_vector_polynomial_3
import Proofs.poly_degree_bounds_2

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem cramer_minor_total_degree_le_one (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (constant_one_embedding (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact total_degree_of_X_le_one _)

theorem determinant_entry_degree_bound (j : Fin N) :
    (signed_minor_determinant (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (index_type_injections N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mv_polynomial_constant_total_degree, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => total_degree_of_X_le_one _
    _ = N - 1 := by simp

theorem product_degree_bound_witt_vector_filtration_2 (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, product_power_vars (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (product_power_vars (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (total_degree_of_X_le_one _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ =>
      h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

theorem complex_poly_degree_bound (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ)
    (pair_element : ℕ) (j₁ j₂ : Fin N) (e G gaussian_summability_and_fourier_approximation r : ℕ) (x : variable_type_height_and_lattice_definitions N q d) :
    (constraint_polynomial_system_witt_vector_filtration_2 R B h_lift_growth_bound M M₀ pair_element j₁ j₂ e G gaussian_summability_and_fourier_approximation r x).totalDegree ≤ q * N * G + e + r + N + 3 := by
  have hX : ∀ l : index_type_injections N q d, (X l : MvPolynomial (index_type_injections N q d) R).totalDegree ≤ 1 :=
    total_degree_of_X_le_one
  have h_idempotent_eq : ∀ l l' : index_type_injections N q d, (X l * X l' : MvPolynomial (index_type_injections N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (index_type_injections N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have h_aeval_eq_2 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (index_type_injections N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (signed_minor_determinant (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    determinant_entry_degree_bound
  have hP := product_degree_bound_witt_vector_filtration_2 (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (index_type_injections.case_2 ρ); have := cramer_minor_total_degree_le_one (d := d) B (h_lift_growth_bound ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h_idempotent_eq _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (index_type_injections.case_2 ρ) : MvPolynomial (index_type_injections N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (index_type_injections.case_2 ρ) : MvPolynomial (index_type_injections N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX index_type_injections.sc_nnreal
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX index_type_injections.constant_1
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h_aeval_eq_2 (M : R) r
      have := cramer_minor_total_degree_le_one (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (index_type_injections.u g i) : MvPolynomial (index_type_injections N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (index_type_injections.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h_aeval_eq_2]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (index_type_injections.A g)
      have hw : (product_exclude_one (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_idempotent_eq _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_idempotent_eq _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((h_idempotent_eq _ _).trans (by omega))
          ((h_idempotent_eq _ _).trans (by omega)))

end

theorem monotone_witt_vector_filtration_2 (N q d t u : ℕ) : Monotone (recursive_sequence_bound_witt_vector_filtration_2 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [recursive_sequence_bound_witt_vector_filtration_2]
  · show recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) ≤ recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t +
      (d - 1) * (4 * (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t) + 2 + energy_coefficient N q d t u)
    omega

theorem exists_eighth_power_uniform_bound (N q d t u : ℕ) : ∃ S : ℕ, grand_bound_to_the_eight N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    squared_base_times_linear_param N q t ≤ S ∧ linear_in_derived_param N q t ≤ S ∧ cubic_expansion_param N q d t ≤ S ∧ scaled_product_param N q d t ≤ S ∧ count_times_N_times_f N q t ≤ S ∧
    q_times_N N q t ≤ S ∧ step_increment_witt_vector_filtration_2 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by
      omega, by
        omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem degree_bound_statement_instance : define_degree_bound_statement := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := exists_eighth_power_uniform_bound N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have d_n_bound : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have scaled_bound_le_cubed : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  have hL : Fintype.card (index_type_injections N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      q_times_N N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [index_type_injections, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, q_times_N]
    ring
  have hR : Fintype.card (variable_type_height_and_lattice_definitions N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [variable_type_height_and_lattice_definitions, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨cubic_le_eighth_power hS ?_, cubic_le_eighth_power hS ?_, cubic_le_eighth_power hS (by omega),
    cubic_le_eighth_power hS (by omega), fun j hj => cubic_le_eighth_power hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [secondary_sequence_with_step]; omega
    · have hj' : recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) ≤ recursive_sequence_bound_witt_vector_filtration_2 N q d t u d := monotone_witt_vector_filtration_2 N q d t u (by omega)
      have : secondary_sequence_with_step N q d t u (j + 1) ≤ step_increment_witt_vector_filtration_2 N q d t u (d + 1) := by
        simp only [secondary_sequence_with_step, step_increment_witt_vector_filtration_2, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_lift_growth_bound M M₀ pair_element j₁ j₂ x
    refine (complex_poly_degree_bound B h_lift_growth_bound M M₀ pair_element j₁ j₂ _ _ _ _ x).trans
      (cubic_le_eighth_power hS ?_)
    have h_ideal_gen_prop : q * N * diff_times_count N q t ≤ S ^ 3 := (Nat.mul_le_mul hT
        ((diff_bound_by_product q t (by omega)).trans hG)).trans h2
    omega

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
