import Proofs.nullstellensatz_degree_bound
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open MvPolynomial

theorem total_degree_of_X_le_one {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem mv_polynomial_constant_total_degree {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem matrix_entry_poly_degree (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (constant_one_embedding (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact total_degree_of_X_le_one _)

theorem column_poly_degree_bound (j : Fin N) : (signed_minor_determinant (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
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

theorem total_degree_bound_for_polynomial_system_degree_bounds_2 (f : Fin q) :
    (product_over_complement_vars (d := d) R f : MvPolynomial (index_type_injections N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ =>
         (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => total_degree_of_X_le_one _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

theorem total_degree_bound_for_polynomial_system_degree_bounds_3 (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ)
    (pair_element : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : variable_type_height_and_lattice_definitions N q d) :
    (constraint_polynomials_polynomial_system_degree_bounds R B h_lift_growth_bound M M₀ pair_element j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : index_type_injections N q d, (X l : MvPolynomial (index_type_injections N q d)
      R).totalDegree ≤ 1 := total_degree_of_X_le_one
  have h_idempotent_eq : ∀ l l' : index_type_injections N q d, (X l * X l' : MvPolynomial (index_type_injections N q d)
      R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (index_type_injections N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (signed_minor_determinant (q := q) (d := d) R j).totalDegree ≤ N - 1 := column_poly_degree_bound
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (index_type_injections.case_2 ρ); have := matrix_entry_poly_degree (d := d) B (h_lift_growth_bound ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_idempotent_eq _ _).trans (by
      omega)))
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
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (index_type_injections.u f i) : MvPolynomial (index_type_injections N q d) R) ^
          G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ =>
               (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX index_type_injections.constant_1
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (index_type_injections N q d) R) r
      rw [hC, mul_zero] at hp
      have := matrix_entry_poly_degree (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (index_type_injections.u f i) : MvPolynomial (index_type_injections N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (index_type_injections.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (index_type_injections.A f); have := total_degree_bound_for_polynomial_system_degree_bounds_2 (R := R) (N := N) (d := d) f; omega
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
      exact (totalDegree_add _ _).trans (max_le ((h_idempotent_eq _ _).trans (by omega)) ((h_idempotent_eq _ _).trans (by
          omega)))

end

theorem monotone_of_aux_function (N q d t u : ℕ) : Monotone (recursive_sequence_j N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [recursive_sequence_j]
  · show recursive_sequence_j N q d t u (j + 1) ≤ recursive_sequence_j N q d t u (j + 1) + power_plus_linear_term N q d t +
      (d - 1) * (4 * (recursive_sequence_j N q d t u (j + 1) + power_plus_linear_term N q d t) + 2 + d_n_u_plus_one_times_complex N q d t u)
    omega

theorem existence_large_eighth_power_bound (N q d t u : ℕ) : ∃ S : ℕ, grand_bound_to_the_eighth_power N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    scaled_square_minus_one N q t ≤ S ∧ sixteen_n_a_t_plus_one N q t ≤ S ∧ quadruple_a_plus_eight_b_plus_five N q d t ≤ S ∧ d_n_times_sum_squared_plus_one N q d t ≤ S ∧ difference_times_scaled_square N q t ≤ S ∧
    step_increment_height_and_lattice_definitions N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega⟩

theorem cubic_le_eighth_power {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem degree_bound_conditions_hold : degree_bound_hypothesis := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := existence_large_eighth_power_bound N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have h_rat_between : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have d_n_bound : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have q_n_bound : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨cubic_le_eighth_power hS ?_, cubic_le_eighth_power hS ?_, cubic_le_eighth_power hS (by omega),
    cubic_le_eighth_power hS (by omega), fun j hj => cubic_le_eighth_power hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [shifted_sequence]; omega
    · have hj' : recursive_sequence_j N q d t u (j + 1) ≤ recursive_sequence_j N q d t u d := monotone_of_aux_function N q d t u (by omega)
      have : shifted_sequence N q d t u (j + 1) ≤ step_increment_height_and_lattice_definitions N q d t u (d + 1) := by
        simp only [shifted_sequence, step_increment_height_and_lattice_definitions, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_lift_growth_bound M M₀ pair_element j₁ j₂ x
    refine (total_degree_bound_for_polynomial_system_degree_bounds_3 B h_lift_growth_bound M M₀ pair_element j₁ j₂ _ _ _ x).trans (cubic_le_eighth_power hS ?_)
    have h_cubic_bound : q * N * difference_times_scaled_square N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
