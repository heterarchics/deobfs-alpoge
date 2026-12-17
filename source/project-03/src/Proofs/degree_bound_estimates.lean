module
public import Proofs.lattice_height_definitions
public import Proofs.matrix_poly_degree_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open MvPolynomial NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem total_degree_le_one_height_and_lattice_definitions (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (matrix_row_poly (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact variable_poly_total_degree_le_one _)

theorem total_degree_le_n_minus_one (j : Fin N) :
    (minor_det_poly (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (case_sum_type N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mv_polynomial_constant_total_degree, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => variable_poly_total_degree_le_one _
    _ = N - 1 := by simp

theorem product_total_degree_bound_height_and_lattice_definitions {G : index_type_q_r N q r₁ → ℕ} {type_g : ℕ} (hG : ∀ g, G g ≤ type_g)
    (s : Finset (index_type_q_r N q r₁)) :
    (∏ g ∈ s, (X (case_sum_type.u g) : MvPolynomial (case_sum_type N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (index_type_q_r N q r₁) * type_g := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (variable_poly_total_degree_le_one _)).trans (by rw [mul_one]))
    _ ≤ ∑ g : index_type_q_r N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : index_type_q_r N q r₁, type_g := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (index_type_q_r N q r₁) * type_g := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem total_degree_bound_with_parameters (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ)
    (pair_element : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : index_type_q_r N q r₁ → ℕ) (gaussian_summability_and_fourier_approximation type_g : ℕ) (hG : ∀ g, G g ≤ type_g)
    (x : variable_sum_type N q d r₁) :
    (define_hilbert_inequality_polynomials R B h_lift_growth_bound M M₀ pair_element j₁ j₂ e G gaussian_summability_and_fourier_approximation x).totalDegree ≤
      Fintype.card (index_type_q_r N q r₁) * type_g + e + r₁ + N + 3 := by
  have hX : ∀ l : case_sum_type N q d r₁, (X l : MvPolynomial (case_sum_type N q d r₁) R).totalDegree ≤ 1 :=
    variable_poly_total_degree_le_one
  have h_idempotent_eq : ∀ l l' : case_sum_type N q d r₁, (X l * X l' : MvPolynomial (case_sum_type N q d r₁) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (case_sum_type N q d r₁) R).totalDegree = 0 := fun a => totalDegree_C a
  have h_aeval_eq_3 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (case_sum_type N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (minor_det_poly (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    total_degree_le_n_minus_one
  have hP := product_total_degree_bound_height_and_lattice_definitions (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (case_sum_type.case_2 ρ); have := total_degree_le_one_height_and_lattice_definitions (d := d) (r₁ := r₁) B (h_lift_growth_bound ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_idempotent_eq _ _).trans (by omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (case_sum_type.case_2 ρ) : MvPolynomial (case_sum_type N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (case_sum_type.case_2 ρ) : MvPolynomial (case_sum_type N q d r₁) R)) e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX case_sum_type.sc_nnreal
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX case_sum_type.constant_1
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h_aeval_eq_3 (M : R) r₁
      have := total_degree_le_one_height_and_lattice_definitions (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (case_sum_type.u g) : MvPolynomial (case_sum_type N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (case_sum_type.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h_aeval_eq_3]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (case_sum_type.A g)
      have hw : (group_product_poly (d := d) R G g).totalDegree ≤ Fintype.card (index_type_q_r N q r₁) * type_g := hP _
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
      exact (totalDegree_add _ _).trans (max_le ((h_idempotent_eq _ _).trans (by omega)) ((h_idempotent_eq _ _).trans (by omega)))

end

theorem le_height_and_lattice_definitions_4 (N q t : ℕ) (g : index_type_q_r N q (squared_growth_rate_bound N t)) : sum_adjusted_bound N q t g ≤ triple_product_height_and_lattice_definitions N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * squared_growth_rate_bound N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, squared_growth_rate_bound N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * squared_growth_rate_bound N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold sum_adjusted_bound triple_product_height_and_lattice_definitions
  calc scaled_offset N q t * (∑ i, (g.2 i : ℕ) - 1) - offset_bound_height_and_lattice_definitions N q ≤ scaled_offset N q t * (∑ i, (g.2 i : ℕ) - 1) := Nat.sub_le _ _
    _ ≤ scaled_offset N q t * (N * squared_growth_rate_bound N t) := Nat.mul_le_mul_left _ (by omega)
    _ = scaled_offset N q t * N * squared_growth_rate_bound N t := by rw [mul_assoc]

theorem monotone_degree_function (N q d t u : ℕ) : Monotone (recursive_sequence_height_and_lattice_definitions N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [recursive_sequence_height_and_lattice_definitions]
  · show recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) ≤ recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t +
      (d - 1) * (4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u)
    omega

theorem exists_eighth_power_bound_height_and_lattice_definitions_2 (N q d t u : ℕ) : ∃ S : ℕ, large_bound_to_eighth N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    power_of_four_bound N q t ≤ S ∧ squared_growth_rate_bound N t ≤ S ∧ cubic_expression N q d t ≤ S ∧ linear_in_d_bound N q d t ≤ S ∧ triple_product_height_and_lattice_definitions N q t ≤ S ∧
    scaled_power_bound_height_and_lattice_definitions N q t ≤ S ∧ recurrence_term N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem cardinality_degree_bounds_hold : cardinality_degree_bounds := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := exists_eighth_power_bound_height_and_lattice_definitions_2 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have d_n_bound : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have scaled_bound_le_cubed : scaled_power_bound_height_and_lattice_definitions N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by rw [pow_three])
  have hcard : Fintype.card (index_type_q_r N q (squared_growth_rate_bound N t)) = scaled_power_bound_height_and_lattice_definitions N q t := by
    simp [index_type_q_r, scaled_power_bound_height_and_lattice_definitions]
  have hL : Fintype.card (case_sum_type N q d (squared_growth_rate_bound N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      scaled_power_bound_height_and_lattice_definitions N q t + scaled_power_bound_height_and_lattice_definitions N q t * (N * (N - 1)) + scaled_power_bound_height_and_lattice_definitions N q t + 8 := by
    simp only [case_sum_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (variable_sum_type N q d (squared_growth_rate_bound N t)) = d * (N * (N - 1)) + d + 2 +
      scaled_power_bound_height_and_lattice_definitions N q t * (N * (N - 1)) + 4 := by
    simp only [variable_sum_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨cubic_le_eighth_power hS ?_, cubic_le_eighth_power hS ?_, cubic_le_eighth_power hS (by omega),
    cubic_le_eighth_power hS (by omega), fun j hj => cubic_le_eighth_power hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [recursive_sequence_step]; omega
    · have hj' : recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) ≤ recursive_sequence_height_and_lattice_definitions N q d t u d := monotone_degree_function N q d t u (by omega)
      have : recursive_sequence_step N q d t u (j + 1) ≤ recurrence_term N q d t u (d + 1) := by
        simp only [recursive_sequence_step, recurrence_term, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_lift_growth_bound M M₀ pair_element j₁ j₂ x
    refine (total_degree_bound_with_parameters B h_lift_growth_bound M M₀ pair_element j₁ j₂ _ _ _ _ (le_height_and_lattice_definitions_4 N q t) x).trans
      (cubic_le_eighth_power hS ?_)
    have h_ideal_gen_prop : scaled_power_bound_height_and_lattice_definitions N q t * triple_product_height_and_lattice_definitions N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem discriminant_log_bound_holds : discriminant_log_bound_height_and_lattice_definitions_2 := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold discriminant_log_bound_height_and_lattice_definitions_3
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
