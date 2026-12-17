module
public import Proofs.nonvanishing_height_scheme
public import Proofs.theta_function_decomposition
public import Proofs.gaussian_sum_theta_identities
public import Proofs.gauss_sum_norm_inequality
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial Matrix Complex bounded_height_framework_2.V.primcodable_structure

variable {g : ℕ}

private theorem root_of_unity_power_existence_simultaneous_vanishing_lift {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * m / M) = exp (2 * Real.pi * I / M) ^ n := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  refine ⟨(m % M).toNat, ?_⟩
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def adjacency_matrix_4x4 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem matrix_entry_formula_gaussian_theta_transformations_2 (k m : Fin 4) : hadamard_matrix_four k m = 1 / 2 - (adjacency_matrix_4x4 k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [hadamard_matrix_four, adjacency_matrix_4x4]

private theorem linear_combination_identity_gaussian_theta_transformations {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (adjacency_matrix_4x4 k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (adjacency_matrix_4x4 k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

private theorem gaussian_sum_identity_with_even_sums {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → derivation_rank_kernel_structure g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * phase_factor_gaussian_theta_transformations_4 (fun i j => (a i j : ℝ) / M) β *
            product_of_terms S τ (shifted_real_transform (fun i j => (a i j : ℝ) / M) α)
              (shifted_complex_transform (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, rational_point_lattice_term (S k) M τ (fun j => ∑ i, (hadamard_matrix_four k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have h_alg_indep_apply : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose multi_index_sub_add_single hsa using ha'
  choose pointwise_subset_of_family_eq quadratic_form_bound_by_rank using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = multi_index_sub_add_single j - ∑ m, adjacency_matrix_4x4 k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = pointwise_subset_of_family_eq j - ∑ m, adjacency_matrix_4x4 k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have h_main_bound_3 : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : derivation_rank_kernel_structure g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        shifted_lattice_sum s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * rational_point_lattice_term s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := modular_decomposition_gaussian_theta_transformations hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using h_main_bound_3
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have combined_geometry_hyp : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have h_h_bound : (H : ℝ) ≠ 0 := by exact_mod_cast h_alg_indep_apply
  have h_continuous_on : (H : ℂ) ≠ 0 := by exact_mod_cast h_alg_indep_apply
  have hshift : ∀ α, shifted_real_transform (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := linear_combination_identity_gaussian_theta_transformations k hadamard_matrix_four matrix_entry_formula_gaussian_theta_transformations_2 h_h_bound hMr (fun m => (a m j : ℝ)) (multi_index_sub_add_single j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [shifted_real_transform]
    rw [h, ha']
    push_cast
    ring
  have pair_fst_arg : ∀ (z : Fin 4 → Fin g → ℂ) β, shifted_complex_transform (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (hadamard_matrix_four k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (hadamard_matrix_four k m : ℂ) = 1 / 2 - (adjacency_matrix_4x4 k m : ℂ) := fun k m => by
      rw [matrix_entry_formula_gaussian_theta_transformations_2]
      push_cast
      ring
    have h := linear_combination_identity_gaussian_theta_transformations k (fun k m => (hadamard_matrix_four k m : ℂ)) ht h_continuous_on combined_geometry_hyp (fun m => (b m j : ℂ)) (pointwise_subset_of_family_eq j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast quadratic_form_bound_by_rank j)
    simp only [shifted_complex_transform, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · obtain ⟨m, hm⟩ := root_of_unity_power_existence_simultaneous_vanishing_lift hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
    refine ⟨m + ∑ k, n α β k, ?_⟩
    dsimp only
    rw [pow_add, ← hm, Finset.prod_pow_eq_pow_sum]
    congr 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have H_product_rule : ∏ k, shifted_lattice_sum (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (hadamard_matrix_four k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, rational_point_lattice_term (S k) M τ (fun j => ∑ i, (hadamard_matrix_four k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, pair_fst_arg]
  simp only [product_of_terms, phase_factor_gaussian_theta_transformations_4]
  rw [H_product_rule, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

private theorem even_sum_sign_flip (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem sum_first_component_even {M : ℕ} {a b c d : derivation_rank_kernel_structure g M} (h : even_sum_of_four_quadruples a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → derivation_rank_kernel_structure g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem sum_second_component_even {M : ℕ} {a b c d : derivation_rank_kernel_structure g M} (h : even_sum_of_four_quadruples a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → derivation_rank_kernel_structure g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem shifted_theta_identity {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    shifted_lattice_sum s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * rational_point_lattice_term s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [rational_point_lattice_term]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, negation_symmetry_gaussian_theta_transformations_3, rational_point_lattice_term, Int.cast_neg, Int.cast_one]

private theorem product_shifted_theta_identity {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → derivation_rank_kernel_structure g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    product_of_terms S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * rational_point_lattice_term (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => shifted_theta_identity (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem main_decomposition_existence_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → derivation_rank_kernel_structure g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → derivation_rank_kernel_structure g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, ∃ m : ℕ, l p = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, rational_point_lattice_term 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, rational_point_lattice_term 0 M τ (fun t => ∑ r, (hadamard_matrix_four k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                rational_point_lattice_term ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (hadamard_matrix_four i k : ℂ) * (hadamard_matrix_four i' k' : ℂ) *
                ∏ m, rational_point_lattice_term ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (hadamard_matrix_four m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := gaussian_sum_identity_with_even_sums hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => even_sum_sign_flip ε _ hε (hχ₁ t))
    (fun t => even_sum_sign_flip ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := product_shifted_theta_identity 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, decomposition_of_gaussian_theta_transformations hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← product_shifted_theta_identity _ τ χ ε hε z, double_site_expansion hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (hadamard_matrix_four i k : ℂ) * (hadamard_matrix_four i' k' : ℂ) * e

private theorem triple_sum_identity_gaussian_theta_transformations (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (hadamard_matrix_four i k : ℂ) * (hadamard_matrix_four i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, hadamard_matrix_four]
  ring


private theorem vec_four_index {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem triple_sum_exchange_gaussian_theta_transformations {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def sign_vector_def_gaussian_theta_transformations (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem sign_vector_entries_are_pm_one (e : Fin 2 × Fin 2) (i : Fin 4) : sign_vector_def_gaussian_theta_transformations e i = 1 ∨ sign_vector_def_gaussian_theta_transformations e i = -1 := by
  fin_cases i <;> simp [sign_vector_def_gaussian_theta_transformations, neg_one_pow_eq_or]

private theorem sign_sum_product_identity (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((sign_vector_def_gaussian_theta_transformations e 0 * sign_vector_def_gaussian_theta_transformations e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((sign_vector_def_gaussian_theta_transformations e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, sign_vector_def_gaussian_theta_transformations,
    vec_four_index, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem sign_sum_scaled_identity (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((sign_vector_def_gaussian_theta_transformations e 0 * sign_vector_def_gaussian_theta_transformations e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((sign_vector_def_gaussian_theta_transformations e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← sign_sum_product_identity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem theta_bilinear_identity {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    {a b c d : derivation_rank_kernel_structure g M} (h : even_sum_of_four_quadruples a b c d) :
    ∃ (q : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) →
        derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
      (u : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℤ)
      (n : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℕ),
      (∀ p, u p = 1 ∨ u p = -1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * rational_point_lattice_term 0 M τ 0 (q p).1 *
          rational_point_lattice_term 0 M τ 0 (q p).2.1 * rational_point_lattice_term 0 M τ 0 (q p).2.2.1 * rational_point_lattice_term 0 M τ 0 (q p).2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
            (rational_point_lattice_term {j} M τ 0 a * rational_point_lattice_term {k} M τ 0 b + rational_point_lattice_term {k} M τ 0 a * rational_point_lattice_term {j} M τ 0 b) =
          ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * rational_point_lattice_term 0 M τ 0 (q p).1 *
            rational_point_lattice_term 0 M τ 0 (q p).2.1 * rational_point_lattice_term 0 M τ 0 (q p).2.2.1 *
            rational_point_lattice_term {j, k} M τ 0 (q p).2.2.2 := by
  classical
  choose q l hl H using fun e => main_decomposition_existence_gaussian_theta_transformations hM h2 ![a, b, c, d] (sign_vector_def_gaussian_theta_transformations e) (sign_vector_entries_are_pm_one e)
    (sum_first_component_even h) (sum_second_component_even h)
  choose n hn using hl
  have hu : ∀ p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2),
      sign_vector_def_gaussian_theta_transformations p.1 0 * sign_vector_def_gaussian_theta_transformations p.1 1 = 1 ∨ sign_vector_def_gaussian_theta_transformations p.1 0 * sign_vector_def_gaussian_theta_transformations p.1 1 = -1 := fun p => by
    rcases sign_vector_entries_are_pm_one p.1 0 with h0 | h0 <;> rcases sign_vector_entries_are_pm_one p.1 1 with h1 | h1 <;> simp [h0, h1]
  refine ⟨fun p => (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0),
    fun p => sign_vector_def_gaussian_theta_transformations p.1 0 * sign_vector_def_gaussian_theta_transformations p.1 1, fun p => n p.1 p.2, hu, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((sign_vector_def_gaussian_theta_transformations e 0 * sign_vector_def_gaussian_theta_transformations e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      vec_four_index] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, sign_vector_def_gaussian_theta_transformations]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((sign_vector_def_gaussian_theta_transformations e 0 * sign_vector_def_gaussian_theta_transformations e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [triple_sum_exchange_gaussian_theta_transformations (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, triple_sum_identity_gaussian_theta_transformations,
      Pi.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, hz] at key
    rw [sign_sum_scaled_identity (fun s m => rational_point_lattice_term s M τ 0 (![a, b, c, d] m))] at key
    simp only [vec_four_index] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

private theorem monotone_in_degree_admissible_structure_main_existence {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : s ≤ t) (hP : bounded_height_number_field_conditions s P) :
    bounded_height_number_field_conditions t P :=
  (bounded_poly_closure_properties_holds σ σ s t P 0).1 h hP

private theorem valuation_of_variable_admissible_structure_main_existence {σ : Type} (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ 0 0 0 0
  exact h i

private theorem valuation_of_constant_admissible_structure_main_existence {σ : Type} {m : ℤ} (hm : m.natAbs ≤ 1) : bounded_height_number_field_conditions 0 (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ 0 0 0 0
  exact h m (by simpa using hm)

private theorem height_of_product_simultaneous_vanishing_lift {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions s P) (hQ : bounded_height_number_field_conditions t Q) :
    bounded_height_number_field_conditions (s + t) (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ s t P Q
  exact h hP hQ

private theorem valuation_of_power_admissible_structure_main_existence {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions s P) (k : ℕ) :
    bounded_height_number_field_conditions (k * s) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ s s P P
  exact h hP k

private theorem valuation_of_sum_admissible_structure_main_existence {σ ι : Type} {s : ℕ} (S : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ S, bounded_height_number_field_conditions s (f i)) : bounded_height_number_field_conditions (s + S.card) (∑ i ∈ S, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ ι s s 0 0
  exact (h S f hf).1

private theorem pairing_symmetry_even_sum {M : ℕ} (a : derivation_rank_kernel_structure g M) (e e' : even_indexed_pair_type g M) :
    even_sum_of_four_quadruples e.1 e'.1 a a := fun j =>
  ⟨by rw [add_assoc]; exact ((e.2 j).1.add (e'.2 j).1).add ⟨_, rfl⟩,
    by rw [add_assoc]; exact ((e.2 j).2.add (e'.2 j).2).add ⟨_, rfl⟩⟩

private theorem root_of_unity_power_identity_admissible_structure_main_existence {M : ℕ} (hM : 0 < M) (m : ℕ) :
    exp (2 * Real.pi * I / M) ^ m = root_of_unity_exponential M ^ (8 * M * (m % M)) := by
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have z_sub_x_ne_zero : root_of_unity_exponential M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
    rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h1 : exp (2 * Real.pi * I / M) ^ M = 1 := by
    rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [pow_mul, z_sub_x_ne_zero]
  conv_lhs => rw [← Nat.mod_add_div m M, pow_add, pow_mul, h1, one_pow, mul_one]

private theorem lift_growth_bound_admissible_structure_main_existence {G G' : ℕ → ℕ} (hG : Lift G G') (g M : ℕ) :
    8 * M * M + 3 + 2 * 2 * (2 ^ g * 2 ^ g) ≤ G' (g + M) := by
  have h := hG.1
  have hM1 : M ≤ G^[1] (g + M) := (Nat.le_add_left M g).trans (h.iterate_G_ge_b 1 _)
  have hg1 : g ≤ G^[1] (g + M) := (Nat.le_add_right g M).trans (h.iterate_G_ge_b 1 _)
  have hk : ∀ k ≤ 1000, k ≤ G^[2] (g + M) := fun k hk => hk.trans (h.thousand_le_double_iterate _)
  have h_entropy_bound_4 : 8 * M ≤ G^[3] (g + M) := h.valuation_mul_mono (hk 8 (by norm_num)) (h.up hM1 (by norm_num))
  have iterate_bound_4 : 8 * M * M ≤ G^[4] (g + M) := h.valuation_mul_mono h_entropy_bound_4 (h.up hM1 (by norm_num))
  have h2g : 2 ^ g ≤ G^[2] (g + M) := h.two_pow_le_V_pow hg1
  have pow_four_pos : 2 ^ g * 2 ^ g ≤ G^[3] (g + M) := h.valuation_mul_mono h2g h2g
  have pow_k_eq_16 : 2 * 2 * (2 ^ g * 2 ^ g) ≤ G^[4] (g + M) := h.valuation_mul_mono (h.up (hk 4 (by norm_num)) (by norm_num)) pow_four_pos
  have hA : 8 * M * M + 3 ≤ G^[5] (g + M) := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings iterate_bound_4 (h.up (hk 3 (by norm_num)) (by norm_num))
  exact hG.le (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hA (h.up pow_k_eq_16 (by norm_num))) (by norm_num)

private theorem polynomial_aeval_theta_series_identity {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u : ℤ) (m : ℕ)
    (x y z : derivation_rank_kernel_structure g M) :
    aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M τ))
        (C u * X none ^ (8 * M * (m % M)) * X (some x) * X (some y) * X (some z)) =
      (u : ℂ) * exp (2 * Real.pi * I / M) ^ m * rational_point_lattice_term 0 M τ 0 x * rational_point_lattice_term 0 M τ 0 y *
        rational_point_lattice_term 0 M τ 0 z := by
  simp only [map_mul, map_pow, aeval_C, aeval_X, Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, map_intCast,
    theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, root_of_unity_power_identity_admissible_structure_main_existence hM]

private theorem fiberwise_sum_reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → κ) (f : ι → ℂ)
    (F : κ → ℂ) : ∑ c, (∑ p ∈ Finset.univ.filter (fun p => t p = c), f p) * F c = ∑ p, f p * F (t p) := by
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ t (fun p => f p * F (t p))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]

public theorem lift_preserves_existence_root_main : lift_preserves_existence_root := by
  classical
  intro G G' hG g M hM h2
  choose q u n hu H using fun (a : derivation_rank_kernel_structure g M) (e e' : even_indexed_pair_type g M) =>
    theta_bilinear_identity hM h2 (pairing_symmetry_even_sum a e e')
  refine ⟨fun a e e' c => ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c),
    C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) *
      X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1), fun a e e' => ⟨fun c => ⟨?_, ?_⟩, fun τ hτ => ?_⟩⟩
  · have log_height_bound_2 : ∀ p, bounded_height_number_field_conditions (8 * M * M + 3) (C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) *
        X (some (q a e e' p).1) * X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1) :
          MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ) := fun p => by
      have hC : bounded_height_number_field_conditions 0 (C (u a e e' p) : MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ) :=
        valuation_of_constant_admissible_structure_main_existence (by rcases hu a e e' p with h | h <;> simp [h])
      have hk : 8 * M * (n a e e' p % M) ≤ 8 * M * M := Nat.mul_le_mul_left _ (Nat.mod_lt _ hM).le
      refine monotone_in_degree_admissible_structure_main_existence ?_ (height_of_product_simultaneous_vanishing_lift (height_of_product_simultaneous_vanishing_lift (height_of_product_simultaneous_vanishing_lift (height_of_product_simultaneous_vanishing_lift hC
        (valuation_of_power_admissible_structure_main_existence (valuation_of_variable_admissible_structure_main_existence none) _)) (valuation_of_variable_admissible_structure_main_existence _)) (valuation_of_variable_admissible_structure_main_existence _)) (valuation_of_variable_admissible_structure_main_existence _))
      simp only [mul_one, zero_add]
      linarith
    have hcard : (Finset.univ.filter fun p => (q a e e' p).2.2.2 = c).card ≤ 2 * 2 * (2 ^ g * 2 ^ g) :=
      (Finset.card_filter_le _ _).trans (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun])
    exact monotone_in_degree_admissible_structure_main_existence ((Nat.add_le_add_left hcard _).trans (lift_growth_bound_admissible_structure_main_existence hG g M))
      (valuation_of_sum_admissible_structure_main_existence _ _ fun p _ => log_height_bound_2 p)
  · refine (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun p _ =>
      (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_)
    have := ((((isWeightedHomogeneous_C (fun o : Option (derivation_rank_kernel_structure g M) => o.elim 0 fun _ => (1 : ℕ))
      (u a e e' p)).mul ((isWeightedHomogeneous_X ℤ _ none).pow (8 * M * (n a e e' p % M)))).mul
        (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).1))).mul
          (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.1))).mul
            (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.2.1))
    simpa using this
  · dsimp only
    have hθ : ∀ c, theta_series_zero_linear_term M τ c = rational_point_lattice_term 0 M τ 0 c := fun c => eq_zero_gaussian_theta_transformations M τ 0 c
    have ratio_le_sum_cross : ∀ c, aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M τ))
        (∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), C (u a e e' p) *
          X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) * X (some (q a e e' p).2.1) *
            X (some (q a e e' p).2.2.1)) =
        ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), (u a e e' p : ℂ) *
          exp (2 * Real.pi * I / M) ^ n a e e' p * rational_point_lattice_term 0 M τ 0 (q a e e' p).1 *
            rational_point_lattice_term 0 M τ 0 (q a e e' p).2.1 * rational_point_lattice_term 0 M τ 0 (q a e e' p).2.2.1 := fun c => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => polynomial_aeval_theta_series_identity hM τ _ _ _ _ _
    refine ⟨?_, fun j k => ?_⟩
    · simp only [ratio_le_sum_cross, hθ]
      rw [fiberwise_sum_reindex (fun p => (q a e e' p).2.2.2)]
      exact (H a e e' τ hτ).1
    · simp only [ratio_le_sum_cross, hθ, eval_even_pair]
      rw [fiberwise_sum_reindex (fun p => (q a e e' p).2.2.2), ← (H a e e' τ hτ).2 j k]
      ring

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
