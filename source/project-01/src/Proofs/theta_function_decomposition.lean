module
public import Proofs.cyclotomic_theta_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem measure_reindexing {ι Q : Type*} [Fintype ι] [Fintype Q] {M : ℕ} (q : ι → Q) (l : ι → ℂ)
    (hl : ∀ p, l p ∈ cyclotomic_subalgebra M) :
    ∃ L : Q → ℂ, (∀ x, L x ∈ cyclotomic_subalgebra M) ∧ ∀ F : Q → ℂ, ∑ p, l p * F (q p) = ∑ x, L x * F x := by
  classical
  refine ⟨fun x => ∑ p, if q p = x then l p else 0, fun x => Subalgebra.sum_mem _ fun p _ => ?_, fun F => ?_⟩
  · split_ifs
    exacts [hl p, Subalgebra.zero_mem _]
  · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp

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
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, l p ∈ cyclotomic_subalgebra M) ∧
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
  obtain ⟨q, l, hl, h⟩ := even_sum_decomposition hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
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

private theorem bilinear_sum_identity (Y : Fin 4 → Fin 4 → ℂ) :
    (∑ k, ∑ k', (hadamard_matrix_four 0 k : ℂ) * (hadamard_matrix_four 0 k' : ℂ) * Y k k') +
        (∑ k, ∑ k', (hadamard_matrix_four 1 k : ℂ) * (hadamard_matrix_four 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (hadamard_matrix_four 0 k : ℂ) * (hadamard_matrix_four 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (hadamard_matrix_four 1 k : ℂ) * (hadamard_matrix_four 0 k' : ℂ) * Y k k') =
      Y 2 2 + Y 3 3 + Y 2 3 + Y 3 2 := by
  simp [Fin.sum_univ_four, hadamard_matrix_four]
  ring

private theorem triple_sum_identity_gaussian_theta_transformations (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (hadamard_matrix_four i k : ℂ) * (hadamard_matrix_four i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, hadamard_matrix_four]
  ring


private theorem vec_four_index {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem weighted_bilinear_sum_identity {ι : Type*} [Fintype ι] (l : ι → ℂ) (Y : ι → Fin 4 → Fin 4 → ℂ) :
    (∑ p, l p * ∑ k, ∑ k', (hadamard_matrix_four 0 k : ℂ) * (hadamard_matrix_four 0 k' : ℂ) * Y p k k') +
        (∑ p, l p * ∑ k, ∑ k', (hadamard_matrix_four 1 k : ℂ) * (hadamard_matrix_four 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (hadamard_matrix_four 0 k : ℂ) * (hadamard_matrix_four 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (hadamard_matrix_four 1 k : ℂ) * (hadamard_matrix_four 0 k' : ℂ) * Y p k k') =
      ∑ p, l p * (Y p 2 2 + Y p 3 3 + Y p 2 3 + Y p 3 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← bilinear_sum_identity (Y p)]
  ring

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

theorem quadruple_theta_decomposition {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ l : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      (∀ x, l x ∈ cyclotomic_subalgebra M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
            (rational_point_lattice_term 0 M τ z a * rational_point_lattice_term 0 M τ z b) =
          ∑ x, l x * rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 *
            (rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2) ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
            (rational_point_lattice_term {j, k} M τ z a * rational_point_lattice_term 0 M τ z b + rational_point_lattice_term 0 M τ z a * rational_point_lattice_term {j, k} M τ z b -
              rational_point_lattice_term {j} M τ z a * rational_point_lattice_term {k} M τ z b - rational_point_lattice_term {k} M τ z a * rational_point_lattice_term {j} M τ z b) =
          ∑ x, l x * rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 *
            (rational_point_lattice_term {j, k} M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2 +
              rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term {j, k} M τ 0 x.2.2.2 +
              rational_point_lattice_term {j} M τ 0 x.2.2.1 * rational_point_lattice_term {k} M τ 0 x.2.2.2 +
              rational_point_lattice_term {k} M τ 0 x.2.2.1 * rational_point_lattice_term {j} M τ 0 x.2.2.2) := by
  classical
  obtain ⟨q, l, hl, H⟩ := main_decomposition_existence_gaussian_theta_transformations hM h2 ![a, b, c, d] (fun _ => 1) (fun _ => Or.inl rfl)
    (sum_first_component_even h) (sum_second_component_even h)
  obtain ⟨L, hL, hF⟩ := measure_reindexing (fun p => (q p 0, q p 1, q p 2, q p 3)) l hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hT : ∀ m : Fin 4, (fun t => ∑ r, (hadamard_matrix_four m r : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) r t) =
      (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m := fun m => by
    funext t
    fin_cases m <;> simp [hadamard_matrix_four, Fin.sum_univ_four] <;> ring
  obtain ⟨H0, H2⟩ := H τ hτ ![z, z, 0, 0]
  simp only [hT, Int.cast_one, one_smul, one_pow, one_mul] at H0 H2
  refine ⟨?_, fun j k => ?_⟩
  · simp only [Fin.prod_univ_four, vec_four_index] at H0
    simp only [mul_assoc]
    rw [← hF fun x => rational_point_lattice_term 0 M τ z x.1 * (rational_point_lattice_term 0 M τ z x.2.1 *
      (rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (H0.trans ?_)
    · ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  · have key := congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (H2 0 0 j k) (H2 1 1 j k))
      (H2 0 1 j k)) (H2 1 0 j k)
    simp only [weighted_bilinear_sum_identity] at key
    simp only [mul_assoc]
    rw [← hF fun x => rational_point_lattice_term 0 M τ z x.1 * (rational_point_lattice_term 0 M τ z x.2.1 *
      (rational_point_lattice_term {j, k} M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2 +
        rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term {j, k} M τ 0 x.2.2.2 +
        rational_point_lattice_term {j} M τ 0 x.2.2.1 * rational_point_lattice_term {k} M τ 0 x.2.2.2 +
        rational_point_lattice_term {k} M τ 0 x.2.2.1 * rational_point_lattice_term {j} M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (key.trans ?_)
    · simp +decide only [Fin.prod_univ_four, vec_four_index, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      simp +decide only [Fin.prod_univ_four, vec_four_index, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring

theorem quadruple_theta_vanishing_identity {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ l : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      (∀ x, l x ∈ cyclotomic_subalgebra M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∑ x, l x * rational_point_lattice_term 0 M τ 0 x.1 * rational_point_lattice_term 0 M τ 0 x.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.1 *
          rational_point_lattice_term 0 M τ 0 x.2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
            (rational_point_lattice_term {j} M τ 0 a * rational_point_lattice_term {k} M τ 0 b + rational_point_lattice_term {k} M τ 0 a * rational_point_lattice_term {j} M τ 0 b) =
          ∑ x, l x * rational_point_lattice_term 0 M τ 0 x.1 * rational_point_lattice_term 0 M τ 0 x.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.1 *
            rational_point_lattice_term {j, k} M τ 0 x.2.2.2 := by
  classical
  choose q l hl H using fun e => main_decomposition_existence_gaussian_theta_transformations hM h2 ![a, b, c, d] (sign_vector_def_gaussian_theta_transformations e) (sign_vector_entries_are_pm_one e)
    (sum_first_component_even h) (sum_second_component_even h)
  obtain ⟨L, hL, hF⟩ := measure_reindexing (fun p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) =>
      (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0))
    (fun p => ((sign_vector_def_gaussian_theta_transformations p.1 0 * sign_vector_def_gaussian_theta_transformations p.1 1 : ℤ) : ℂ) * l p.1 p.2)
    fun p => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (hl _ _)
  refine ⟨L, hL, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((sign_vector_def_gaussian_theta_transformations e 0 * sign_vector_def_gaussian_theta_transformations e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      vec_four_index] at key
    simp only [mul_assoc]
    rw [← hF fun x => rational_point_lattice_term 0 M τ 0 x.1 * (rational_point_lattice_term 0 M τ 0 x.2.1 *
      (rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, sign_vector_def_gaussian_theta_transformations]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((sign_vector_def_gaussian_theta_transformations e 0 * sign_vector_def_gaussian_theta_transformations e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [triple_sum_exchange_gaussian_theta_transformations (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, triple_sum_identity_gaussian_theta_transformations, Pi.zero_apply, smul_zero, mul_zero,
      Finset.sum_const_zero, hz] at key
    rw [sign_sum_scaled_identity (fun s m => rational_point_lattice_term s M τ 0 (![a, b, c, d] m))] at key
    simp only [vec_four_index] at key
    simp only [mul_assoc]
    rw [← hF fun x => rational_point_lattice_term 0 M τ 0 x.1 * (rational_point_lattice_term 0 M τ 0 x.2.1 *
      (rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term {j, k} M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

end bounded_height_framework_2.gaussian_theta_transformations
