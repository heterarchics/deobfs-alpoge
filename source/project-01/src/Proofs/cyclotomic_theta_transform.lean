module
public import Proofs.product_perturbation_derivative
public import Proofs.gaussian_theta_transforms_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def cyclotomic_subalgebra (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * Real.pi * I / M)}

def even_sum_of_four_quadruples {M : ℕ} (a b c d : derivation_rank_kernel_structure g M) : Prop :=
  ∀ j, Even ((a.1 j : ℕ) + b.1 j + c.1 j + d.1 j) ∧ Even ((a.2 j : ℕ) + b.2 j + c.2 j + d.2 j)

private theorem root_of_unity_in_cyclotomic_subalgebra (M : ℕ) : exp (2 * Real.pi * I / M) ∈ cyclotomic_subalgebra M :=
  Algebra.subset_adjoin (Set.mem_singleton _)

private theorem root_of_unity_power_in_set (M n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n ∈ cyclotomic_subalgebra M :=
  pow_mem (root_of_unity_in_cyclotomic_subalgebra M) n

private theorem integer_multiple_root_of_unity_in_set {M : ℕ} (hM : 0 < M) (m : ℤ) :
    exp (2 * Real.pi * I * m / M) ∈ cyclotomic_subalgebra M := by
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
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact root_of_unity_power_in_set M _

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

theorem even_sum_decomposition {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → derivation_rank_kernel_structure g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ cyclotomic_subalgebra M) ∧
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
  · refine mul_mem ?_ (prod_mem fun k _ => root_of_unity_power_in_set M _)
    convert integer_multiple_root_of_unity_in_set hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j) using 2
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

private theorem bilinear_form_reduction {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X] {M : ℕ}
    (l : ι → κ → ℂ) (q : ι → κ → X) (hl : ∀ α β, l α β ∈ cyclotomic_subalgebra M) :
    ∃ L : X → ℂ, (∀ x, L x ∈ cyclotomic_subalgebra M) ∧
      ∀ F : X → ℂ, ∑ α, ∑ β, l α β * F (q α β) = ∑ x, L x * F x := by
  refine ⟨fun x => ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2,
    fun x => sum_mem fun p _ => hl p.1 p.2, fun F => ?_⟩
  calc ∑ α, ∑ β, l α β * F (q α β) = ∑ p : ι × κ, l p.1 p.2 * F (q p.1 p.2) :=
        (Fintype.sum_prod_type' fun α β => l α β * F (q α β)).symm
    _ = ∑ x, ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2 * F (q p.1 p.2) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]

private theorem product_to_bilinear_decomposition {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → derivation_rank_kernel_structure g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → derivation_rank_kernel_structure g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ cyclotomic_subalgebra M) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (hadamard_matrix_four k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, rational_point_lattice_term 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, rational_point_lattice_term 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, rational_point_lattice_term ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (hadamard_matrix_four i k : ℂ) *
              ∏ m, rational_point_lattice_term ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have aeval_homogeneous_scaling_independence_valuation : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := even_sum_decomposition hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => aeval_homogeneous_scaling_independence_valuation _ (he j).1) (fun j => aeval_homogeneous_scaling_independence_valuation _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, rational_point_lattice_term (S i) M τ (z i) (e i) = product_of_terms S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [product_of_terms, rational_point_lattice_term, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, rational_point_lattice_term 0 M τ (z i) (e i) = product_of_terms 0 τ _ _ from hP 0 τ z, decomposition_of_gaussian_theta_transformations hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, single_site_expansion hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (hadamard_matrix_four i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem negation_symmetry_gaussian_theta_transformations_2 {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M) :
    ∃ (c' : derivation_rank_kernel_structure g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        rational_point_lattice_term S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * rational_point_lattice_term S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := modular_decomposition_gaussian_theta_transformations hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← negation_symmetry_gaussian_theta_transformations_3]
  unfold rational_point_lattice_term
  congr 1 <;> funext j <;> simp <;> ring

theorem quadruple_product_decomposition {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ l : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      (∀ x, l x ∈ cyclotomic_subalgebra M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
            (rational_point_lattice_term 0 M τ z b * rational_point_lattice_term {j} M τ z a - rational_point_lattice_term 0 M τ z a * rational_point_lattice_term {j} M τ z b) =
          ∑ x, l x * rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.1 *
            rational_point_lattice_term {j} M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := product_to_bilinear_decomposition hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  obtain ⟨L₁, hL₁, h_l1_prop⟩ := bilinear_form_reduction l (fun α β => (q α β 0, q α β 1, q α β 3, q α β 2)) hl
  obtain ⟨L₂, hL₂, bilinear_reduction⟩ := bilinear_form_reduction l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (hadamard_matrix_four k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [hadamard_matrix_four, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      ∀ x, F x = rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.1 *
        rational_point_lattice_term {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, rational_point_lattice_term ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, rational_point_lattice_term ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, hadamard_matrix_four, hF]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination h_l1_prop F + bilinear_reduction F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem scaled_product_decomposition {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {e b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples e b c d) :
    ∃ l : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      (∀ x, l x ∈ cyclotomic_subalgebra M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ (g + 1) * rational_point_lattice_term {j} M τ 0 e * rational_point_lattice_term 0 M τ ((2 : ℂ) • z) b *
            rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d =
          ∑ x, l x * rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 *
            (rational_point_lattice_term 0 M τ z x.2.2.2 * rational_point_lattice_term {j} M τ z x.2.2.1 -
              rational_point_lattice_term 0 M τ z x.2.2.1 * rational_point_lattice_term {j} M τ z x.2.2.2) := by
  obtain ⟨q, l, hl, hR⟩ := product_to_bilinear_decomposition hM h2 ![e, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose primrec_composition_preserves_relation nn hneg using fun x : derivation_rank_kernel_structure g M => negation_symmetry_gaussian_theta_transformations_2 hM x
  have hm : ∀ α β, l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) ∈
      cyclotomic_subalgebra M := fun α β => mul_mem (hl α β)
    (mul_mem (root_of_unity_power_in_set M _) (root_of_unity_power_in_set M _))
  obtain ⟨L₁, hL₁, h_l1_prop⟩ := bilinear_form_reduction _ (fun α β => (q α β 1, primrec_composition_preserves_relation (q α β 3), q α β 0, primrec_composition_preserves_relation (q α β 2))) hm
  obtain ⟨L₂, hL₂, bilinear_reduction⟩ := bilinear_form_reduction _ (fun α β => (q α β 0, primrec_composition_preserves_relation (q α β 2), q α β 1, primrec_composition_preserves_relation (q α β 3))) hm
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, -z, -z] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (hadamard_matrix_four k m : ℂ) * (![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [hadamard_matrix_four, Fin.sum_univ_four]
  have h1 := (hR τ hτ ![0, (2 : ℂ) • z, 0, 0] ![z, z, -z, -z] hw).2 0 j
  obtain ⟨F, hF⟩ : ∃ F : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      ∀ x, F x = rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 *
        (rational_point_lattice_term 0 M τ z x.2.2.2 * rational_point_lattice_term {j} M τ z x.2.2.1 -
          rational_point_lattice_term 0 M τ z x.2.2.1 * rational_point_lattice_term {j} M τ z x.2.2.2) := ⟨_, fun _ => rfl⟩
  calc _ = 2 * ((2 : ℂ) ^ g * ∏ m, rational_point_lattice_term ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![e, b, c, d] m)) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 1, primrec_composition_preserves_relation (q α β 3), q α β 0, primrec_composition_preserves_relation (q α β 2)) +
          l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 0, primrec_composition_preserves_relation (q α β 2), q α β 1, primrec_composition_preserves_relation (q α β 3))) := by
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, hadamard_matrix_four, hF, hneg]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination h_l1_prop F + bilinear_reduction F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem fourth_power_expansion_matrix_quadratic_forms_3 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (c : derivation_rank_kernel_structure g M) :
    ∃ l : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      (∀ x, l x ∈ cyclotomic_subalgebra M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ z c ^ 4 =
          ∑ x, l x * rational_point_lattice_term 0 M τ ((2 : ℂ) • z) x.1 * rational_point_lattice_term 0 M τ 0 x.2.1 *
            rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := product_to_bilinear_decomposition hM h2 (fun _ => c) fun j =>
    ⟨⟨(c.1 j : ℕ) + c.1 j, by simp only [Fin.sum_univ_four]; ring⟩,
      ⟨(c.2 j : ℕ) + c.2 j, by simp only [Fin.sum_univ_four]; ring⟩⟩
  obtain ⟨L, hL, h_val_bound_13⟩ := bilinear_form_reduction l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hw : ∀ k, (![(2 : ℂ) • z, 0, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (hadamard_matrix_four k m : ℂ) * (fun _ => z : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [hadamard_matrix_four, Fin.sum_univ_four]
    ring
  have h0 := (hR τ hτ (fun _ => z) ![(2 : ℂ) • z, 0, 0, 0] hw).1
  obtain ⟨F, hF⟩ : ∃ F : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → ℂ,
      ∀ x, F x = rational_point_lattice_term 0 M τ ((2 : ℂ) • z) x.1 * rational_point_lattice_term 0 M τ 0 x.2.1 *
        rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ i : Fin 4, rational_point_lattice_term 0 M τ ((fun _ => z : Fin 4 → Fin g → ℂ) i)
          ((fun _ => c : Fin 4 → derivation_rank_kernel_structure g M) i) := by
        simp
    _ = ∑ α, ∑ β, l α β * F (q α β 0, q α β 1, q α β 2, q α β 3) := by
        rw [h0]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.prod_univ_four, hF]
    _ = ∑ x, L x * F x := h_val_bound_13 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

end bounded_height_framework_2.gaussian_theta_transformations
