module
public import Proofs.cyclotomic_gaussian_subalgebra

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open Matrix Complex bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

variable {g : ℕ}

abbrev quadruple_root_of_unity_type (g M : ℕ) : Type :=
  derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M

abbrev index_pair_type_simultaneous_vanishing_lift (g : ℕ) : Type := Fin 2 × (Fin g → Fin 2) × (Fin g → Fin 2)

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

private theorem gaussian_sum_product_expansion {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → derivation_rank_kernel_structure g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → derivation_rank_kernel_structure g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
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
  obtain ⟨q, l, hl, h⟩ := gaussian_sum_identity_with_even_sums hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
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

private theorem gaussian_sum_commutator_identity {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ (q : index_pair_type_simultaneous_vanishing_lift g → quadruple_root_of_unity_type g M) (n : index_pair_type_simultaneous_vanishing_lift g → ℕ), ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
            (rational_point_lattice_term 0 M τ z b * rational_point_lattice_term {j} M τ z a - rational_point_lattice_term 0 M τ z a * rational_point_lattice_term {j} M τ z b) =
          ∑ p, exp (2 * Real.pi * I / M) ^ n p * rational_point_lattice_term 0 M τ z (q p).1 * rational_point_lattice_term 0 M τ z (q p).2.1 *
            rational_point_lattice_term 0 M τ 0 (q p).2.2.1 * rational_point_lattice_term {j} M τ 0 (q p).2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := gaussian_sum_product_expansion hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose n hn using hl
  refine ⟨fun p => if p.1 = 0 then (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 3, q p.2.1 p.2.2 2)
    else (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 2, q p.2.1 p.2.2 3), fun p => n p.2.1 p.2.2,
    fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (hadamard_matrix_four k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [hadamard_matrix_four, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : quadruple_root_of_unity_type g M → ℂ,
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
    _ = _ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [hF, hn]
        simp
        ring

private theorem gaussian_sum_algebra_map_compatibility (F : localized_ring_gaussian_theta_transformations g) :
    alg_hom_to_extension g F = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (include_algebra_map g F) := rfl

private theorem eval_commutes_with_algebra_map_simultaneous_vanishing_lift (M : ℕ) (j : Fin g) (a : derivation_rank_kernel_structure g M) :
    derivation_for_index j (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (normalized_polynomial M a)) =
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (constant_one_element g * extended_polynomial {j} M 1 a) := by
  rw [derivation_vanishes_on_algebra_image, normalized_polynomial, Derivation.leibniz,
    coefficient_at_index_zero, coefficient_cons_multiset, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private theorem evaluation_determines_element {f f' : extended_algebra_abbreviation g} (h : ∀ x, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x f = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x f') :
    f = f' := Subtype.ext (funext h)

private theorem eval_of_scaled_sum (x : opens_sigma_g g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : derivation_rank_kernel_structure g M) : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (extended_polynomial s M r c) =
      rational_point_lattice_term s M (matrix_from_extended_function fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem constant_one_evaluation_at_right_injection (x : opens_sigma_g g) : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (constant_one_element g) = x.1 (.inr none) := rfl

private theorem eval_zero_gives_left_inl_none (x : opens_sigma_g g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (include_algebra_map g (scalar_at_none g)) = x.1 (.inl none) := rfl

private theorem eval_of_multiset_sum (x : opens_sigma_g g) (s : Multiset (Fin g)) (M : ℕ)
    (c : derivation_rank_kernel_structure g M) : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (include_algebra_map g (matrix_function_in_ring s M c)) =
      rational_point_lattice_term s M (matrix_from_extended_function fun t => x.1 (.inl t)) 0 c := rfl

theorem bilinear_determinant_identity_transfer {ι : Type} [Fintype ι] {M : ℕ} {a b c d : derivation_rank_kernel_structure g M} (q : ι → quadruple_root_of_unity_type g M) (l : ι → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
          (rational_point_lattice_term 0 M τ z b * rational_point_lattice_term {j} M τ z a - rational_point_lattice_term 0 M τ z a * rational_point_lattice_term {j} M τ z b) =
        ∑ x : ι, l x * rational_point_lattice_term 0 M τ z (q x).1 * rational_point_lattice_term 0 M τ z (q x).2.1 *
          rational_point_lattice_term 0 M τ 0 (q x).2.2.1 * rational_point_lattice_term {j} M τ 0 (q x).2.2.2) (j : Fin g) :
    (2 : complex_extension_type g) ^ g * alg_hom_to_extension g (theta_series_with_characteristic M c) * alg_hom_to_extension g (theta_series_with_characteristic M d) *
        (algebra_map_coefficient M b * derivation_for_index j (algebra_map_coefficient M a) -
          algebra_map_coefficient M a * derivation_for_index j (algebra_map_coefficient M b)) =
      ∑ x : ι, algebraMap ℂ (complex_extension_type g) (l x) * algebra_map_coefficient M (q x).1 * algebra_map_coefficient M (q x).2.1 *
        alg_hom_to_extension g (theta_series_with_characteristic M (q x).2.2.1) * evaluation_via_monomial_map M (q x).2.2.2 j := by
  have hA :
      (2 : extended_algebra_abbreviation g) ^ g * include_algebra_map g (theta_series_with_characteristic M c) * include_algebra_map g (theta_series_with_characteristic M d) *
          (normalized_polynomial M b * (constant_one_element g * extended_polynomial {j} M 1 a) -
            normalized_polynomial M a * (constant_one_element g * extended_polynomial {j} M 1 b)) =
        ∑ x : ι, algebraMap ℂ (extended_algebra_abbreviation g) (l x) * normalized_polynomial M (q x).1 * normalized_polynomial M (q x).2.1 *
          include_algebra_map g (theta_series_with_characteristic M (q x).2.2.1) * include_algebra_map g (scalar_at_none g * matrix_function_in_ring {j} M (q x).2.2.2) := by
    refine evaluation_determines_element fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      normalized_polynomial, theta_series_with_characteristic, eval_of_scaled_sum, constant_one_evaluation_at_right_injection, eval_zero_gives_left_inl_none,
      eval_of_multiset_sum, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (extended_algebra_abbreviation g) (complex_extension_type g)] at h
  simp only [algebra_map_coefficient, eval_commutes_with_algebra_map_simultaneous_vanishing_lift, evaluation_via_monomial_map, gaussian_sum_algebra_map_compatibility, map_mul]
  linear_combination h

theorem bilinear_identity_root_of_unity {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ (q : index_pair_type_simultaneous_vanishing_lift g → quadruple_root_of_unity_type g M) (n : index_pair_type_simultaneous_vanishing_lift g → ℕ), ∀ j : Fin g,
      (2 : complex_extension_type g) ^ g * alg_hom_to_extension g (theta_series_with_characteristic M c) * alg_hom_to_extension g (theta_series_with_characteristic M d) *
          (algebra_map_coefficient M b * derivation_for_index j (algebra_map_coefficient M a) -
            algebra_map_coefficient M a * derivation_for_index j (algebra_map_coefficient M b)) =
        ∑ p, algebraMap ℂ (complex_extension_type g) (exp (2 * Real.pi * I / M) ^ n p) * algebra_map_coefficient M (q p).1 *
          algebra_map_coefficient M (q p).2.1 * alg_hom_to_extension g (theta_series_with_characteristic M (q p).2.2.1) * evaluation_via_monomial_map M (q p).2.2.2 j := by
  obtain ⟨q, n, hrel⟩ := gaussian_sum_commutator_identity hM h2 h
  exact ⟨q, n, bilinear_determinant_identity_transfer q _ hrel⟩

theorem det_of_matrix_family_equals_scalar_product {M : ℕ} (c : ℕ) (E : Fin g → derivation_rank_kernel_structure g M) :
    scaled_squared_generator g c * (Matrix.of fun i j => evaluation_via_monomial_map M (E i) j).det = c * alg_hom_to_extension g (frame_determinant_element M E) := by
  symm
  have hm : (Matrix.of fun i j => evaluation_via_monomial_map M (E i) j) =
      (alg_hom_to_extension g).mapMatrix (scalar_at_none g • Matrix.of fun i j => matrix_function_in_ring {j} M (E i)) := by
    ext i j
    rfl
  rw [scaled_squared_generator, frame_determinant_element, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc, ← map_mul]
  congr 2
  ring

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
