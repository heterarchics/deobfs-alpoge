module
public import Proofs.gaussian_theta_transformations_13
public import Proofs.theta_series_expansion

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private def equiv_on_direct_sum_decomposition (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) :
    derivation_index_type g M ≃ derivation_index_type g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma first_component_commutes_with_equiv (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (x : derivation_index_type g M) :
    index_to_coefficient (equiv_on_direct_sum_decomposition σ x) = σ (index_to_coefficient x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma second_component_invariant_under_equiv (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (x : derivation_index_type g M) : index_is_derivative_flag (equiv_on_direct_sum_decomposition σ x) = index_is_derivative_flag x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma sum_elim_invariant_under_equiv (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (f : Fin g → ℚ)
    (x : derivation_index_type g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : derivation_rank_kernel_structure g M × Fin g => f p.2)
        (equiv_on_direct_sum_decomposition σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : derivation_rank_kernel_structure g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma evaluation_factorization_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) (z : Fin g → ℂ)
    (x : derivation_index_type g M) :
    twisted_evaluation_map_gaussian_theta_transformations_3 M τ σ ε z x =
      ε (index_to_coefficient x) * evaluation_map_gaussian_theta_transformations_3 M τ z (equiv_on_direct_sum_decomposition σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def product_of_epsilon_powers (ε : derivation_rank_kernel_structure g M → ℂ) (m : derivation_index_type g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (index_to_coefficient x) ^ m x

private lemma product_reindexed_by_support (ε : derivation_rank_kernel_structure g M → ℂ)
    (m : derivation_index_type g M →₀ ℕ) :
    product_of_epsilon_powers ε m = ∏ s : indexed_finite_type_gaussian_theta_transformations m, ε (index_to_coefficient s.1) := by
  rw [product_of_epsilon_powers, Fintype.prod_sigma]
  simp

private def twisted_polynomial_map_gaussian_theta_transformations (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (P : MvPolynomial (derivation_index_type g M) ℂ) :
    MvPolynomial (derivation_index_type g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m) (P.coeff m * product_of_epsilon_powers ε m)

private lemma twisted_polynomial_evaluation_identity (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_index_type g M) ℂ) :
    eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (twisted_polynomial_map_gaussian_theta_transformations σ ε P) =
      eval (twisted_evaluation_map_gaussian_theta_transformations_3 M τ σ ε z) P := by
  rw [eval_eq' (twisted_evaluation_map_gaussian_theta_transformations_3 M τ σ ε z), twisted_polynomial_map_gaussian_theta_transformations, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [evaluation_factorization_gaussian_theta_transformations, mul_pow, Finset.prod_mul_distrib, product_of_epsilon_powers,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (equiv_on_direct_sum_decomposition σ).symm _ _ fun y => by simp

private lemma polynomial_evaluation_as_finite_sum (P : MvPolynomial (derivation_index_type g M) ℂ)
    (S : Finset (derivation_index_type g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    polynomial_evaluation_via_tsum P A v = ∑ m ∈ S, P.coeff m * constrained_tsum_complex m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma twisted_polynomial_evaluation_expansion (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (P : MvPolynomial (derivation_index_type g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    polynomial_evaluation_via_tsum (twisted_polynomial_map_gaussian_theta_transformations σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * product_of_epsilon_powers ε m *
        constrained_tsum_complex (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (equiv_on_direct_sum_decomposition σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (equiv_on_direct_sum_decomposition σ x)
  have hcoeff : ∀ m ∈ P.support,
      (twisted_polynomial_map_gaussian_theta_transformations σ ε P).coeff (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m) =
        P.coeff m * product_of_epsilon_powers ε m := by
    intro m hm
    rw [twisted_polynomial_map_gaussian_theta_transformations, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (twisted_polynomial_map_gaussian_theta_transformations σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [twisted_polynomial_map_gaussian_theta_transformations, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [polynomial_evaluation_as_finite_sum _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma fiber_finiteness_gaussian_theta_transformations (hM : 0 < M) (m : derivation_index_type g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ | sum_outer_product_matrix n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : shifted_rational_vector n s j * shifted_rational_vector n s j ≤ A j j := by
    rw [← hn, sum_outer_product_matrix, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => shifted_rational_vector n s j * shifted_rational_vector n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : shifted_rational_vector n s j =
      (n s j : ℚ) + (((index_to_coefficient s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((index_to_coefficient s.1).1 j : ℕ) : ℚ) / M := by positivity
  have imaginary_part_inequality : (((index_to_coefficient s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((index_to_coefficient s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (shifted_rational_vector n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (shifted_rational_vector n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def equiv_sigma_congr_on_finsupp (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (m : derivation_index_type g M →₀ ℕ) :
    indexed_finite_type_gaussian_theta_transformations (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m) ≃ indexed_finite_type_gaussian_theta_transformations m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (equiv_on_direct_sum_decomposition σ).symm

private lemma sum_reindex_equiv_map_domain {X : Type*} [AddCommMonoid X]
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (m : derivation_index_type g M →₀ ℕ)
    (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) (f : derivation_index_type g M → (Fin g → ℤ) → X) :
    ∑ s : indexed_finite_type_gaussian_theta_transformations (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m), f s.1 (n (equiv_sigma_congr_on_finsupp σ m s)) =
      ∑ s : indexed_finite_type_gaussian_theta_transformations m, f (equiv_on_direct_sum_decomposition σ s.1) (n s) :=
  Fintype.sum_equiv (equiv_sigma_congr_on_finsupp σ m) _ _ fun s => by
    show f s.1 _ = f (equiv_on_direct_sum_decomposition σ ((equiv_on_direct_sum_decomposition σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma equiv_map_domain_snd_eq (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (m : derivation_index_type g M →₀ ℕ) (s : indexed_finite_type_gaussian_theta_transformations (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m)) :
    s.1 = equiv_on_direct_sum_decomposition σ (equiv_sigma_congr_on_finsupp σ m s).1 :=
  ((equiv_on_direct_sum_decomposition σ).apply_symm_apply s.1).symm

private lemma congr_equiv_map_domain (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : derivation_index_type g M →₀ ℕ) (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ)
    (s : indexed_finite_type_gaussian_theta_transformations (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m)) :
    shifted_rational_vector (fun s => n (equiv_sigma_congr_on_finsupp σ m s)) s = shifted_rational_vector n (equiv_sigma_congr_on_finsupp σ m s) := by
  funext j
  simp only [shifted_rational_vector]
  rw [equiv_map_domain_snd_eq σ m s, first_component_commutes_with_equiv, hσ1]

private lemma exp_rational_angle_equals_root_of_unity_pow (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      root_of_unity_gaussian_theta_transformations M k ^ x := by
  rw [root_of_unity_gaussian_theta_transformations, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma ring_equiv_exp_product_identity (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have omega1_relation : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, exp_rational_angle_equals_root_of_unity_pow, map_zpow₀, hφ, ← exp_rational_angle_equals_root_of_unity_pow,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hdm := Nat.mod_add_div (k * b) M
  generalize k * b % M = r at hdm ⊢
  generalize k * b / M = q at hdm ⊢
  have hr : (r : ℂ) = k * b - M * q := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hdm
  refine ⟨-(n * q), ?_⟩
  push_cast
  rw [hr]
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma gauss_sum_transform_under_ring_equiv (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (hσ : ∀ c, σ c = cone_element_scalar_mult hM k c)
    (m : derivation_index_type g M →₀ ℕ) (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) :
    product_of_epsilon_powers (twisting_factor M k) m * exponential_phase_factor (fun s => n (equiv_sigma_congr_on_finsupp σ m s)) =
      φ (exponential_phase_factor n) := by
  have dg_deg_bot_eq := sum_reindex_equiv_map_domain σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((index_to_coefficient x).1 j : ℕ) : ℚ) / M) *
      (((index_to_coefficient x).2 j : ℕ) : ℚ) / M
  simp only [exponential_phase_factor, shifted_rational_vector]
  rw [dg_deg_bot_eq, product_reindexed_by_support]
  simp only [first_component_commutes_with_equiv, hσ, cone_element_scalar_mult, twisting_factor, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact ring_equiv_exp_product_identity φ k hφ hM (n s j) _ _

private lemma matrix_quadratic_form_transform_under_ring_equiv (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (hσ : ∀ c, σ c = cone_element_scalar_mult hM k c)
    (m : derivation_index_type g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    product_of_epsilon_powers (twisting_factor M k) m *
        constrained_tsum_complex (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m) A v =
      φ (constrained_tsum_complex m A v) := by
  have hσ1 : ∀ x : derivation_index_type g M,
      (index_to_coefficient (equiv_on_direct_sum_decomposition σ x)).1 = (index_to_coefficient x).1 := by
    intro x
    rw [first_component_commutes_with_equiv, hσ]
    rfl
  have h_sigma_fst : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have h_measure_bound_2 : ∀ n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ,
      sum_outer_product_matrix (fun s => n (equiv_sigma_congr_on_finsupp σ m s)) = sum_outer_product_matrix n := by
    intro n
    simp only [sum_outer_product_matrix, congr_equiv_map_domain σ h_sigma_fst m n]
    exact Equiv.sum_comp (equiv_sigma_congr_on_finsupp σ m)
      (fun s => Matrix.of fun j l => shifted_rational_vector n s j * shifted_rational_vector n s l)
  have hz : ∀ n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ,
      filtered_vector_sum (fun s => n (equiv_sigma_congr_on_finsupp σ m s)) = filtered_vector_sum n := by
    intro n
    have h_theta_transform_4 : ∀ s : indexed_finite_type_gaussian_theta_transformations (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m),
        index_is_derivative_flag s.1 = index_is_derivative_flag (equiv_sigma_congr_on_finsupp σ m s).1 := fun s => by
      rw [equiv_map_domain_snd_eq σ m s, second_component_invariant_under_equiv]
    simp only [filtered_vector_sum, congr_equiv_map_domain σ h_sigma_fst m n, h_theta_transform_4]
    exact Equiv.sum_comp (equiv_sigma_congr_on_finsupp σ m)
      (fun s => if index_is_derivative_flag s.1 then shifted_rational_vector n s else 0)
  have hw : ∀ n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ,
      product_over_components (fun s => n (equiv_sigma_congr_on_finsupp σ m s)) = product_over_components n := by
    intro n
    unfold product_over_components
    refine Fintype.prod_equiv (equiv_sigma_congr_on_finsupp σ m) _ _ fun s => ?_
    rw [congr_equiv_map_domain σ h_sigma_fst m n s]
    conv_lhs => rw [equiv_map_domain_snd_eq σ m s]
    exact sum_elim_invariant_under_equiv σ (shifted_rational_vector n (equiv_sigma_congr_on_finsupp σ m s)) _
  let E : {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ // sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v} ≃
      {n : indexed_finite_type_gaussian_theta_transformations (Finsupp.equivMapDomain (equiv_on_direct_sum_decomposition σ) m) → Fin g → ℤ //
        sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (equiv_sigma_congr_on_finsupp σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ sum_outer_product_matrix (fun s => n (equiv_sigma_congr_on_finsupp σ m s)) = A ∧
        filtered_vector_sum (fun s => n (equiv_sigma_congr_on_finsupp σ m s)) = v
      rw [h_measure_bound_2, hz]
  have : Finite {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ //
      sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v} :=
    ((fiber_finiteness_gaussian_theta_transformations hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ //
      sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v}
  unfold constrained_tsum_complex
  rw [← Equiv.tsum_eq E (fun n => (product_over_components n.1 : ℂ) * exponential_phase_factor n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (equiv_sigma_congr_on_finsupp σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← gauss_sum_transform_under_ring_equiv hM φ k hφ σ hσ m n.1]
  ring

private theorem summability_implies_galois_compatibility (hM : 0 < M)
    (h : summability_and_hassum_property g M) : galois_compatibility_property g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (twisted_polynomial_map_gaussian_theta_transformations σ (twisting_factor M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [twisted_polynomial_evaluation_identity] at hs
  have hc : ∀ galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      polynomial_evaluation_via_tsum (twisted_polynomial_map_gaussian_theta_transformations σ (twisting_factor M k) (Q.map (φ : ℂ →+* ℂ))) galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 =
        φ (polynomial_evaluation_via_tsum Q galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2) := by
    intro galois_representation_structure_sigma_decomposition_and_lattice
    rw [twisted_polynomial_evaluation_expansion,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, polynomial_evaluation_via_tsum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, matrix_quadratic_form_transform_under_ring_equiv hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem galois_compatibility_property_unconditional (g M : ℕ) (hM : 0 < M) :
    galois_compatibility_property g M hM :=
  summability_implies_galois_compatibility hM theta_main_result

end bounded_height_framework_2.gaussian_theta_transformations
