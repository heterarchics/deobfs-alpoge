module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private def equiv_bool_sum_reassoc (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) :
    indexed_sigma_type m ≃ indexed_sigma_type (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem equiv_map_preserves_first_component (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (s : indexed_sigma_type m) :
    sigma_fst_extract (equiv_bool_sum_reassoc σ m s) = σ (sigma_fst_extract s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem equiv_map_preserves_right_flag (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (s : indexed_sigma_type m) :
    (equiv_bool_sum_reassoc σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem weight_sum_invariant_under_equiv (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ)
    (n : indexed_sigma_type m → Fin g → ℤ) (s : indexed_sigma_type m) :
    rational_vector_from_integer (n ∘ (equiv_bool_sum_reassoc σ m).symm) (equiv_bool_sum_reassoc σ m s) = rational_vector_from_integer n s := by
  funext j
  simp [rational_vector_from_integer, equiv_map_preserves_first_component, hσ]

private theorem invariant_under_equiv_gaussian_theta_transformations_2 (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ)
    (n : indexed_sigma_type m → Fin g → ℤ) :
    outer_product_matrix_gaussian_theta_transformations (n ∘ (equiv_bool_sum_reassoc σ m).symm) = outer_product_matrix_gaussian_theta_transformations n := by
  unfold outer_product_matrix_gaussian_theta_transformations
  exact (Fintype.sum_equiv (equiv_bool_sum_reassoc σ m) _ _ fun s => by
    rw [weight_sum_invariant_under_equiv σ hσ]).symm

private theorem invariant_under_equiv_gaussian_theta_transformations_3 (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ)
    (n : indexed_sigma_type m → Fin g → ℤ) :
    right_component_sum_gaussian_theta_transformations (n ∘ (equiv_bool_sum_reassoc σ m).symm) = right_component_sum_gaussian_theta_transformations n := by
  unfold right_component_sum_gaussian_theta_transformations
  exact (Fintype.sum_equiv (equiv_bool_sum_reassoc σ m) _ _ fun s => by
    rw [weight_sum_invariant_under_equiv σ hσ, equiv_map_preserves_right_flag]).symm

private theorem as_power_formula (hM : 0 < M)
    {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ} (n : indexed_sigma_type m → Fin g → ℤ) :
    complex_exponential_phase n = root_of_unity_gaussian_theta_transformations M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((sigma_fst_extract s).1 j : ℕ) : ℤ)) * (((sigma_fst_extract s).2 j : ℕ) : ℤ)) := by
  have omega1_relation : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [complex_exponential_phase, root_of_unity_gaussian_theta_transformations, ← Complex.exp_int_mul]
  congr 1
  simp only [rational_vector_from_integer, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem ring_equiv_maps_root_to_exp (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k) (t : ℤ) :
    φ (root_of_unity_gaussian_theta_transformations M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, root_of_unity_gaussian_theta_transformations, Complex.exp_int_mul]

private theorem complex_linear_identity_gaussian_theta_transformations (M k a b r d : ℕ) (t : ℤ) (omega1_relation : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem ring_equiv_image_of (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k)
    {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ} (n : indexed_sigma_type m → Fin g → ℤ) :
    φ (complex_exponential_phase n) = (∏ s : indexed_sigma_type m, twisting_factor M k (sigma_fst_extract s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, rational_vector_from_integer n s j *
        ((k * ((sigma_fst_extract s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have omega1_relation : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [as_power_formula hM, ring_equiv_maps_root_to_exp φ k hφ]
  simp only [twisting_factor, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((sigma_fst_extract s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [rational_vector_from_integer, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact complex_linear_identity_gaussian_theta_transformations M k _ _ _ _ _ omega1_relation (Nat.mod_add_div _ _)

private theorem finpow_prod_over_support_eq_multiset_prod (k : ℕ)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (twisting_factor M k) (twisting_factor M k) x ^ m x =
      ∏ s : indexed_sigma_type m, twisting_factor M k (sigma_fst_extract s) := by
  rw [Fintype.prod_sigma]
  simp only [sigma_fst_extract, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem main_theorem_gaussian_theta_transformations_3 (g M : ℕ) (hM : 0 < M) : galois_action_on_evaluation g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := equiv_bool_sum_reassoc σ m
  let E : (indexed_sigma_type m → Fin g → ℤ) ≃
      (indexed_sigma_type (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have h_finite_set : Finite {n : indexed_sigma_type m → Fin g → ℤ //
      outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : indexed_sigma_type m → Fin g → ℤ //
      outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v}
  have hcoeff : theta_series_at_point (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : indexed_sigma_type m → Fin g → ℤ // outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v},
        complex_exponential_phase (E n.1) := by
    have key : ∀ n, (outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v) ↔
        (outer_product_matrix_gaussian_theta_transformations (E n) = A ∧ right_component_sum_gaussian_theta_transformations (E n) = v) := fun n => by
      rw [hE, invariant_under_equiv_gaussian_theta_transformations_2 σ hσ1, invariant_under_equiv_gaussian_theta_transformations_3 σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : indexed_sigma_type
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // outer_product_matrix_gaussian_theta_transformations n' = A ∧
        right_component_sum_gaussian_theta_transformations n' = v} => complex_exponential_phase n'.1).symm
  rw [hcoeff, theta_series_at_point, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    finpow_prod_over_support_eq_multiset_prod]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ring_equiv_image_of hM φ k hφ, hE, complex_exponential_phase]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, weight_sum_invariant_under_equiv σ hσ1, equiv_map_preserves_first_component, hσ, cone_element_scalar_mult]

end bounded_height_framework_2.gaussian_theta_transformations
