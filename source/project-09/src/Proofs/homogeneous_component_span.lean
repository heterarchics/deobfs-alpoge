import Proofs.adjugate_height_bound_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

open MvPolynomial

namespace homogeneous_span_prop

theorem homogeneous_component_mul_homogeneous_component_properties_2 {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {m E : ℕ}
    (hf : f.IsHomogeneous m) (tau_eval_bound : m ≤ E) (h : MvPolynomial σ R) :
    homogeneousComponent E (h * f) = homogeneousComponent (E - m) h * f := by
  have key : ∀ j, homogeneousComponent E (homogeneousComponent j h * f) =
      if j = E - m then homogeneousComponent j h * f else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j h).mul hf))]
    split_ifs <;> first | rfl | omega
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, map_sum]
  simp_rw [key, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at hmem
    omega

theorem homogeneous_component_support_in_antidiagonal {R : Type*} [CommSemiring R] {q D : ℕ} {h : MvPolynomial (Fin q) R}
    {μ : Fin q →₀ ℕ} (hμ : μ ∈ (homogeneousComponent D h).support) : μ ∈ antidiagonal_finsupp q D := by
  rw [mem_support_iff, coeff_homogeneousComponent] at hμ
  have total_coeff_degree : μ.degree = D := by
    by_contra kernel_nonzero
    simp [kernel_nonzero] at hμ
  simp only [antidiagonal_finsupp, Finset.mem_map, Equiv.coe_toEmbedding, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨μ, by rw [← Finsupp.degree_eq_sum]; exact total_coeff_degree, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem homogeneous_component_in_span {F ι : Type*} [Field F] {q : ℕ} (D : ℕ) (f : ι → MvPolynomial (Fin q) F)
    (h : MvPolynomial (Fin q) F) (a : ι) :
    homogeneousComponent D h * f a ∈
      Submodule.span F (Set.range fun p : antidiagonal_finsupp q D × ι => monomial p.1.1 1 * f p.2) := by
  rw [as_sum (homogeneousComponent D h), Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have aeval_scaling_homogeneous_norm_and_integral_dependence : monomial μ ((homogeneousComponent D h).coeff μ) * f a =
      (homogeneousComponent D h).coeff μ • (monomial μ 1 * f a) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨μ, homogeneous_component_support_in_antidiagonal hμ⟩, a), rfl⟩)

theorem m_le_degree_bound_explicit {q : ℕ} (m : ℕ) (hq : 0 < q) : m ≤ power_tower_base q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  unfold power_tower_base
  omega

end homogeneous_span_prop

open homogeneous_span_prop in
theorem main_result_homogeneous_span : homogeneous_span_prop := by
  intro hN q m ι F _ _ _ f hq hf house_zero_eq_zero_house_function_and_theta_polynomials g hg
  have : Infinite F := CharZero.infinite F
  obtain ⟨h, hsum⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN q m ι F f hf house_zero_eq_zero_house_function_and_theta_polynomials g hg)
  have h_witt_in_filter : g = homogeneousComponent (power_tower_base q m) g := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hg)]
    simp
  rw [h_witt_in_filter, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [homogeneous_component_mul_homogeneous_component_properties_2 (hf a) (m_le_degree_bound_explicit m hq)]
  exact homogeneous_component_in_span _ f (h a) a

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
