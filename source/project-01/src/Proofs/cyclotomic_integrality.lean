module
public import Proofs.weighted_generator_adjoin

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

def monomial_product_gaussian_theta_transformations {η : Type} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def polynomial_from_integer_function {η : Type} (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * monomial_product_gaussian_theta_transformations σ

namespace structure_weighted_generators

variable (P : structure_weighted_generators g M)

private theorem card_eq_four_pow_g : Fintype.card (derivation_rank_kernel_structure g 2) = 4 ^ g := by
  simp only [derivation_rank_kernel_structure, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem eval_satisfies_relation (i : P.witt_eval2_map_commute) : is_d_integral_element (P.action_2 i) (P.eval_map_cyclotomic_quotient_ring_construction i) := by
  rcases i with a | y
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_generator M a)
  · exact P.wt_d_integral y

private theorem element_in_ring (a : derivation_rank_kernel_structure g M) : embed_into_ring_of_integers M a ∈ cyclotomic_subalgebra_image g M :=
  Subalgebra.mem_map.2 ⟨theta_series_with_characteristic M a, eisenstein_series_in_lattice M a, rfl⟩

private theorem component_in_set (i : P.witt_eval2_map_commute) : P.eval_map_cyclotomic_quotient_ring_construction i ∈ cyclotomic_subfield_closure g M := by
  rcases i with a | y
  · exact subalgebra_subset_subfield g M (element_in_ring a)
  · exact P.gen_in_closure y

private theorem component_is_integral (i : P.witt_eval2_map_commute) : IsIntegral (cyclotomic_subalgebra_image g M) (P.eval_map_cyclotomic_quotient_ring_construction i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨embed_into_ring_of_integers M a, element_in_ring a⟩ : cyclotomic_subalgebra_image g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (derivation_rank_kernel_structure g M) ℤ →+* cyclotomic_subalgebra_image g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨embed_into_ring_of_integers M a, element_in_ring a⟩
    have hφ : (algebraMap (cyclotomic_subalgebra_image g M) (fraction_ring_of_integral_domain g)).comp φ =
        eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem clear_denominators_cyclotomic_quotient_ring_construction (Q : MvPolynomial P.witt_eval2_map_commute ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.witt_eval2_map_commute ℤ), 0 < n ∧ aeval P.eval_map_cyclotomic_quotient_ring_construction G = n * aeval P.eval_map_cyclotomic_quotient_ring_construction Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (fraction_ring_of_integral_domain g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem polynomial_weighted_homogeneous (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) :
    (polynomial_from_integer_function (η := P.η) n).IsWeightedHomogeneous P.action_2 (4 ^ g) := by
  unfold polynomial_from_integer_function
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.action_2) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.witt_eval2_map_commute ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.action_2 (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, card_eq_four_pow_g, smul_eq_mul, mul_one] at h
  exact h

theorem aeval_monomial_product (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) :
    aeval P.eval_map_cyclotomic_quotient_ring_construction (monomial_product_gaussian_theta_transformations (η := P.η) σ) =
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1 := by
  simp [monomial_product_gaussian_theta_transformations, product_over_parity_maps, eval_map_cyclotomic_quotient_ring_construction, embed_into_ring_of_integers, map_prod]

theorem aeval_polynomial_sum (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) :
    aeval P.eval_map_cyclotomic_quotient_ring_construction (polynomial_from_integer_function (η := P.η) n) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n) := by
  simp only [polynomial_from_integer_function, weighted_sum_element_gaussian_theta_transformations, map_sum, map_mul, aeval_monomial_product, eq_intCast, map_intCast]

theorem weighted_component_preserves_ideal {G : MvPolynomial P.witt_eval2_map_commute ℤ} (hG : G ∈ P.invariant_subspace_under_lie_action) (m : ℕ) :
    weightedHomogeneousComponent P.action_2 m G ∈ P.invariant_subspace_under_lie_action := by
  exact RingHom.mem_ker.2 (weighted_homogeneous_component_eval_zero P.eval_satisfies_relation (RingHom.mem_ker.1 hG) m)

theorem homogeneous_eval_divisibility {G : MvPolynomial P.witt_eval2_map_commute ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.action_2 d) : is_d_integral_element d (aeval P.eval_map_cyclotomic_quotient_ring_construction G) := by
  exact _root_.bounded_height_framework_2.gaussian_theta_transformations.homogeneous_eval_divisibility P.eval_satisfies_relation hG

theorem aeval_surjective {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.witt_eval2_map_commute ℤ), 0 < n ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction G = n * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F := by
  have hmem : algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F ∈ P.ring :=
    P.adjoin_bound (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.clear_denominators_cyclotomic_quotient_ring_construction Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem exists_weighted_homogeneous_polynomial_multiple {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M) {d : ℕ}
    (hd : is_polynomial_of_degree d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.witt_eval2_map_commute ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.action_2 d ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction G = n * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F := by
  obtain ⟨n, G, hn, e⟩ := P.aeval_surjective hF
  refine ⟨n, weightedHomogeneousComponent P.action_2 d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F
  let s := insert d (Finset.range (weightedTotalDegree P.action_2 G + 1))
  let x : ℕ → fraction_ring_of_integral_domain g := fun m => aeval P.eval_map_cyclotomic_quotient_ring_construction (weightedHomogeneousComponent P.action_2 m G) +
    if m = d then ((-1 : ℤ) : fraction_ring_of_integral_domain g) * (((n : ℤ) : fraction_ring_of_integral_domain g) * y) else 0
  have hx : ∀ m ∈ s, is_d_integral_element m (x m) := by
    intro m _
    have hc := P.homogeneous_eval_divisibility
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.action_2) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((algebra_map_preserves_degree_gaussian_theta_transformations hd).degree_pred_scalar_mul n).degree_pred_scalar_mul (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.action_2 m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.action_2 m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := is_d_integral_element.degree_independent_sum_zero hx house_zero_eq_zero_house_function_and_theta_polynomials d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem aeval_in_ring (G : MvPolynomial P.witt_eval2_map_commute ℤ) : aeval P.eval_map_cyclotomic_quotient_ring_construction G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem aeval_in_set_and_integral (G : MvPolynomial P.witt_eval2_map_commute ℤ) :
    aeval P.eval_map_cyclotomic_quotient_ring_construction G ∈ cyclotomic_subfield_closure g M ∧ IsIntegral (cyclotomic_subalgebra_image g M) (aeval P.eval_map_cyclotomic_quotient_ring_construction G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.component_in_set i)
  · suffices h : aeval P.eval_map_cyclotomic_quotient_ring_construction G ∈ integralClosure (cyclotomic_subalgebra_image g M) (fraction_ring_of_integral_domain g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.component_is_integral i)

end structure_weighted_generators

end bounded_height_framework_2.gaussian_theta_transformations
