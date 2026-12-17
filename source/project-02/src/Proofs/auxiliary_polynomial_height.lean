import Proofs.house_sum_coefficient_bound
import Proofs.charpoly_mul_matrix
import Proofs.weighted_degree_bound
import Proofs.house_gauss_norm_bounds
import Proofs.charpoly_coeff_integrality
import Proofs.poly_coeff_house_bound
import Proofs.polynomial_homogenization_3
import Proofs.root_height_house_bounds

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private def charpoly_coefficient_map {δ : ℕ} {Λ : ℝ} (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (A : (𝓞 K)[X][X]) (n j : ℕ) : K[X] :=
  ((charpoly_of_mul_matrix M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def auxiliary_polynomial_for_height_bound {δ : ℕ} {Λ : ℝ} (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (A : (𝓞 K)[X][X]) (m n : ℕ) : (analytic_growth_bounds K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (degree_shift_sum (2 * δ * m * (M.g.natDegree - j)) (charpoly_coefficient_map M A n j))

section finsupp_weight_filtration
variable {δ m n : ℕ} {Λ L : ℝ} (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (A : (𝓞 K)[X][X])

private theorem auxiliary_polynomial_coefficient_formula (i : ℕ) :
    (auxiliary_polynomial_for_height_bound M A m n).coeff i = if i ≤ M.g.natDegree then
      degree_shift_sum (2 * δ * m * (M.g.natDegree - i)) (charpoly_coefficient_map M A n i) else 0 := by
  simp [auxiliary_polynomial_for_height_bound, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem top_coefficient_is_one : charpoly_coefficient_map M A n M.g.natDegree = 1 := by
  have h := (charpoly_of_mul_matrix_monic M.g A M.monic).coeff_natDegree
  rw [charpoly_of_mul_matrix_degree] at h
  simp [charpoly_coefficient_map, h]

private theorem degree_bound_of_scaled_coefficient (hA : field_extension_data A m L) (j : ℕ) :
    (charpoly_coefficient_map M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (bezout_coeff_degree_bound M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private theorem degree_bound_simplified (j : ℕ) : (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private theorem auxiliary_polynomial_height_bound_height_bound_transcendence (hA : field_extension_data A m L) : quotient_etale_pderiv_vanishing (2 * δ * m) M.g.natDegree (auxiliary_polynomial_for_height_bound M A m n) := by
  have pow_le_house_pow : (auxiliary_polynomial_for_height_bound M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [auxiliary_polynomial_coefficient_formula, top_coefficient_is_one, degree_shift_sum, h1]
  have hle : (auxiliary_polynomial_for_height_bound M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [auxiliary_polynomial_coefficient_formula, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle pow_le_house_pow,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [pow_le_house_pow]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [auxiliary_polynomial_coefficient_formula, hi, ↓reduceIte]
  refine homogenization_is_homogeneous_height_bound_transcendence ((degree_bound_of_scaled_coefficient M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private theorem auxiliary_polynomial_vanishes_at_point {F : Type} [Field F] (φ : K →+* F) (t y : F) (hy : gen_element_of_index_schanuel_main_existence φ t y M.g = 0)
    (hd : gen_element_of_index_schanuel_main_existence φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((charpoly_of_mul_matrix M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (auxiliary_polynomial_for_height_bound M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (gen_element_of_index_schanuel_main_existence φ t y A / gen_element_of_index_schanuel_main_existence φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have h_mv_poly_ring_hom : gen_element_of_index_schanuel_main_existence φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [gen_element_of_index_schanuel_main_existence, eval₂_map]
  have hc : ∀ j, ((charpoly_of_mul_matrix M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      gen_element_of_index_schanuel_main_existence φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (charpoly_coefficient_map M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul, eval₂_pow,
      ← h_mv_poly_ring_hom]
    rfl
  have hch := charpoly_eval_compatibility M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, charpoly_of_mul_matrix_degree] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [auxiliary_polynomial_for_height_bound, eval₂_finsetSum]
  simp only [eval₂_monomial, eval_homogenization_equals_eval]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_power_eq_3 : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : gen_element_of_index_schanuel_main_existence φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      gen_element_of_index_schanuel_main_existence φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (gen_element_of_index_schanuel_main_existence φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h_power_eq_3]
  rw [hsplit, div_pow]
  field_simp
  rfl


private theorem arithmetic_inequality_for_exponent {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have h_q_plus_one_bound : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
  have h1 : 2 * P ≤ X ^ 3 := by
    have e : X ^ 3 - 2 * P = m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by rw [hX, hP]; ring
    have : 0 ≤ m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by positivity
    linarith
  have h2 : 2 * Q ≤ X ^ 2 := by
    have e : X ^ 2 - 2 * Q = m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by rw [hX, hQ]; ring
    have : 0 ≤ m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by positivity
    linarith
  have h3 : 2 * δ ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have e : 2 * X ^ 3 - (2 * δ ^ 3 + 1) = 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 +
        24 * m * δ + 12 * δ ^ 2 + 24 * m + 24 * δ + 15 := by rw [hX]; ring
    have : 0 ≤ 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 + 24 * m * δ + 12 * δ ^ 2 + 24 * m +
        24 * δ + 15 := by positivity
    linarith
  have h_delta_bound_12 : δ + 1 ≤ X := by rw [hX]; linarith
  have h_x_cubed_le : 0 ≤ X ^ 3 := by positivity
  have four_a_sq_bound : 4 ≤ X ^ 2 := by nlinarith
  have h_iterated_bound_9 : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have h_iterate_le_5 : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := by gcongr
      _ = X ^ 7 := by ring
  have hP2 : 4 * P ^ 2 ≤ X ^ 6 := by nlinarith
  have hU : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 ≤ X ^ 7 * S := by
    have a : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) ≤ Q * (X ^ 5 * S + 2 * X ^ 3) := by gcongr
    have b : 2 * (Q * (X ^ 5 * S + 2 * X ^ 3)) ≤ X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) := by
      rw [← mul_assoc]; gcongr
    have c : X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) = X ^ 7 * S + 2 * X ^ 5 := by ring
    have d : X ^ 7 ≤ X ^ 7 * S := le_mul_of_one_le_right (by positivity) hS
    nlinarith
  have h_bound_49 : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private theorem height_bound_for_monic_factorization (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (A : (𝓞 K)[X][X]) (hA : field_extension_data A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((charpoly_of_mul_matrix M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    polynomial_in_X_height (auxiliary_polynomial_for_height_bound M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have h_delta_bound_8 : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have h_deg_le_s := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at h_deg_le_s
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (h_deg_le_s.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 := one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have nonneg_l : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have log_height_bound : ∀ j k, diophantine_approximation_height_bounds.ht ((charpoly_coefficient_map M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
        (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (quotient_coeff_height_bound (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => log_house_coeff_le_bound M A hA j k) (fun k => (h_deg_le_s.2 k).trans hℓ) k).trans ?_
    have hp : (((charpoly_of_mul_matrix M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (bezout_coeff_degree_bound M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j).trans
        (degree_bound_simplified M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) h_delta_bound_8)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast h_deg_le_s.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have ring_equiv_mul_div_identity : Real.log ((((charpoly_of_mul_matrix M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((charpoly_of_mul_matrix M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have log_nonneg_7 : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) := Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have h_log_pos_5 : 0 ≤ Real.log ((((charpoly_of_mul_matrix M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg (by linarith [(((charpoly_of_mul_matrix M.g A M.monic).coeff j).natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
      (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := auxiliary_polynomial_height_bound_height_bound_transcendence (n := n) M A hA
  have hsub : (auxiliary_polynomial_for_height_bound M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : polynomial_in_X_height (auxiliary_polynomial_for_height_bound M A m n) = ∑ j ∈ Finset.range (M.g.natDegree + 1),
      ∑ k ∈ (charpoly_coefficient_map M A n j).support, diophantine_approximation_height_bounds.ht ((charpoly_coefficient_map M A n j).coeff k) := by
    rw [polynomial_in_X_height, Finset.sum_subset hsub fun j _ hj => by rw [notMem_support_iff.mp hj]; simp [height_of_mv_polynomial]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [auxiliary_polynomial_coefficient_formula, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte, height_of_homogenization]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ => (Finset.sum_le_card_nsmul _ _ _ fun k _ => log_height_bound j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((charpoly_coefficient_map M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by simpa using (degree_bound_of_scaled_coefficient M A hA j).trans (degree_bound_simplified M j))
        gcongr
    _ = (M.g.natDegree + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ (δ + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        gcongr
    _ ≤ _ := arithmetic_inequality_for_exponent (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end finsupp_weight_filtration

theorem main_result_37 : auxiliary_polynomial_construction_height_bound_transcendence := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => divisibility_of_charpoly_coeff_map M i C y A n hgen hint j
  have hd : gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have kernel_nonzero : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, kernel_nonzero, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [gen_element_of_index_schanuel_main_existence] using h
  refine ⟨auxiliary_polynomial_for_height_bound M A m n, hgen.2.2 ▸ auxiliary_polynomial_height_bound_height_bound_transcendence M A hA, height_bound_for_monic_factorization M A hA hnm hdvd,
    auxiliary_polynomial_vanishes_at_point M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : gen_element_of_index_schanuel_main_existence (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have h_deg_le_s := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at h_deg_le_s
    refine house_bound_from_coeff_log M.ne_zero h_deg_le_s.2 ?_
    simpa [gen_element_of_index_schanuel_main_existence, eval_map] using hz
  · exact Or.inr ⟨_, auxiliary_polynomial_vanishes_at_point M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end bounded_height_framework.height_bound_transcendence
