module
public import Proofs.nonarchimedean_height_estimates_2
import Proofs.mv_poly_coeff_bounds_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds Finset

namespace nonarchimedean_height_estimates
variable {F : Type} [Field F]
lemma probabilistic_bound_universal_sigma (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) {G G' : ℕ → ℕ} (h_inj_result : Lift G G') (g k c : ℕ) (hc : c ≤ g) :
    let k' := 2 ^ c * (k + 1) - 1
    let D₀ := G (g + k')
    let D₁ := G (g + D₀)
    let g'' := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
      D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)
    let s_eq_lam := G g''
    2 ^ s_eq_lam * (4 * D₁).factorial ^ s_eq_lam ≤ 2 ^ G' (g + k) ∧
      (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) ∧
      gen_bound_four_g_plus_one_pow_four^[4] (G g + 1) * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) ∧
      G (g + D₁) + 2 * g + 1 ≤ G' (g + k) ∧
      D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) ∧
      G g ≤ G' g := by
  intro k' D₀ D₁ g'' s_eq_lam
  obtain ⟨hlt, -, -, hmono, reduce_polynomial_identity_to_S, h_sub_ne_zero, -⟩ := h_alg_indep_basis G h_inj_result.1
  set b := g + k
  have up : ∀ {x i j}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b := fun hx hy => (reduce_polynomial_identity_to_S _ b _ _ hx hy).1
  have mul' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x * y ≤ G^[i + 1] b := fun hx hy => (reduce_polynomial_identity_to_S _ b _ _ hx hy).2.1
  have pow' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x ^ y ≤ G^[i + 1] b :=
    fun hx hy => (reduce_polynomial_identity_to_S _ b _ _ hx hy).2.2.1
  have exists_equiv_pair_condition : ∀ {x i}, x ≤ G^[i] b → 2 ^ x ≤ G^[i + 1] b := fun hx => (reduce_polynomial_identity_to_S _ b _ _ hx hx).2.2.2.1
  have factorial_iterated_bound : ∀ {x i}, x ≤ G^[i] b → x.factorial ≤ G^[i + 1] b := fun hx => (reduce_polynomial_identity_to_S _ b _ _ hx hx).2.2.2.2.1
  have app' : ∀ {x i}, x ≤ G^[i] b → G x ≤ G^[i + 1] b := fun hx => (reduce_polynomial_identity_to_S _ b _ _ hx hx).2.2.2.2.2
  have hG' : ∀ i ≤ 99, ∀ x ≤ G^[i] b, x ≤ G' b := fun i hi x hx => (up hx hi).trans (h_inj_result.2 b)
  have hg : g ≤ G^[0] b := by simp [b]
  have h_j_bound_2 : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_sub_ne_zero b)
  have hg3 : g ≤ G^[3] b := up hg (by norm_num)
  have hc0 : c ≤ G^[0] b := hc.trans hg
  have from_membership : k + 1 ≤ G^[1] b := by simp only [Function.iterate_one]; have := hlt b; omega
  have hk' : k' ≤ G^[2] b := (Nat.sub_le _ _).trans (mul' (exists_equiv_pair_condition hc0) from_membership)
  have h_linear_bound : g + k' ≤ G^[3] b := add' (up hg (by norm_num)) hk'
  have h_eventually_2 : D₀ ≤ G^[4] b := app' h_linear_bound
  have h_degree_bound_10 : g + D₀ ≤ G^[5] b := add' (up hg (by norm_num)) h_eventually_2
  have obtain_extra : D₁ ≤ G^[6] b := app' h_degree_bound_10
  have h_dual_pair : ∀ n ≤ 10 ^ 9, n ≤ G^[6] b := fun n hn => up (h_j_bound_2 n hn) (by norm_num)
  have h_exponent_ge_six : g ≤ G^[6] b := up hg (by norm_num)
  have hL : 4 * D₁ ≤ G^[7] b := mul' (h_dual_pair 4 (by norm_num)) obtain_extra
  have hL2 : 4 * D₁ + 2 ≤ G^[8] b := add' hL (up (h_dual_pair 2 (by norm_num)) (by norm_num))
  have complexification_tensor_lift : 4 * D₁ + 1 ≤ G^[8] b := add' hL (up (h_dual_pair 1 (by norm_num)) (by norm_num))
  have spectral_diophantine_witness : (4 * D₁).factorial ≤ G^[8] b := factorial_iterated_bound hL
  have h_factorial_le_iterate : D₁.factorial ≤ G^[7] b := factorial_iterated_bound obtain_extra
  have h_factorial_sq_bound : D₁.factorial ^ 2 ≤ G^[8] b := pow' h_factorial_le_iterate (up (h_dual_pair 2 (by norm_num)) (by norm_num))
  have h_shifted_bound : G (g + D₁) ≤ G^[8] b := app' (add' h_exponent_ge_six obtain_extra)
  have d1_sq_le_iterate : D₁ ^ 2 ≤ G^[7] b := pow' obtain_extra (h_dual_pair 2 (by norm_num))
  have h_bound_51 : D₁ ^ 2 + 1 ≤ G^[8] b := add' d1_sq_le_iterate (up (h_dual_pair 1 (by norm_num)) (by norm_num))
  have stalk_ideal_le : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ G^[11] b :=
    mul' (up h_factorial_sq_bound (by norm_num)) (add' (up h_shifted_bound (by norm_num)) (mul' h_bound_51 (up hg (by norm_num))))
  have hcard : (g + 1) * (D₁ + 1) ≤ G^[8] b :=
    mul' (add' h_exponent_ge_six (h_dual_pair 1 (by norm_num))) (add' obtain_extra (h_dual_pair 1 (by norm_num)))
  have h2g : 2 * g ≤ G^[4] b := mul' (h_j_bound_2 2 (by norm_num)) hg3
  have h_in_radical : g'' ≤ G^[14] b :=
    add' (add' (add' (up h_factorial_sq_bound (by norm_num)) (up hcard (by norm_num))) (up h2g (by norm_num))) (up stalk_ideal_le (by norm_num))
  have h_mem_cast : s_eq_lam ≤ G^[15] b := app' h_in_radical
  have hN : 2 ^ s_eq_lam * (4 * D₁).factorial ^ s_eq_lam ≤ G^[17] b := mul' (up (exists_equiv_pair_condition h_mem_cast) le_rfl) (pow' (up spectral_diophantine_witness (by norm_num)) h_mem_cast)
  have h_thousand_le : G g ≤ G^[1] b := app' hg
  refine ⟨?_, hG' 13 (by norm_num) _ ?_, hG' 21 (by norm_num) _ ?_, hG' 10 (by norm_num) _ ?_,
    hG' 13 (by norm_num) _ ?_, ?_⟩
  · calc _ ≤ G^[17] b := hN
      _ ≤ 2 ^ G^[17] b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ G' b := Nat.pow_le_pow_right (by norm_num) (hG' 17 (by norm_num) _ le_rfl)
  · have h3g : 3 * g + 3 ≤ G^[5] b := add' (mul' (h_j_bound_2 3 (by norm_num)) hg3) (up (h_j_bound_2 3 (by norm_num)) (by norm_num))
    have hA : G g + 2 * g + 2 ≤ G^[6] b :=
      add' (add' (up h_thousand_le (by norm_num)) h2g) (up (h_j_bound_2 2 (by norm_num)) (by norm_num))
    have hB : (G g + 2 * g + 2) * (4 * D₁ + 2) ≤ G^[9] b := mul' (up hA (by norm_num)) hL2
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_bound_51 (up hg (by norm_num))
    have poly_ineq : g ^ 2 ≤ G^[4] b := pow' hg3 (h_j_bound_2 2 (by norm_num))
    exact add' (add' (mul' (up h3g (by norm_num)) (add' hB hC)) (up poly_ineq (by norm_num)))
      (up (h_j_bound_2 2 (by norm_num)) (by norm_num))
  · have hrs : ∀ {x i}, 3 ≤ i → x ≤ G^[i] b → gen_bound_four_g_plus_one_pow_four x ≤ G^[i + 3] b := by
      intro x i hi hx
      unfold gen_bound_four_g_plus_one_pow_four
      have h1 : x + 1 ≤ G^[i + 1] b := add' hx (up (h_j_bound_2 1 (by norm_num)) hi)
      have h4 : 4 * (x + 1) ≤ G^[i + 2] b := mul' (up (h_j_bound_2 4 (by norm_num)) (by omega)) h1
      exact pow' h4 (up (h_j_bound_2 4 (by norm_num)) (by omega))
    have hx0 : G g + 1 ≤ G^[4] b := add' (up h_thousand_le (by norm_num)) (h_j_bound_2 1 (by norm_num))
    have r1 : gen_bound_four_g_plus_one_pow_four (G g + 1) ≤ G^[7] b := hrs (by norm_num) hx0
    have r2 : gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (G g + 1)) ≤ G^[10] b := hrs (by norm_num) r1
    have real_inequality_convexity : gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (G g + 1))) ≤ G^[13] b := hrs (by norm_num) r2
    have zmod4_eval_ring_hom : gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (G g + 1)))) ≤ G^[16] b :=
      hrs (by norm_num) real_inequality_convexity
    have hR : gen_bound_four_g_plus_one_pow_four^[4] (G g + 1) ≤ G^[16] b := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      exact zmod4_eval_ring_hom
    have hE : G g + 4 * D₁ + 2 ≤ G^[16] b := up
      (add' (add' (up h_thousand_le (by norm_num)) (up hL (by norm_num))) (up (h_j_bound_2 2 (by norm_num)) (by norm_num)) :
        G g + 4 * D₁ + 2 ≤ G^[9] b) (by norm_num)
    have lattice_membership : 4 * D₁ + 1 ≤ G^[16] b := up complexification_tensor_lift (by norm_num)
    have hP1 : gen_bound_four_g_plus_one_pow_four^[4] (G g + 1) * (4 * D₁ + 1) ≤ G^[17] b := mul' hR lattice_membership
    exact up (mul' hP1 (up hE (by norm_num) : G g + 4 * D₁ + 2 ≤ G^[17] b)) (by norm_num)
  · exact add' (add' (up h_shifted_bound (by norm_num)) (up h2g (by norm_num))) (up (h_j_bound_2 1 (by norm_num)) (by norm_num))
  · have h_g_d_bound : g * D₁ ^ 2 ≤ G^[8] b := mul' (up hg (by norm_num)) d1_sq_le_iterate
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_bound_51 (up hg (by norm_num))
    have opaque_X_property_from_group_data : 1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g ≤ G^[10] b :=
      add' (add' (up (h_j_bound_2 1 (by norm_num)) (by norm_num)) h_g_d_bound) hC
    have hgg : g * (g + 1) ≤ G^[5] b := mul' (up hg3 (by norm_num)) (add' hg3 (h_j_bound_2 1 (by norm_num)))
    exact add' (add' (mul' (up h_factorial_sq_bound (by norm_num)) opaque_X_property_from_group_data) (up hgg (by norm_num)))
      (up (h_j_bound_2 2 (by norm_num)) (by norm_num))
  · have h1 : G g ≤ G^[99] g := by
      have := hmono 1 99 g g (by norm_num) le_rfl
      simpa using this
    exact h1.trans (h_inj_result.2 g)

lemma distinct_basis_coordinates_nonzero {k K ι : Type} [Field k] [Field K] [Algebra k K] (h_cast_nonneg : prolongation_matrix_nonsingular) (𝓑 : witt_polynomial_data k K)
    [DecidableEq ι] (P : derivation_extension_data 𝓑.D ι) {i l : ι} (zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l) : P.x i 𝓑.t - P.x l 𝓑.t ≠ 0 := by
  have hli : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s c h
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap k K).injective] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply 𝓑.transcendental
      have ht : 𝓑.t = algebraMap k K (-s / c) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap k K)).2 hc)]
        linear_combination h
      rw [ht]
      exact isAlgebraic_algebraMap _
  let e : Fin 2 ↪ ι := ⟨![i, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have det_bound_divisibility := h_cast_nonneg k K 𝓑.D ι (Fin 2) P e ![1, 𝓑.t] hli
  rw [Matrix.det_fin_two] at det_bound_divisibility
  change P.x i 1 * P.x l 𝓑.t - P.x i 𝓑.t * P.x l 1 ≠ 0 at det_bound_divisibility
  rw [map_one, map_one, one_mul, mul_one] at det_bound_divisibility
  intro h
  apply det_bound_divisibility
  linear_combination -h

lemma matrix_det_nonzero_nonarchimedean_height_estimates_2 {k K M : Type} [Field k] [Field K] [Algebra k K] (h_cast_nonneg : prolongation_matrix_nonsingular) (formally_smooth : basis_properties_conjecture)
    [CharZero k] (𝓑 : witt_polynomial_data k K) [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) :
    (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det ≠ 0 := by
  have h := h_cast_nonneg k K 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M) 𝓑.witt_polynomial_data_index_type P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s
    (formally_smooth k K 𝓑).1
  rw [← Matrix.det_transpose]
  exact h

lemma card_bound_g_D1 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}
    (fixed_point_automorphism : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (integer_matrix_norm_bound : valuation_data_diophantine_approximation_framework_2 fixed_point_automorphism.L F) (D₀ D₁ g : ℕ) (hg : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g) :
    (auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
  classical
  unfold auxiliary_polynomial_finset
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Field F] in
lemma homogeneous_poly_support_bound {R A : Type} [CommSemiring R] [Fintype A] {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) : H.support.card ≤ (d + 1) ^ Fintype.card A := by
  classical
  have hle : ∀ β ∈ H.support, ∀ a, β a ≤ d := by
    intro β hβ a
    have total_coeff_degree : ∑ i ∈ β.support, β i = d := by
      have := hH (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases ha : a ∈ β.support
    · rw [← total_coeff_degree]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
    · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
  let f : (A →₀ ℕ) → A → Fin (d + 1) := fun β a => ⟨min (β a) d, by omega⟩
  have hinj : Set.InjOn f H.support := by
    intro β hβ β' hβ' he
    ext a
    have := congr_arg (fun g => (g a : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ a), min_eq_left (hle β' hβ' a)] at this
  calc H.support.card ≤ (Finset.univ : Finset (A → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card A := by simp

lemma height_bound_aeval_power (h_l1_norm_height_2 : polynomial_l1_norm_height) {K L A τ : Type} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Fintype A] (x : K →ₐ[F] L) (s : A → K) (partial_sum_of_derivative_norms : MvPolynomial A F) {d : ℕ} (hH : partial_sum_of_derivative_norms.IsHomogeneous d)
    (W : τ → L) (embedding_ring_hom : A → τ) (ring_hom_injective_via_comp : (A →₀ ℕ) → τ) (hs : ∀ a, W (embedding_ring_hom a) = x (s a))
    (hc : ∀ β ∈ partial_sum_of_derivative_norms.support, W (ring_hom_injective_via_comp β) = x (algebraMap F K (partial_sum_of_derivative_norms.coeff β))) (p : ℕ) :
    bounded_rational_expression (p * (1 + Fintype.card A * d + (d + 1) ^ Fintype.card A)) W (x (MvPolynomial.aeval s partial_sum_of_derivative_norms) ^ p) := by
  classical
  set g₀ := 1 + Fintype.card A * d + (d + 1) ^ Fintype.card A
  let term : (A →₀ ℕ) → MvPolynomial τ ℤ := fun β =>
    MvPolynomial.X (ring_hom_injective_via_comp β) * ∏ a ∈ β.support, MvPolynomial.X (embedding_ring_hom a) ^ β a
  let P0 : MvPolynomial τ ℤ := ∑ β ∈ partial_sum_of_derivative_norms.support, term β
  have hmono : ∀ {g g' : ℕ} {Q : MvPolynomial τ ℤ}, g ≤ g' → main_estimates_and_descent g Q → main_estimates_and_descent g' Q :=
    fun hg hQ => (h_l1_norm_height_2 τ τ _ _ _ 0).1 hg hQ
  have hX : ∀ i, main_estimates_and_descent 1 (MvPolynomial.X i : MvPolynomial τ ℤ) := (h_l1_norm_height_2 τ τ 0 0 0 0).2.2.1
  have log_height_bound_2 : ∀ β ∈ partial_sum_of_derivative_norms.support, main_estimates_and_descent (1 + Fintype.card A * d) (term β) := by
    intro β hβ
    have h_le_min : ∀ a, β a ≤ d := by
      intro a
      have total_coeff_degree : ∑ i ∈ β.support, β i = d := by
        have := hH (MvPolynomial.mem_support_iff.1 hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      by_cases ha : a ∈ β.support
      · rw [← total_coeff_degree]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    have house_pow_le_pow_house : ∀ a ∈ β.support, main_estimates_and_descent d (MvPolynomial.X (embedding_ring_hom a) ^ β a : MvPolynomial τ ℤ) := by
      intro a _
      have := (h_l1_norm_height_2 τ τ 1 0 (MvPolynomial.X (embedding_ring_hom a)) 0).2.2.2.2.2.2.2.1 (hX _) (β a)
      exact hmono (by simpa using h_le_min a) this
    have H_product_rule := ((h_l1_norm_height_2 τ A d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 β.support
      (fun a => MvPolynomial.X (embedding_ring_hom a) ^ β a) house_pow_le_pow_house).2
    have hcard : β.support.card * d ≤ Fintype.card A * d := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    exact (h_l1_norm_height_2 τ τ 1 (Fintype.card A * d) (MvPolynomial.X (ring_hom_injective_via_comp β)) _).2.2.2.2.2.2.1 (hX _) (hmono hcard H_product_rule)
  have hP0 : main_estimates_and_descent g₀ P0 := by
    have h := ((h_l1_norm_height_2 τ (A →₀ ℕ) (1 + Fintype.card A * d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 partial_sum_of_derivative_norms.support term
      log_height_bound_2).1
    exact hmono (by have := homogeneous_poly_support_bound hH; omega) h
  refine ⟨P0 ^ p, 1, (h_l1_norm_height_2 τ τ g₀ 0 P0 0).2.2.2.2.2.2.2.1 hP0 p, ?_, by simp, ?_⟩
  · have := (h_l1_norm_height_2 τ τ (p * g₀) 0 0 0).2.2.2.1 1 (by
      have : 1 ≤ 2 ^ (p * g₀) := Nat.one_le_two_pow
      simpa using this)
    simpa using this
  · rw [map_one, one_mul, map_pow]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    simp only [P0, term, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hc β hβ]
    simp only [hs]


lemma valuation_aeval_preservation_heights_valuations_kahler (hV : ultrafilter_limit_field_axioms) {K : Type} [NumberField F] [Field K] [Algebra F K] (O : upper_range_set F K)
    {A : Type} (v : A → K) (boolean_component_weight : ∀ a, v a ∈ O.1) (H : MvPolynomial A F) :
    MvPolynomial.aeval v H ∈ O.1 ∧
      valuation_apply_x O (MvPolynomial.aeval v H) = MvPolynomial.aeval (fun a => valuation_apply_x O (v a)) H := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ⟨O.2.1 c, by simpa using hc c⟩
  | add p r hp hr =>
    have e := hφ (⟨_, hp.1⟩ + ⟨_, hr.1⟩)
    rw [map_add, hφ, hφ] at e
    refine ⟨by rw [map_add]; exact add_mem hp.1 hr.1, ?_⟩
    rw [map_add, map_add, ← hp.2, ← hr.2, e]; rfl
  | mul_X p a hp =>
    have e := hφ (⟨_, hp.1⟩ * ⟨_, boolean_component_weight a⟩)
    rw [map_mul, hφ, hφ] at e
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp.1 (boolean_component_weight a), ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2, e]; rfl

lemma val_preserves_nat_pow {L : Type} [Field L] (z : valuation_data_diophantine_approximation_framework_2 L F) {a : L} (ha : a ∈ z.A) (n : ℕ) :
    z.val (a ^ n) = z.val a ^ n := by
  have han : a ^ n ∈ z.A := z.A.pow_mem ha n
  simp only [valuation_data_diophantine_approximation_framework_2.val, ha, han, ↓reduceDIte]
  rw [← map_pow]; rfl

lemma homogeneous_univariate_decomposition {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    edge_point (fun _ : Unit => v) H = MvPolynomial.C (MvPolynomial.aeval v H) * MvPolynomial.X () ^ d := by
  unfold edge_point
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, MvPolynomial.algebraMap_eq,
    ← map_pow, ← map_prod]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  ring

lemma homogeneous_univariate_coeff_nonarchimedean_height_estimates_2 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    (edge_point (fun _ : Unit => v) H).coeff (Finsupp.single () d) = MvPolynomial.aeval v H := by
  rw [homogeneous_univariate_decomposition v hH, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp


lemma valuation_aeval_power_identity (hV : ultrafilter_limit_field_axioms) {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}
    {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} {M : Type} [DecidableEq M] {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)} {z : valuation_data_diophantine_approximation_framework_2 P.L F}
    {x : M → upper_range_set F K} (hz : derivation_valuation_ring P z (Sum.elim q x)) (i : M) (hs : ∀ a, 𝓑.s a ∈ (x i).1)
    (partial_sum_of_derivative_norms : MvPolynomial 𝓑.witt_polynomial_data_index_type F) (p : ℕ) :
    z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s partial_sum_of_derivative_norms) ^ p) =
      MvPolynomial.aeval (fun a => z.val (one_point_coords P (.inr i) a)) partial_sum_of_derivative_norms ^ p := by
  obtain ⟨hmem, complex_sign_to_zmod2⟩ := valuation_aeval_preservation_heights_valuations_kahler hV (x i) 𝓑.s hs partial_sum_of_derivative_norms
  have h1 := hz.mem (.inr i) _ hmem
  have boolean_component_weight : ∀ a, z.val (one_point_coords P (.inr i) a) = valuation_apply_x (x i) (𝓑.s a) := fun a => (hz.mem (.inr i) _ (hs a)).2
  rw [val_preserves_nat_pow z h1.1, h1.2]
  simp only [Sum.elim_inr] at complex_sign_to_zmod2 ⊢
  rw [complex_sign_to_zmod2]
  simp_rw [boolean_component_weight]

lemma nonarchimedean_valuation_bound_nonarchimedean_height_estimates_2 (hV : ultrafilter_limit_field_axioms) {K : Type} [NumberField F] [Field K] [Algebra F K]
    {𝓑 : witt_polynomial_data F K} {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} {M : Type} [DecidableEq M] {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)}
    {z : valuation_data_diophantine_approximation_framework_2 P.L F} {x : M → upper_range_set F K} (hz : derivation_valuation_ring P z (Sum.elim q x)) (i : M)
    (hs : ∀ a, 𝓑.s a ∈ (x i).1) (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {partial_sum_of_derivative_norms : MvPolynomial 𝓑.witt_polynomial_data_index_type F} {d : ℕ} (hH : partial_sum_of_derivative_norms.IsHomogeneous d) (hc : ∀ β, w (partial_sum_of_derivative_norms.coeff β) ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (boolean_component_weight : ∀ a, w (z.val (one_point_coords P (.inr i) a)) ≤ μ) (p : ℕ) :
    w (z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s partial_sum_of_derivative_norms) ^ p)) ≤ μ ^ (d * p) := by
  rw [valuation_aeval_power_identity hV hz i hs partial_sum_of_derivative_norms p, map_pow, pow_mul]
  exact pow_le_pow_left₀ (w.nonneg _) (nonarch_aeval_bound w hna hH hc hμ boolean_component_weight) p

lemma valuation_bound_homogeneous_power [CharZero F] {L : ℕ} {A : Type} (w : AbsoluteValue F ℝ) (S : subadditive_monotone_functional F Unit L)
    (μ ν θ : ℝ) (hS : ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ ^ α i) * ν ^ ρ)
    {partial_sum_of_derivative_norms : MvPolynomial A F} {d p : ℕ} (hH : partial_sum_of_derivative_norms.IsHomogeneous d) (v : A → F) {ρ : ℝ} {l : ℕ}
    (h_place_condition : ∀ β : Unit →₀ ℕ, (edge_point (fun _ : Unit => v) (partial_sum_of_derivative_norms ^ p)).coeff β ∈
      S.V (β.sum fun i k => k • Pi.single i 1) ρ l) :
    w (MvPolynomial.aeval v partial_sum_of_derivative_norms ^ p) ≤ θ ^ l * μ ^ (d * p) * ν ^ ρ := by
  have hHp : (partial_sum_of_derivative_norms ^ p).IsHomogeneous (d * p) := by
    simpa [mul_comm] using hH.pow p
  have h := (hS _ _ _ _).1 (h_place_condition (Finsupp.single () (d * p)))
  rw [homogeneous_univariate_coeff_nonarchimedean_height_estimates_2 v hHp, map_pow] at h
  have hw : ((Finsupp.single () (d * p)).sum fun i k => k • (Pi.single i 1 : Unit → ℤ)) =
      fun _ => ((d * p : ℕ) : ℤ) := by
    rw [Finsupp.sum_single_index (by simp)]; ext u; simp
  rw [hw] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton, zpow_natCast] using h

lemma ht_nonneg_iteration_height_bounds [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma ht_zero_heights_valuations_kahler_3 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

lemma height_bound_polynomial_aeval {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (p : F[X]) (hp : p.natDegree ≤ g) (hph : ∀ j, ht (p.coeff j) ≤ H) :
    homogeneous_eval_membership_relation F t y g H (Polynomial.aeval t p) := by
  refine ⟨Polynomial.C p, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hp
    · simp
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hph j
    · simpa [ht_zero_heights_valuations_kahler_3] using hH
  · rw [Polynomial.coeff_one]; split_ifs
    · simpa [ht, Height.logHeight₁_one] using hH
    · simpa [ht_zero_heights_valuations_kahler_3] using hH
  · simp

lemma height_bound_mul_power {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : homogeneous_eval_membership_relation F t y g H f) (j : ℕ) : homogeneous_eval_membership_relation F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := hf
  refine ⟨A * Polynomial.C (Polynomial.X ^ j), B, hB, ⟨?_, fun i => ?_⟩, h_l1_norm_height.trans (Nat.le_add_right _ _),
    fun i n => ?_, h_m_bound, ?_⟩
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (hA.1.trans (Nat.le_add_right _ _))
  · rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hA.2 i) (by simp))
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact h_remaining_5 i _
    · simpa [ht_zero_heights_valuations_kahler_3] using hH
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
    ring

lemma height_bound_integer_poly_aeval {τ L : Type} [CommRing L] [Nontrivial L] {g : ℕ} (w : τ → L)
    (Q : MvPolynomial τ ℤ) (hQ : main_estimates_and_descent g Q) : bounded_rational_expression g w (MvPolynomial.aeval w Q) := by
  refine ⟨Q, 1, hQ, ⟨by simp, ?_⟩, by simp, by simp⟩
  have h1 : (1 : MvPolynomial τ ℤ).support = {0} := by simp
  simp [h1, Nat.one_le_two_pow]

lemma val_map_det {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (z : valuation_data_diophantine_approximation_framework_2 L F) (algebraic_structure_data_centralizer_adjoin_approximation : Matrix ι ι L)
    (h : ∀ b c, algebraic_structure_data_centralizer_adjoin_approximation b c ∈ z.A) : algebraic_structure_data_centralizer_adjoin_approximation.det ∈ z.A ∧ z.val algebraic_structure_data_centralizer_adjoin_approximation.det = (algebraic_structure_data_centralizer_adjoin_approximation.map z.val).det := by
  set height_bound_with_degree_condition : Matrix ι ι z.A := fun b c => ⟨algebraic_structure_data_centralizer_adjoin_approximation b c, h b c⟩ with h_m_le_z
  have h1 : algebraic_structure_data_centralizer_adjoin_approximation = height_bound_with_degree_condition.map z.A.subtype := by ext b c; rfl
  have h2 : algebraic_structure_data_centralizer_adjoin_approximation.map z.val = height_bound_with_degree_condition.map z.φ := by
    ext b c
    simp only [Matrix.map_apply, valuation_data_diophantine_approximation_framework_2.val, h b c, ↓reduceDIte, h_m_le_z]
    rfl
  have det_bound_divisibility : algebraic_structure_data_centralizer_adjoin_approximation.det = z.A.subtype height_bound_with_degree_condition.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h1
  refine ⟨by rw [det_bound_divisibility]; exact (height_bound_with_degree_condition.det).2, ?_⟩
  rw [h2, ← (show z.φ height_bound_with_degree_condition.det = (height_bound_with_degree_condition.map z.φ).det from RingHom.map_det z.φ height_bound_with_degree_condition), det_bound_divisibility]
  have hm : z.A.subtype height_bound_with_degree_condition.det ∈ z.A := (height_bound_with_degree_condition.det).2
  simp only [valuation_data_diophantine_approximation_framework_2.val, hm, ↓reduceDIte]
  rfl

lemma val_subtraction {L : Type} [Field L] (z : valuation_data_diophantine_approximation_framework_2 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have hab : a - b ∈ z.A := z.A.sub_mem ha hb
  simp only [valuation_data_diophantine_approximation_framework_2.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_sub]; rfl

lemma ht_add_le_heights_valuations_kahler [NumberField F] (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have level_weight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [level_weight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma height_nat_cast_le_iteration_height_bounds [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  induction c with
  | zero => simp [ht, Height.logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
    have h := ht_add_le_heights_valuations_kahler (c : F) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma ht_neg_heights_valuations_kahler [NumberField F] (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

lemma sub_algebraMap_x {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : homogeneous_eval_membership_relation F t y 1 Hc (t - algebraMap F K c) := by
  have h_continuous_on : 0 ≤ Hc := (ht_nonneg_iteration_height_bounds c).trans hc
  have he : t - algebraMap F K c = Polynomial.aeval t (Polynomial.X - Polynomial.C c) := by simp
  rw [he]
  refine height_bound_polynomial_aeval t y h_continuous_on _ (Polynomial.natDegree_X_sub_C_le c) fun j => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · simpa [ht, Height.logHeight₁_one] using h_continuous_on
  · simpa [ht_neg_heights_valuations_kahler] using hc
  · simpa [ht_zero_heights_valuations_kahler_3] using h_continuous_on

lemma algebraMap_2 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : homogeneous_eval_membership_relation F t y 0 Hc (algebraMap F K c) := by
  have h_continuous_on : 0 ≤ Hc := (ht_nonneg_iteration_height_bounds c).trans hc
  have he : algebraMap F K c = Polynomial.aeval t (Polynomial.C c) := by simp
  rw [he]
  refine height_bound_polynomial_aeval t y h_continuous_on _ (by simp) fun j => ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa [ht_zero_heights_valuations_kahler_3] using h_continuous_on

lemma le_mul_one_add {a H c : ℝ} (ha : a ≤ H) (hH : 0 ≤ H) (hc : 1 ≤ c) : a ≤ c * (1 + H) := by
  nlinarith

lemma real_le_c_mul_one_add_H_alt {a H c : ℝ} (ha : a ≤ c) (h0 : 0 ≤ a) (hH : 0 ≤ H) : a ≤ c * (1 + H) := by
  nlinarith

lemma param_bound_inequality_nonarchimedean_height_estimates_2 {R m D₁ Gg G'' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm' : m + 1 ≤ 4 * D₁ + 1)
    (etale_lifting_3 : R * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'') :
    (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1)) ≤ G'' * (1 + H) := by
  have nonvanishing_log_representation : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have h_abs_m_eq : ((m : ℝ) + 1) ≤ 4 * D₁ + 1 := by exact_mod_cast hm'
  have g_double_upper_bound : (R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'' := by exact_mod_cast etale_lifting_3
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h_min_spec : (0 : ℝ) ≤ Gg := Nat.cast_nonneg _
  have hinner : 1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1) ≤ (Gg + 4 * D₁ + 2) * (1 + H) := by
    have : (m : ℝ) ≤ 4 * D₁ := by linarith
    nlinarith
  calc (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1))
      ≤ ((R : ℝ) * (4 * D₁ + 1)) * ((Gg + 4 * D₁ + 2) * (1 + H)) := by
        push_cast
        apply mul_le_mul (mul_le_mul_of_nonneg_left h_abs_m_eq r_nonneg) hinner
        · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1); positivity
        · positivity
    _ = ((R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2)) * (1 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right g_double_upper_bound (by linarith)

lemma monotone_degree_heights_valuations_kahler_3 {τ L : Type} [CommRing L] {g g' : ℕ} {W : τ → L} {u : L} (hu : bounded_rational_expression g W u)
    (hg : g ≤ g') : bounded_rational_expression g' W u := by
  obtain ⟨a, b, ha, hb, corollary_Q, he⟩ := hu
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, corollary_Q, he⟩

lemma val_div_evaluation {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}
    {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} {M : Type} [DecidableEq M] {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)} {z : valuation_data_diophantine_approximation_framework_2 P.L F}
    {x : M → upper_range_set F K} (hz : derivation_valuation_ring P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ (x i).1)
    (hDf : 𝓑.D f ∈ (x i).1) (kernel_nonzero : valuation_apply_x (x i) f ≠ 0) :
    z.val (P.pd (.inr i) (P.x (.inr i) f) / P.x (.inr i) f) = valuation_apply_x (x i) (𝓑.D f) / valuation_apply_x (x i) f := by
  have h1 := hz.mem (.inr i) f hf
  have h2 := hz.mem (.inr i) _ hDf
  simp only [Sum.elim_inr] at h1 h2
  simp only [P.pd_diagonal, ↓reduceIte]
  have hinv := hz.inv _ h1.1 (by rw [h1.2]; exact kernel_nonzero)
  have hmul : z.val (P.x (.inr i) (𝓑.D f) * (P.x (.inr i) f)⁻¹) =
      z.val (P.x (.inr i) (𝓑.D f)) * z.val (P.x (.inr i) f)⁻¹ := by
    have hab := z.A.mul_mem h2.1 hinv
    simp only [valuation_data_diophantine_approximation_framework_2.val, h2.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  have house_one_le_one_house_function_and_theta_polynomials : z.val (P.x (.inr i) f) * z.val (P.x (.inr i) f)⁻¹ = 1 := by
    have hab := z.A.mul_mem h1.1 hinv
    have hx0 : P.x (.inr i) f ≠ 0 := by
      intro h0; apply kernel_nonzero; rw [← h1.2, h0]; simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    have : z.val (P.x (.inr i) f * (P.x (.inr i) f)⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hx0]; simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, ↓reduceDIte]; exact map_one z.φ
    rw [← this]
    simp only [valuation_data_diophantine_approximation_framework_2.val, h1.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  rw [div_eq_mul_inv, hmul, h2.2, div_eq_mul_inv, eq_inv_of_mul_eq_one_right house_one_le_one_house_function_and_theta_polynomials, h1.2]

lemma x_inl_in {K : Type} [Field K] [Algebra F K] {D : Derivation F K K} {ι : Type} [DecidableEq ι]
    (P : derivation_extension_data D ι) (i : ι) (f : K) : P.x i f ∈ P.sub_2 {i} :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨i, rfl, f, rfl⟩)

end nonarchimedean_height_estimates
end valuation_height_bounds_4.heights_valuations_kahler
