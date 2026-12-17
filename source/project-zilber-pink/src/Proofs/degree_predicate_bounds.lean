module
public import Proofs.gaussian_theta_transformations_11
public import Proofs.localized_ring_degree_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

private theorem degree_zero_base_case : is_polynomial_of_degree 0 (1 : localized_ring_gaussian_theta_transformations g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem is_polynomial_of_degree.height_prod_le {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → localized_ring_gaussian_theta_transformations g)
    (hF : ∀ i ∈ t, is_polynomial_of_degree (deg i) (F i)) : is_polynomial_of_degree (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact degree_zero_base_case
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem is_polynomial_of_degree.height_sum_le_bounded_arithmetic_instances_3 {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → localized_ring_gaussian_theta_transformations g)
    (hF : ∀ i ∈ t, is_polynomial_of_degree d (F i)) : is_polynomial_of_degree d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_element_has_degree_zero_in_localized_ring d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem frame_element_has_degree_bound (M : ℕ) (f : Frame g M) : is_polynomial_of_degree (dimension_formula_g g) (frame_polynomial_gaussian_theta_transformations M f) :=
  ⟨fun τ => extended_frame_determinant M τ f, eval_of_frame_construction M f⟩

private theorem is_polynomial_of_degree.degree_pred_scalar_mul {d : ℕ} (n : ℤ) {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) :
    is_polynomial_of_degree d ((n : localized_ring_gaussian_theta_transformations g) * F) := by
  have h := (degree_algebraMap_eq_zero (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem constructed_element_degree_bound (M : ℕ) (n : (shift_pair g 2 → shift_pair g M) → ℤ) :
    is_polynomial_of_degree (4 ^ g) (weighted_sum_element_gaussian_theta_transformations M n) := by
  refine is_polynomial_of_degree.height_sum_le_bounded_arithmetic_instances_3 _ _ fun σ _ => is_polynomial_of_degree.degree_pred_scalar_mul _ ?_
  have hσ : (product_over_parity_maps M σ).1 = ∏ s, scaled_matrix_function M (σ s) := by
    rw [product_over_parity_maps]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : shift_pair g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact is_polynomial_of_degree.height_prod_le _ _ _ fun s _ => degree_of_generator M (σ s)

private theorem independent_sum_zero_shifted {s : Finset ℕ} (E : ℕ) {F : ℕ → localized_ring_gaussian_theta_transformations g}
    (hF : ∀ d ∈ s, is_polynomial_of_degree (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : symmetric_positive_definite_imag (matrix_from_extended_function x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (matrix_from_extended_function x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, h_choice⟩ := extend_invertible_matrix hτ κ
    have h2 := map_sum (bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, h_choice, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ kernel_nonzero => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem is_polynomial_of_degree.degree_independent_sum_zero {s : Finset ℕ} {F : ℕ → localized_ring_gaussian_theta_transformations g}
    (hF : ∀ d ∈ s, is_polynomial_of_degree d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  independent_sum_zero_shifted 0 hF h

theorem algebra_map_preserves_degree_gaussian_theta_transformations {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) :
    is_d_integral_element d (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, degree_zero_base_case, by rw [map_one, mul_one]⟩

private theorem zero_has_any_degree (d : ℕ) : is_d_integral_element d (0 : fraction_ring_of_integral_domain g) :=
  ⟨0, 0, 1, one_ne_zero, zero_element_has_degree_zero_in_localized_ring _, degree_zero_base_case, by rw [zero_mul, map_zero]⟩

private theorem one_has_degree_zero : is_d_integral_element 0 (1 : fraction_ring_of_integral_domain g) := by
  have h := algebra_map_preserves_degree_gaussian_theta_transformations (g := g) degree_zero_base_case
  rwa [map_one] at h

theorem is_d_integral_element.mul {d e : ℕ} {x y : fraction_ring_of_integral_domain g} (hx : is_d_integral_element d x)
    (hy : is_d_integral_element e y) : is_d_integral_element (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_prime_decomposition, h_y_decomp⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_prime_decomposition, ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← h_y_decomp]
    ring

theorem is_d_integral_element.add {d : ℕ} {x y : fraction_ring_of_integral_domain g} (hx : is_d_integral_element d x)
    (hy : is_d_integral_element d y) : is_d_integral_element d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_prime_decomposition, h_y_decomp⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_prime_decomposition, ?_⟩
  · refine is_polynomial_of_degree.add ?_ ?_
    · convert hP.mul h_prime_decomposition using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← h_y_decomp]
    ring

theorem is_d_integral_element.degree_pred_scalar_mul {d : ℕ} (n : ℤ) {x : fraction_ring_of_integral_domain g} (hx : is_d_integral_element d x) :
    is_d_integral_element d ((n : fraction_ring_of_integral_domain g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : localized_ring_gaussian_theta_transformations g) * P, Q, hQ, hP.degree_pred_scalar_mul n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem is_d_integral_element.height_prod_le {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → fraction_ring_of_integral_domain g)
    (hx : ∀ i ∈ t, is_d_integral_element (deg i) (x i)) :
    is_d_integral_element (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact one_has_degree_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem is_d_integral_element.height_sum_le_bounded_arithmetic_instances_3 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → fraction_ring_of_integral_domain g)
    (hx : ∀ i ∈ t, is_d_integral_element d (x i)) : is_d_integral_element d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_has_any_degree d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem is_d_integral_element.pow {w : ℕ} {x : fraction_ring_of_integral_domain g} (hx : is_d_integral_element w x) (n : ℕ) :
    is_d_integral_element (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact one_has_degree_zero
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem homogeneous_eval_divisibility {σ : Type*} {w : σ → ℕ} {x : σ → fraction_ring_of_integral_domain g}
    (hx : ∀ s, is_d_integral_element (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : is_d_integral_element d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine is_d_integral_element.height_sum_le_bounded_arithmetic_instances_3 _ _ fun m hm => ?_
  rw [eq_intCast]
  refine is_d_integral_element.degree_pred_scalar_mul _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact is_d_integral_element.height_prod_le _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem is_d_integral_element.degree_independent_sum_zero {s : Finset ℕ} {x : ℕ → fraction_ring_of_integral_domain g}
    (hx : ∀ d ∈ s, is_d_integral_element d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, is_polynomial_of_degree (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (is_polynomial_of_degree.height_prod_le (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (∏ d' ∈ s, Q d') =
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have h_log_height_nonneg_2 : algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [independent_sum_zero_shifted _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right h_log_height_nonneg_2

theorem weighted_homogeneous_component_eval_zero {σ : Type*} {w : σ → ℕ} {x : σ → fraction_ring_of_integral_domain g}
    (hx : ∀ s, is_d_integral_element (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact is_d_integral_element.degree_independent_sum_zero
      (fun n _ => homogeneous_eval_divisibility hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end bounded_height_framework.gaussian_theta_transformations
