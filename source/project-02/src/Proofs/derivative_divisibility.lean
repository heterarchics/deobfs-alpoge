import Proofs.hensel_dvr_implications
import Proofs.taylor_expansion_ideal
import Proofs.taylor_shift_polynomial
import Proofs.hensel_setup_polynomials
import Proofs.teichmuller_poly_evaluation

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open weight_filtration taylor_shift_polynomial hensel_setup_definitions teichmuller_shift_evaluation

namespace second_order_derivative_properties

theorem sum_complement_singleton_fin3 {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), f j = f (i + 1) + f (i + 2) := by
  have hs : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  rw [hs, Finset.sum_pair (by fin_cases i <;> decide)]

theorem ring_hom_commutes_with_eval_derivative_divisibility_expansions {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem interpolation_mod_monic_unique {E : hahn_series_coefficient_bounds} {n : ℕ}
    (h : (X none : field_setup) ^ (n + 1) ∣ X none ^ n * rename some E) : E = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : rename some E = X none * c := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (none : Option variable_index_type_hensel_setup_definitions)))
    rw [hc]; ring
  have h2 := congrArg (aeval (R := ℤ) (fun o : Option variable_index_type_hensel_setup_definitions => o.elim (0 : hahn_series_coefficient_bounds) X)) h1
  rw [aeval_rename, map_mul, aeval_X] at h2
  have h3 : ((fun o : Option variable_index_type_hensel_setup_definitions => o.elim (0 : hahn_series_coefficient_bounds) X) ∘ some) = X := rfl
  rw [h3, aeval_X_left_apply] at h2
  simpa using h2

def h_and_x4_coprime (i : Fin 3) (δ : ℕ) (l k : Fin 3) : hahn_series_coefficient_bounds :=
  eval (teichmuller_lift_inl i) (pderiv l (pderiv k (homogeneous_generating_polynomial δ)))

theorem divisibility_conditions_for_derivative_eval {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    (X none : field_setup) ^ 2 ∣ normalized_aeval i δ u (eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ)) ∧
    (X none : field_setup) ^ 3 ∣ 2 * normalized_aeval i δ u (eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ)) -
      X none ^ 2 * rename some (∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ j k) ∧
    ∀ k, k ≠ i → ((X none : field_setup) ^ 2 ∣ normalized_aeval i δ u (eval (teichmuller_lift_inl i) (pderiv k (homogeneous_generating_polynomial δ))) +
      X none * rename some (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l k) ∧
      (X none : field_setup) ∣ normalized_aeval i δ u (eval (teichmuller_lift_inl i) (pderiv k (homogeneous_generating_polynomial δ)))) := by
  set s : field_setup := X none with hs
  set P0 : Fin 3 → field_setup := fun j => rename some (teichmuller_lift_inl i j) with hP0
  set V : Fin 3 → field_setup := fun j => (u j : field_setup) with hV
  set B := homogeneous_poly_def i δ with b_def
  have hP : linear_substitution_def i u = P0 + s • V := by
    funext j; simp [linear_substitution_def, P0, V, s, smul_eq_mul, mul_comm]
  have v_continuous_on : V i = 0 := by simp [V, hu]
  have hξ : teichmuller_lift_inl i i = 1 := by simp [teichmuller_lift_inl]
  have is_unit_preserved_under_ring_map : ∀ p : MvPolynomial (Fin 3) hahn_series_coefficient_bounds,
      eval P0 (map (rename (some : variable_index_type_hensel_setup_definitions → Option variable_index_type_hensel_setup_definitions)).toRingHom p) =
        rename some (eval (teichmuller_lift_inl i) p) := by
    intro p; exact (ring_hom_commutes_with_eval_derivative_divisibility_expansions (rename (R := ℤ) (some : variable_index_type_hensel_setup_definitions → Option variable_index_type_hensel_setup_definitions)).toRingHom (teichmuller_lift_inl i) p).symm
  have hB0 : eval P0 B = 0 := by
    rw [b_def, homogeneous_poly_def, is_unit_preserved_under_ring_map, eval_taylor_truncation_vanishes δ _ hξ, map_zero]
  have hB1 : ∀ k, k ≠ i → eval P0 (pderiv k B) = 0 := by
    intro k hk
    rw [b_def, homogeneous_poly_def, pderiv_map, is_unit_preserved_under_ring_map, eval_pderiv_taylor_truncation_vanishes δ _ hξ hk, map_zero]
  have etale_lifting_3 : ∀ l k, l ≠ i → k ≠ i → eval P0 (pderiv l (pderiv k B)) = rename some (h_and_x4_coprime i δ l k) := by
    intro l k hl hk
    rw [b_def, homogeneous_poly_def, pderiv_map, pderiv_map, is_unit_preserved_under_ring_map, map_sub, map_sub,
      double_partial_deriv_taylor_shift_vanishes δ _ _ hl hk, sub_zero]
    rfl
  have h_linear_map_2 : ∑ k, V k * eval P0 (pderiv k B) = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = i
    · rw [hk, v_continuous_on, zero_mul]
    · rw [hB1 k hk, mul_zero]
  have e1 : s ^ 2 ∣ eval (linear_substitution_def i u) B := by
    have h := eval_quadratic_approx_mod_s_sq B P0 V s
    rw [Ideal.mem_span_singleton, hB0, h_linear_map_2, mul_zero, sub_zero, sub_zero] at h
    rwa [hP]
  have e2 : ∀ k, k ≠ i → s ∣ eval (linear_substitution_def i u) (pderiv k B) := by
    intro k hk
    have h := eval_linear_approx_mod_s (pderiv k B) P0 V s
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero] at h
    rwa [hP]
  have eval_one_neg_three_sum_twelve : ∀ k, k ≠ i → s ^ 2 ∣ eval (linear_substitution_def i u) (pderiv k B) -
      s * rename some (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l k) := by
    intro k hk
    have h := eval_quadratic_approx_mod_s_sq (pderiv k B) P0 V s
    have hsum : ∑ l, V l * eval P0 (pderiv l (pderiv k B)) =
        rename some (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, v_continuous_on, hu]; simp
      · rw [etale_lifting_3 l k hl hk, map_mul, map_intCast]
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero, hsum] at h
    rwa [hP]
  have eval_one_plus_three_sum_twelve : s ^ 3 ∣ 2 * eval (linear_substitution_def i u) B -
      s ^ 2 * rename some (∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ j k) := by
    have h := eval_cubic_approx_mod_s_cube B P0 V s
    have hsum : ∑ j, ∑ k, V j * V k * eval P0 (pderiv j (pderiv k B)) =
        rename some (∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = i
      · rw [hj, v_continuous_on, hu]; simp
      by_cases hk : k = i
      · rw [hk, v_continuous_on, hu]; simp
      rw [etale_lifting_3 j k hj hk, map_mul, map_mul, map_intCast, map_intCast]
    rw [Ideal.mem_span_singleton, hB0, h_linear_map_2, hsum] at h
    rw [hP]; simpa using h
  have hQ : ∑ j, V j * rename some (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l j) =
      rename some (∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ j k) := by
    simp only [V, Fin.sum_univ_three, map_add, map_mul, map_intCast]; ring
  have alg_hom_result := shift_eval_expansion (i := i) hδ hu
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [alg_hom_result, pow_two]
    refine dvd_add (dvd_neg.mpr (pow_two s ▸ e1)) (mul_dvd_mul_left s (Finset.dvd_sum fun j _ => ?_))
    by_cases hj : j = i
    · rw [hj, hu]; simp
    · exact dvd_mul_of_dvd_right (e2 j hj) _
  · have hsplit : 2 * normalized_aeval i δ u (eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ)) -
        s ^ 2 * rename some (∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ j k) =
        -(2 * eval (linear_substitution_def i u) B - s ^ 2 * rename some (∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ j k)) +
        2 * s * ∑ j, V j * (eval (linear_substitution_def i u) (pderiv j B) -
          s * rename some (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l j)) := by
      rw [alg_hom_result, ← hQ]; simp only [Fin.sum_univ_three, V]; ring
    rw [hsplit]
    refine dvd_add (dvd_neg.mpr eval_one_plus_three_sum_twelve) ?_
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_comm 2 s, mul_assoc]
    refine mul_dvd_mul_left s (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _)
    by_cases hj : j = i
    · rw [hj, v_continuous_on]; simp
    · exact dvd_mul_of_dvd_right (eval_one_neg_three_sum_twelve j hj) _
  · rw [shift_eval_partial_deriv hδ u hk]
    have := eval_one_neg_three_sum_twelve k hk
    rw [show -eval (linear_substitution_def i u) (pderiv k (homogeneous_poly_def i δ)) + s * rename some (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l k) =
      -(eval (linear_substitution_def i u) (pderiv k B) - s * rename some (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l k)) by ring]
    exact dvd_neg.mpr this
  · rw [shift_eval_partial_deriv hδ u hk]
    exact dvd_neg.mpr (e2 k hk)


theorem divisibility_quadratic_expansion {W : Type*} [CommRing W] {s z0 a derivation_pair_in_closure exponential_size_bound total_scale product_le_exponential H1 H2 c1 c2 : W}
    (h0 : z0 * a + (derivation_pair_in_closure * exponential_size_bound + total_scale * product_le_exponential) = 0) (m0 : s ^ 2 ∣ z0) (m1 : s ^ 2 ∣ derivation_pair_in_closure + s * H1)
    (double_poly_map : s ^ 2 ∣ total_scale + s * H2) (r1 : s ∣ exponential_size_bound - c1) (r2 : s ∣ product_le_exponential - c2) :
    s ^ 2 ∣ s * (H1 * c1 + H2 * c2) := by
  have key : s * (H1 * c1 + H2 * c2) = z0 * a + ((derivation_pair_in_closure + s * H1) * exponential_size_bound - s * (H1 * (exponential_size_bound - c1))) +
      ((total_scale + s * H2) * product_le_exponential - s * (H2 * (product_le_exponential - c2))) := by linear_combination -h0
  have hs : s ^ 2 = s * s := pow_two s
  rw [key]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left m0 _) (dvd_sub (dvd_mul_of_dvd_left m1 _) ?_))
    (dvd_sub (dvd_mul_of_dvd_left double_poly_map _) ?_)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r1 _)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r2 _)

theorem divisibility_cubic_expansion {W : Type*} [CommRing W]
    {s z0 a derivation_pair_in_closure total_scale c_coeff ad_grade_one_times_grade_two_is_zero ad_grade_two_times_grade_one_is_zero ad_grade_two_times_grade_two_is_zero Q H1 H2 c h_27 h_w_element w_elem h_w_3 : W}
    (h0 : z0 * a + (derivation_pair_in_closure * derivation_pair_in_closure * c_coeff + derivation_pair_in_closure * total_scale * ad_grade_one_times_grade_two_is_zero + (total_scale * derivation_pair_in_closure * ad_grade_two_times_grade_one_is_zero + total_scale * total_scale * ad_grade_two_times_grade_two_is_zero)) = 0)
    (m0 : s ^ 3 ∣ 2 * z0 - s ^ 2 * Q) (m1 : s ^ 2 ∣ derivation_pair_in_closure + s * H1) (double_poly_map : s ^ 2 ∣ total_scale + s * H2)
    (n1 : s ∣ derivation_pair_in_closure) (shift_two_2 : s ∣ total_scale) (valuation_subalgebra_aeval : s ∣ a - c) (h_divides_c_coeff : s ∣ c_coeff - h_27) (bounded_order_property_holds : s ∣ ad_grade_one_times_grade_two_is_zero - h_w_element)
    (h_dvd_grade_diff : s ∣ ad_grade_two_times_grade_one_is_zero - w_elem) (h_grade_two_div : s ∣ ad_grade_two_times_grade_two_is_zero - h_w_3) :
    s ^ 3 ∣ s ^ 2 * (Q * c + 2 * (H1 * H1 * h_27 + H1 * H2 * h_w_element + H2 * H1 * w_elem + H2 * H2 * h_w_3)) := by
  have divisibility_cube : ∀ {x y : W}, s ^ 2 ∣ x → s ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ]; exact mul_dvd_mul hx hy
  have measurable_pair_projections : ∀ {x y : W}, s ∣ x → s ^ 2 ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ']; exact mul_dvd_mul hx hy
  have term : ∀ {z_mul_J_mem_adjoin conditional_vector_map w_multiplier height_invariance_and_tuple_bounds b β : W}, s ^ 2 ∣ z_mul_J_mem_adjoin + s * w_multiplier → s ^ 2 ∣ conditional_vector_map + s * height_invariance_and_tuple_bounds → s ∣ conditional_vector_map → s ∣ b - β →
      s ^ 3 ∣ -((z_mul_J_mem_adjoin + s * w_multiplier) * (conditional_vector_map * b)) + s * (w_multiplier * ((conditional_vector_map + s * height_invariance_and_tuple_bounds) * b)) -
        s ^ 2 * (w_multiplier * height_invariance_and_tuple_bounds * (b - β)) := by
    intro z_mul_J_mem_adjoin conditional_vector_map w_multiplier height_invariance_and_tuple_bounds b β hj hk noetherian_implies_factorization_opaque bool_flag_fin4
    refine dvd_sub (dvd_add (dvd_neg.mpr (divisibility_cube hj (dvd_mul_of_dvd_left noetherian_implies_factorization_opaque _)))
      (measurable_pair_projections (dvd_refl s) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk _) _))) ?_
    exact divisibility_cube (dvd_refl _) (dvd_mul_of_dvd_right bool_flag_fin4 _)
  have key : s ^ 2 * (Q * c + 2 * (H1 * H1 * h_27 + H1 * H2 * h_w_element + H2 * H1 * w_elem + H2 * H2 * h_w_3)) =
      (-((2 * z0 - s ^ 2 * Q) * a) - s ^ 2 * (Q * (a - c))) +
      2 * ((-((derivation_pair_in_closure + s * H1) * (derivation_pair_in_closure * c_coeff)) + s * (H1 * ((derivation_pair_in_closure + s * H1) * c_coeff)) - s ^ 2 * (H1 * H1 * (c_coeff - h_27))) +
        (-((derivation_pair_in_closure + s * H1) * (total_scale * ad_grade_one_times_grade_two_is_zero)) + s * (H1 * ((total_scale + s * H2) * ad_grade_one_times_grade_two_is_zero)) - s ^ 2 * (H1 * H2 * (ad_grade_one_times_grade_two_is_zero - h_w_element))) +
        (-((total_scale + s * H2) * (derivation_pair_in_closure * ad_grade_two_times_grade_one_is_zero)) + s * (H2 * ((derivation_pair_in_closure + s * H1) * ad_grade_two_times_grade_one_is_zero)) - s ^ 2 * (H2 * H1 * (ad_grade_two_times_grade_one_is_zero - w_elem))) +
        (-((total_scale + s * H2) * (total_scale * ad_grade_two_times_grade_two_is_zero)) + s * (H2 * ((total_scale + s * H2) * ad_grade_two_times_grade_two_is_zero)) - s ^ 2 * (H2 * H2 * (ad_grade_two_times_grade_two_is_zero - h_w_3)))) := by
    linear_combination 2 * h0
  rw [key]
  refine dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left m0 _)) (divisibility_cube (dvd_refl _) (dvd_mul_of_dvd_right valuation_subalgebra_aeval _)))
    (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add (term m1 m1 n1 h_divides_c_coeff) (term m1 double_poly_map shift_two_2 bounded_order_property_holds))
      (term double_poly_map m1 n1 h_dvd_grade_diff)) (term double_poly_map double_poly_map shift_two_2 h_grade_two_div)) _)

theorem sparse_linear_sum_expansion (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → hahn_series_coefficient_bounds) :
    ∑ l, (u l : hahn_series_coefficient_bounds) * f l = x * f (i + 1) + y * f (i + 2) := by
  subst hu
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem sparse_bilinear_sum_expansion (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → Fin 3 → hahn_series_coefficient_bounds) :
    ∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * f j k =
      x * (x * f (i + 1) (i + 1) + y * f (i + 1) (i + 2)) +
        y * (x * f (i + 2) (i + 1) + y * f (i + 2) (i + 2)) := by
  simp only [mul_assoc, ← Finset.mul_sum, sparse_linear_sum_expansion i x y u hu]

theorem hessian_decomposition {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) (i : Fin 3) :
    ∃ (a : hahn_series_coefficient_bounds) (b : Fin 3 → Fin 3 → hahn_series_coefficient_bounds),
      gen_element_of_index_schanuel_main_existence Δ (homogeneous_generating_polynomial δ) = eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ) * a +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ)) * eval (teichmuller_lift_inl i) (pderiv k (homogeneous_generating_polynomial δ)) * b j k ∧
      ∀ l ∈ ({i}ᶜ : Finset (Fin 3)), ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
        (if l = m then a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
          (b l j + b j l) * eval (teichmuller_lift_inl i) (pderiv m (pderiv j (homogeneous_generating_polynomial δ))) ∈ specialized_ideal i δ := by
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : 2 ≤ δ := by omega
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hui : ∀ x y : ℤ, (Pi.single (i + 1) x + Pi.single (i + 2) y : Fin 3 → ℤ) i = 0 := by
    intro x y; simp [hj1.symm, hj2.symm]
  have hD : gen_element_of_index_schanuel_main_existence Δ (homogeneous_generating_polynomial δ) ∈ specialized_ideal i δ := by
    have h := difference_in_ideal_hensel_setup_definitions i δ (gen_element_of_index_schanuel_main_existence Δ (homogeneous_generating_polynomial δ))
    rwa [homomorphism_vanishes_on_ideal_element hδ1 hΔ, sub_zero] at h
  obtain ⟨a, b, hab⟩ := ideal_element_decomposition_hensel_setup_definitions hD
  rw [sum_complement_singleton_fin3] at hab
  have first : ∀ x y : ℤ,
      ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 1) + y * h_and_x4_coprime i δ (i + 2) (i + 1)) * curry_pair_fn i δ (b (i + 1)) +
      ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 2) + y * h_and_x4_coprime i δ (i + 2) (i + 2)) * curry_pair_fn i δ (b (i + 2)) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_u_exists_2
    have hu : u i = 0 := hui x y
    obtain ⟨m0, -, double_poly_map⟩ := divisibility_conditions_for_derivative_eval hδ1 hu
    have h0 := shift_vanishes_at_zero hδ1 hΔ hu
    rw [hab] at h0
    simp only [map_add, map_mul] at h0
    have r1 := shift_minus_rename_in_ideal i δ u (b (i + 1))
    have r2 := shift_minus_rename_in_ideal i δ u (b (i + 2))
    rw [Ideal.mem_span_singleton] at r1 r2
    have hd := divisibility_quadratic_expansion h0 m0 (double_poly_map _ hj1).1 (double_poly_map _ hj2).1 r1 r2
    have h := interpolation_mod_monic_unique (n := 1) (E := (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 1)) * curry_pair_fn i δ (b (i + 1)) +
      (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 2)) * curry_pair_fn i δ (b (i + 2))) (by
        rw [pow_one, map_add, map_mul, map_mul]; exact hd)
    rwa [sparse_linear_sum_expansion i x y u h_u_exists_2, sparse_linear_sum_expansion i x y u h_u_exists_2] at h
  have hsym : h_and_x4_coprime i δ (i + 2) (i + 1) = h_and_x4_coprime i δ (i + 1) (i + 2) := by
    simp only [h_and_x4_coprime]; rw [partial_derivatives_commute_taylor_shift_polynomial]
  have det_bound_divisibility := hessian_minor_nonzero i hδ2
  change h_and_x4_coprime i δ (i + 1) (i + 1) * h_and_x4_coprime i δ (i + 2) (i + 2) -
    h_and_x4_coprime i δ (i + 1) (i + 2) * h_and_x4_coprime i δ (i + 2) (i + 1) ≠ 0 at det_bound_divisibility
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := first 1 0
  have h_upper_unipotent_apply := first 0 1
  push_cast at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_upper_unipotent_apply
  have hb1 : curry_pair_fn i δ (b (i + 1)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left det_bound_divisibility
    linear_combination h_and_x4_coprime i δ (i + 2) (i + 2) * frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant - h_and_x4_coprime i δ (i + 1) (i + 2) * h_upper_unipotent_apply
  have hb2 : curry_pair_fn i δ (b (i + 2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left det_bound_divisibility
    linear_combination h_and_x4_coprime i δ (i + 1) (i + 1) * h_upper_unipotent_apply - h_and_x4_coprime i δ (i + 2) (i + 1) * frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have hm1 : b (i + 1) ∈ specialized_ideal i δ := by
    have h := difference_in_ideal_hensel_setup_definitions i δ (b (i + 1)); rwa [hb1, sub_zero] at h
  have exponential_inverse_for_level_two : b (i + 2) ∈ specialized_ideal i δ := by
    have h := difference_in_ideal_hensel_setup_definitions i δ (b (i + 2)); rwa [hb2, sub_zero] at h
  obtain ⟨h_alpha_le_one, h_beta_le_iterate, one_le_exp_beta⟩ := ideal_element_decomposition_hensel_setup_definitions hm1
  obtain ⟨h_max_image_4, beta_plus_one_le_iter, h_norm_sq_2⟩ := ideal_element_decomposition_hensel_setup_definitions exponential_inverse_for_level_two
  rw [sum_complement_singleton_fin3] at one_le_exp_beta h_norm_sq_2
  obtain ⟨a', b', h_frobenius_defect_eq⟩ : ∃ (a' : hahn_series_coefficient_bounds) (b' : Fin 3 → Fin 3 → hahn_series_coefficient_bounds),
      gen_element_of_index_schanuel_main_existence Δ (homogeneous_generating_polynomial δ) = eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ) * a' +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ)) * eval (teichmuller_lift_inl i) (pderiv k (homogeneous_generating_polynomial δ)) * b' j k := by
    refine ⟨a + eval (teichmuller_lift_inl i) (pderiv (i + 1) (homogeneous_generating_polynomial δ)) * h_alpha_le_one +
      eval (teichmuller_lift_inl i) (pderiv (i + 2) (homogeneous_generating_polynomial δ)) * h_max_image_4,
      fun j k => if j = i + 1 then h_beta_le_iterate k else beta_plus_one_le_iter k, ?_⟩
    simp only [sum_complement_singleton_fin3, h12.symm, ↓reduceIte]
    rw [hab, one_le_exp_beta, h_norm_sq_2]; ring
  refine ⟨a', b', h_frobenius_defect_eq, ?_⟩
  have second : ∀ x y : ℤ,
      ((x : hahn_series_coefficient_bounds) * (x * h_and_x4_coprime i δ (i + 1) (i + 1) + y * h_and_x4_coprime i δ (i + 1) (i + 2)) +
        y * (x * h_and_x4_coprime i δ (i + 2) (i + 1) + y * h_and_x4_coprime i δ (i + 2) (i + 2))) * curry_pair_fn i δ a' +
      2 * (((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 1) + y * h_and_x4_coprime i δ (i + 2) (i + 1)) *
          ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 1) + y * h_and_x4_coprime i δ (i + 2) (i + 1)) * curry_pair_fn i δ (b' (i + 1) (i + 1)) +
        ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 1) + y * h_and_x4_coprime i δ (i + 2) (i + 1)) *
          ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 2) + y * h_and_x4_coprime i δ (i + 2) (i + 2)) * curry_pair_fn i δ (b' (i + 1) (i + 2)) +
        ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 2) + y * h_and_x4_coprime i δ (i + 2) (i + 2)) *
          ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 1) + y * h_and_x4_coprime i δ (i + 2) (i + 1)) * curry_pair_fn i δ (b' (i + 2) (i + 1)) +
        ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 2) + y * h_and_x4_coprime i δ (i + 2) (i + 2)) *
          ((x : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ (i + 1) (i + 2) + y * h_and_x4_coprime i δ (i + 2) (i + 2)) * curry_pair_fn i δ (b' (i + 2) (i + 2))) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_u_exists_2
    have hu : u i = 0 := hui x y
    obtain ⟨-, m1, double_poly_map⟩ := divisibility_conditions_for_derivative_eval hδ1 hu
    have h0 := shift_vanishes_at_zero hδ1 hΔ hu
    rw [h_frobenius_defect_eq] at h0
    simp only [sum_complement_singleton_fin3, map_add, map_mul] at h0
    have valuation_subalgebra_aeval := shift_minus_rename_in_ideal i δ u a'
    have h_divides_c_coeff := shift_minus_rename_in_ideal i δ u (b' (i + 1) (i + 1))
    have bounded_order_property_holds := shift_minus_rename_in_ideal i δ u (b' (i + 1) (i + 2))
    have h_dvd_grade_diff := shift_minus_rename_in_ideal i δ u (b' (i + 2) (i + 1))
    have h_grade_two_div := shift_minus_rename_in_ideal i δ u (b' (i + 2) (i + 2))
    rw [Ideal.mem_span_singleton] at valuation_subalgebra_aeval h_divides_c_coeff bounded_order_property_holds h_dvd_grade_diff h_grade_two_div
    have hd := divisibility_cubic_expansion h0 m1 (double_poly_map _ hj1).1 (double_poly_map _ hj2).1 (double_poly_map _ hj1).2 (double_poly_map _ hj2).2 valuation_subalgebra_aeval h_divides_c_coeff bounded_order_property_holds h_dvd_grade_diff h_grade_two_div
    have h := interpolation_mod_monic_unique (n := 2)
      (E := (∑ j, ∑ k, (u j : hahn_series_coefficient_bounds) * (u k : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ j k) * curry_pair_fn i δ a' +
        2 * ((∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 1)) * (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 1)) *
              curry_pair_fn i δ (b' (i + 1) (i + 1)) +
            (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 1)) * (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 2)) *
              curry_pair_fn i δ (b' (i + 1) (i + 2)) +
            (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 2)) * (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 1)) *
              curry_pair_fn i δ (b' (i + 2) (i + 1)) +
            (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 2)) * (∑ l, (u l : hahn_series_coefficient_bounds) * h_and_x4_coprime i δ l (i + 2)) *
              curry_pair_fn i δ (b' (i + 2) (i + 2)))) (by
        simp only [map_add, map_mul, map_ofNat]; exact hd)
    rwa [sparse_bilinear_sum_expansion i x y u h_u_exists_2, sparse_linear_sum_expansion i x y u h_u_exists_2,
      sparse_linear_sum_expansion i x y u h_u_exists_2] at h
  have h_second_9 := second 1 0
  have h_second_apply := second 0 1
  have h_second_11 := second 1 1
  push_cast at h_second_9 h_second_apply h_second_11
  rw [hsym] at h_second_9 h_second_apply h_second_11 det_bound_divisibility
  have hM : h_and_x4_coprime i δ (i + 1) (i + 1) * ((curry_pair_fn i δ (b' (i + 1) (i + 1)) + curry_pair_fn i δ (b' (i + 1) (i + 1))) *
        h_and_x4_coprime i δ (i + 1) (i + 2) + (curry_pair_fn i δ (b' (i + 1) (i + 2)) + curry_pair_fn i δ (b' (i + 2) (i + 1))) *
        h_and_x4_coprime i δ (i + 2) (i + 2)) +
      h_and_x4_coprime i δ (i + 1) (i + 2) * (curry_pair_fn i δ a' + (curry_pair_fn i δ (b' (i + 2) (i + 1)) + curry_pair_fn i δ (b' (i + 1) (i + 2))) *
        h_and_x4_coprime i δ (i + 1) (i + 2) + (curry_pair_fn i δ (b' (i + 2) (i + 2)) + curry_pair_fn i δ (b' (i + 2) (i + 2))) *
        h_and_x4_coprime i δ (i + 2) (i + 2)) = 0 := by
    have h2 : (2 : hahn_series_coefficient_bounds) * (h_and_x4_coprime i δ (i + 1) (i + 1) * ((curry_pair_fn i δ (b' (i + 1) (i + 1)) + curry_pair_fn i δ (b' (i + 1) (i + 1))) *
        h_and_x4_coprime i δ (i + 1) (i + 2) + (curry_pair_fn i δ (b' (i + 1) (i + 2)) + curry_pair_fn i δ (b' (i + 2) (i + 1))) *
        h_and_x4_coprime i δ (i + 2) (i + 2)) +
      h_and_x4_coprime i δ (i + 1) (i + 2) * (curry_pair_fn i δ a' + (curry_pair_fn i δ (b' (i + 2) (i + 1)) + curry_pair_fn i δ (b' (i + 1) (i + 2))) *
        h_and_x4_coprime i δ (i + 1) (i + 2) + (curry_pair_fn i δ (b' (i + 2) (i + 2)) + curry_pair_fn i δ (b' (i + 2) (i + 2))) *
        h_and_x4_coprime i δ (i + 2) (i + 2))) = 0 := by
      linear_combination h_second_11 - h_second_9 - h_second_apply
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcompl : ∀ l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by fin_cases i <;> decide
  have hh : ∀ m j, eval (teichmuller_lift_inl i) (pderiv m (pderiv j (homogeneous_generating_polynomial δ))) = h_and_x4_coprime i δ m j := fun _ _ => rfl
  intro l hl m hm
  rw [Finset.mem_compl, Finset.mem_singleton] at hl hm
  have hX := difference_in_ideal_hensel_setup_definitions i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    (b' l j + b' j l) * eval (teichmuller_lift_inl i) (pderiv m (pderiv j (homogeneous_generating_polynomial δ))))
  suffices hz : curry_pair_fn i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      (b' l j + b' j l) * eval (teichmuller_lift_inl i) (pderiv m (pderiv j (homogeneous_generating_polynomial δ)))) = 0 by
    rwa [hz, sub_zero] at hX
  rw [map_add, map_sum, apply_ite (curry_pair_fn i δ), map_zero, sum_complement_singleton_fin3]
  simp only [map_mul, map_add]
  rw [eval_pderiv_fixed hδ1 hm hj1, eval_pderiv_fixed hδ1 hm hj2, hh, hh]
  rcases hcompl l hl with rfl | rfl <;> rcases hcompl m hm with rfl | rfl
  · rw [ite_eq_left rfl]
    refine (mul_eq_zero.mp ?_).resolve_left det_bound_divisibility
    linear_combination h_and_x4_coprime i δ (i + 2) (i + 2) * h_second_9 - h_and_x4_coprime i δ (i + 1) (i + 2) * hM
  · rw [ite_eq_right h12, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left det_bound_divisibility
    linear_combination h_and_x4_coprime i δ (i + 2) (i + 2) * hM - h_and_x4_coprime i δ (i + 1) (i + 2) * h_second_apply
  · rw [ite_eq_right h12.symm]
    refine (mul_eq_zero.mp ?_).resolve_left det_bound_divisibility
    linear_combination h_and_x4_coprime i δ (i + 1) (i + 1) * hM - h_and_x4_coprime i δ (i + 1) (i + 2) * h_second_9
  · rw [ite_eq_left rfl, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left det_bound_divisibility
    linear_combination h_and_x4_coprime i δ (i + 1) (i + 1) * h_second_apply - h_and_x4_coprime i δ (i + 1) (i + 2) * hM

end second_order_derivative_properties

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
