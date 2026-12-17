import Proofs.eval_submodule_relations
import Proofs.weight_filtration_properties
import Proofs.witt_congruence_pair
import Proofs.derivative_constraint_submodule

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open entropy_decomposition_determinant.module_map_teichmuller (sig)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_bounds_prime_factorization_radical_bounds_2)

private theorem ring_hom_commutes_with_aeval_witt_vector_polynomial_bounds_2 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem nested_evaluation_composition_witt_vector_polynomial_bounds_2_2 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : witt_vector_family p ι S) (f : κ → MvPolynomial ι ℤ) (Q : computable_with_exp_bound K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (teichm_ller_lift p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_witt_truncation_invariant fun k => ?_) Q
  rw [witt_vector_family.map, ring_hom_commutes_with_aeval_witt_vector_polynomial_bounds_2, ring_hom_commutes_with_aeval_witt_vector_polynomial_bounds_2, ring_hom_commutes_with_aeval_witt_vector_polynomial_bounds_2]
  congr 2
  funext i
  exact truncate_map_ev_teichmuller (K := K) (dep := fun _ : ι => n) z i

private theorem divisibility_support_bound {ι : Type} {dep : ι → ℕ} {A : computable_with_exp_bound K dep} {v : tree_node_tree_pullback_submodule dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : grid_index_type dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := support_mul_decomposition ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem single_plus_support_in_product_support_witt_vector_polynomial_bounds_2_3 {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound K dep}
    (v : tree_node_tree_pullback_submodule dep) (k : ℕ) {a : grid_index_type dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem constant_coeff_power_divides_evaluation {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : witt_vector_family p (Fin 3) S) {Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (hQ : ev K _ (sig_pair_from_fin3 p K m v e) Q ∈ support_growth_submodule p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (const_fin_fun 2 (m + 1)) (fun k => sig v e z (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (canonical_index_one_zero m) ^ M ∣ ev K _ (sig_pair_from_fin3 p K m v e) Q := witt_filtration_valuation_bound.monomial_divides_if_min_degree_at_least_k fun a ha => by
    have h2 : g ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) =
        sig v e y (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) := fun y k => by
    simpa using witt_filtration_valuation_bound.map_sig_component v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : sig_pair_from_fin3 p K m v e = fun k => aeval (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (const_fin_fun 3 (m + 1)) z) h1
  rw [map_pow, ev_witt_X_is_coeff, h3, nested_evaluation_composition_witt_vector_polynomial_bounds_2_2] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem coeff_zero_of_witt_vector_polynomial_bounds_2 (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    (teichm_ller_lift p (constant_dim_single_value r m) K y).coeff 0 = X (embed_index_pair_with_zero y) := by
  simp [teichm_ller_lift, WittVector.coeff_mk, embed_index_pair_with_zero]

omit [Fact p.Prime] in
private theorem equals_X_pow (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    eval_X_at_element p K r m y = X (embed_index_pair_with_zero y) ^ p ^ m := by
  rw [eval_X_at_element, map_stab, aeval_X, coeff_zero_of_witt_vector_polynomial_bounds_2]
  rfl

private theorem frobenius_on_generic_element {y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r} (h0 : y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two) (h1
    : y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three) :
    alg_hom_plus_variant p K r m (X (embed_index_pair_with_zero y)) = X (embed_index_pair_with_zero y) := by
  rw [alg_hom_plus_variant, ev_witt_X_is_coeff]
  change (if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two then _ else if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three then _ else teichm_ller_lift p
      (constant_dim_single_value r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, coeff_zero_of_witt_vector_polynomial_bounds_2]

variable (p K r m) in
private def shifted_eval_plus : witt_vector_family p (Fin 2) (computable_with_exp_bound K (constant_dim_single_value r m)) :=
  ![teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * aeval (teichm_ller_lift p (constant_dim_single_value r m) K)
      (multivar_poly_first r),
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * aeval (teichm_ller_lift p (constant_dim_single_value r m) K) (multivar_poly_second
                     r)]

private theorem evaluation_shift_formula (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    alg_hom_plus_variant p K r m (ev K (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p K r m) P) =
      ev K (const_fin_fun 2 (m + 1)) (shifted_eval_plus p K r m + pair_of_polynomials_vector p K r m) P := by
  have h1 : pair_of_polynomials_vector p K r m = fun k => aeval (teichm_ller_lift p (constant_dim_single_value r m) K)
      ((![X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * X
          bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three] : Fin 2 → MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [pair_of_polynomials_vector]
  conv_lhs => rw [h1, alg_hom_plus_variant, nested_evaluation_composition_witt_vector_polynomial_bounds_2_2]
  congr 2
  funext k
  fin_cases k <;> simp [shifted_eval_plus, pair_of_polynomials_vector] <;> ring

private theorem frobenius_component_ideal_membership (k : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (constant_dim_single_value r m) K (m + 1) {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} (0 :
        witt_vector_family p (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K)) (-1) m
      (pair_of_polynomials_vector p K r m k) := by
  have h : ∀ y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (constant_dim_single_value r m) K (m + 1) {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two,
      bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}
      (0 : witt_vector_family p (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K)) (if y ∈ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset
          (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) then -1 else 0) m
      (teichm_ller_lift p (constant_dim_single_value r m) K y) := fun y => by
    simpa [witt_vector_family.map] using coeff_neg_pow_eval (dep := constant_dim_single_value r m) (K := K) (n := m + 1)
      {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} (0 : witt_vector_family p (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience).pow r).mul (h bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two)).approx_eq_gamma (by simp)
  · exact (((h bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience).pow r).mul (h bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three)).approx_eq_gamma (by simp)

private theorem existence_of_specialized_polynomial (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : witt_vector_family p (Fin 3) (computable_with_exp_bound K (constant_dim_single_value r m)), z 1 = teichm_ller_lift p (constant_dim_single_value r m) K
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) ∧
      shifted_eval_plus p K r m = fun k => sig v (ex r j) z (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) := by
  set w := teichm_ller_lift p (constant_dim_single_value r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r v) = w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) ^ ex r j * c := by
    rw [bounded_height_framework.height_bound_monomial_system.power_2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have idempotent_commutes_with_a : aeval w (multivar_poly_first r) = aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 0) *
      (aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 2) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 1) + w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * aeval w
          (bounded_height_framework.height_bound_monomial_system.power_2 r 1) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 2)) := by
    simp [multivar_poly_first]
  have matrix_dim : aeval w (multivar_poly_second r) = aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 1) *
      (aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 2) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 0) - w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * aeval w
          (bounded_height_framework.height_bound_monomial_system.power_2 r 0) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 2)) := by
    simp [multivar_poly_second]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (computable_with_exp_bound K (constant_dim_single_value r m))),
      (fun k => sig 0 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * aeval w (multivar_poly_second r), w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u 0 j), c * w
      bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r *
      (aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 2) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 1) + w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * aeval w
          (bounded_height_framework.height_bound_monomial_system.power_2 r 1) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, shifted_eval_plus, idempotent_commutes_with_a, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * aeval w (multivar_poly_first r), w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u 1 j), c *
      w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r *
      (aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 2) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 0) - w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * aeval w
          (bounded_height_framework.height_bound_monomial_system.power_2 r 0) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, shifted_eval_plus, matrix_dim, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * aeval w (multivar_poly_second r), w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u 2 j), c *
      (w bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 0) * w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 1) + w
          bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * aeval w (bounded_height_framework.height_bound_monomial_system.power_2 r 1) *
        w (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, shifted_eval_plus, idempotent_commutes_with_a, matrix_dim, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem real_inequality_bound_witt_vector_polynomial_bounds_2 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem valuation_lower_bound_condition_witt_vector_polynomial_bounds_2.finsupp_single_preserves_property {s l : ℕ} {y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r}
    (h0 : y ∉ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r))) (h1 : ∀ v j,
        y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) {N : ℕ}
    {a : grid_index_type (constant_dim_single_value r m)}
    (h : valuation_lower_bound_condition_witt_vector_polynomial_bounds_2 p r s l m (Finsupp.single (embed_index_pair_with_zero y) N + a)) :
    valuation_lower_bound_condition_witt_vector_polynomial_bounds_2 p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : field_extension_degree p (indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)))
        (Finsupp.single (embed_index_pair_with_zero (m := m) y) N) = 0 := by
      rw [field_extension_degree, Finsupp.weight_single]
      change N • (indicator_function_graded_ideal_witt_constructions _ y * _) = 0
      simp [indicator_function_graded_ideal_witt_constructions, h0]
    rwa [weighted_sum_additive_in_finsupp, e, zero_add] at h
  · have ne : embed_index_pair_with_zero (m := m) (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) ≠ embed_index_pair_with_zero y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem support_elements_satisfy_property (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))) (witt_vector_family : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ expressible_by_small_circuit p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) P =
      (eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ^ degree_formula_value
          r s l m * witt_vector_family) :
    ∀ a ∈ (alg_hom_plus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m witt_vector_family).support, valuation_lower_bound_condition_witt_vector_polynomial_bounds_2 p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (alg_hom_plus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) hE
  rw [evaluation_shift_formula, truncated_binomial_matrix _ _ P subset_rfl, equals_X_pow, equals_X_pow, map_mul,
    map_pow, map_mul, map_pow, map_pow, frobenius_on_generic_element (by simp) (by simp),
    frobenius_on_generic_element (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := single_plus_support_in_product_support_witt_vector_polynomial_bounds_2_3 (embed_index_pair_with_zero bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience)
    (p ^ m * degree_formula_value r s l m)
    (single_plus_support_in_product_support_witt_vector_polynomial_bounds_2_3 (embed_index_pair_with_zero bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) (p ^ m * degree_formula_value r s
        l m) ha)
  rw [← h1] at h2
  refine .finsupp_single_preserves_property (y := bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) (N := p ^ m * degree_formula_value r s l m)
      (by simp) (by simp)
    (.finsupp_single_preserves_property (y := bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience) (N := p ^ m * degree_formula_value r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ field_extension_degree p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := support_mul_decomposition hI
    have h3 := witt_filtration_valuation_bound.evaluation_monomial_membership_witt_filtration_valuation_bound (dep := constant_dim_single_value r m) (fun _ => le_rfl)
      (frobenius_component_ideal_membership (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) (m := m)) I
    rw [teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply] at h3
    have h4 := mem_closed_superlevel_iff.1 h3 c hc
    have h5 := finsupp_nonneg_degree_nonneg (p := p) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two,
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r))) b
    rw [weighted_sum_additive_in_finsupp]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := existence_of_specialized_polynomial (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m) v j
    have h3 := mem_derivative_constraint_iff.1 ((mem_iff_conjunction.1 hP).2 v (ex r j) (by omega) (ex_bounds_prime_factorization_radical_bounds_2 (by omega) j).2) I
    have h4 := constant_coeff_power_divides_evaluation
      (M := (ex r j - 1) * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := real_inequality_bound_witt_vector_polynomial_bounds_2 (T := bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          field_extension_degree p 1 I)
        (by rw [bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, coeff_zero_of_witt_vector_polynomial_bounds_2, ← hb] at h4
    exact divisibility_support_bound (h4.mul_right _) hI

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
