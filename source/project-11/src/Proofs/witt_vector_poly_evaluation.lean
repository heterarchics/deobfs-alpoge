import Proofs.eval_submodule_relations
import Proofs.weight_filtration_properties
import Proofs.witt_congruence_pair
import Proofs.witt_vector_variables

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open entropy_decomposition_determinant.module_map_teichmuller (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem ring_hom_commutes_with_aeval_bounds_group {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem nested_evaluation_composition_witt_vector_polynomial_bounds_2_3 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : witt_vector_family p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : computable_with_exp_bound K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (teichm_ller_lift p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_witt_truncation_invariant fun k => ?_) Q
  rw [witt_vector_family.map, ring_hom_commutes_with_aeval_bounds_group, ring_hom_commutes_with_aeval_bounds_group, ring_hom_commutes_with_aeval_bounds_group]
  congr 2
  funext i
  exact truncate_map_ev_teichmuller (K := K) (dep := fun _ : ι => n) z i

private theorem divisibility_support_bound {ι : Type} {dep : ι → ℕ} {A : computable_with_exp_bound K dep} {v : tree_node_tree_pullback_submodule dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : grid_index_type dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := support_mul_decomposition ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem single_plus_support_in_product_support_witt_vector_polynomial_bounds_2_3 {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound K dep}
    (v : tree_node_tree_pullback_submodule dep) (k : ℕ) {a : grid_index_type dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem coeff_zero_pow_divides_evaluation {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : witt_vector_family p (Fin 3) S) {Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (hQ : ev K _ (sig_pair_from_fin3 p K m v e) Q ∈ support_growth_submodule p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (const_fin_fun 2 (m + 1)) (fun k => sig v e z (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (canonical_index_one_zero m) ^ M ∣ ev K _ (sig_pair_from_fin3 p K m v e) Q := witt_filtration_valuation_bound.monomial_divides_if_min_degree_at_least_k fun a ha => by
    have h2 : g ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (const_fin_fun 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) =
        sig v e y (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) := by
    intro A _ y k
    simpa using witt_filtration_valuation_bound.map_sig_component v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : sig_pair_from_fin3 p K m v e = fun k => aeval (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ev_witt_X_is_coeff, h3, nested_evaluation_composition_witt_vector_polynomial_bounds_2_3] at h2
  simp only [key] at h2
  exact h2

private theorem sig_vector_explicit_form {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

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

private theorem distinct_X_values :
    (embed_index_pair_with_zero (m := m) (bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience : bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) ≠ embed_index_pair_with_zero
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience := by
  intro h
  have := congrArg (fun v : tree_node_tree_pullback_submodule (constant_dim_single_value r m) => v.1.1) h
  simp [embed_index_pair_with_zero] at this

private theorem divisibility_by_X_pow_witt_vector_polynomial_bounds_2_2 {M : ℕ} {g : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (boolean_component_weight : P ∈ derivative_constraint_submodule p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (embed_index_pair_with_zero bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience) ^ M ∣ ev K (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p K r m) P := by
  have h0 := mem_derivative_constraint_iff.1 boolean_component_weight 0
  have hd : field_extension_degree p (1 : Fin 2 → ℝ) (0 : grid_index_type (const_fin_fun 2 (m + 1))) = 0 := map_zero _
  rw [diameter_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_zero_pow_divides_evaluation (![pair_of_polynomials_vector p K r m 1, teichm_ller_lift p (constant_dim_single_value r m) K
      bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience,
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two] : witt_vector_family p (Fin 3) (computable_with_exp_bound K (constant_dim_single_value r m))) h0 hM
  rw [(sig_vector_explicit_form r _ _ _).1] at h
  rw [← coeff_zero_of_witt_vector_polynomial_bounds_2 (p := p) (K := K)]
  exact h

private theorem divisibility_by_X_pow_witt_vector_polynomial_bounds_2_3 {M : ℕ} {g : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (boolean_component_weight : P ∈ derivative_constraint_submodule p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (embed_index_pair_with_zero bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ^ M ∣ ev K (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p K r m) P := by
  have h0 := mem_derivative_constraint_iff.1 boolean_component_weight 0
  have hd : field_extension_degree p (1 : Fin 2 → ℝ) (0 : grid_index_type (const_fin_fun 2 (m + 1))) = 0 := map_zero _
  rw [diameter_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_zero_pow_divides_evaluation (![pair_of_polynomials_vector p K r m 0, teichm_ller_lift p (constant_dim_single_value r m) K
      bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience,
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three] : witt_vector_family p (Fin 3) (computable_with_exp_bound K (constant_dim_single_value r m))) h0 hM
  rw [(sig_vector_explicit_form r _ _ _).2] at h
  rw [← coeff_zero_of_witt_vector_polynomial_bounds_2 (p := p) (K := K)]
  exact h

private theorem single_indicator (U : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (teichm_ller_lift p (constant_dim_single_value r m) K y) := by
  simpa [constant_dim_single_value] using
    graded_ideal_coefficient_property (p := p) (dep := constant_dim_single_value r m) (K := K) (n := m + 1) U y m

private theorem linear_combination_witt_vector_polynomial_bounds_2 (U : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) (y y' : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (teichm_ller_lift p (constant_dim_single_value r m) K y ^ r * teichm_ller_lift p (constant_dim_single_value r m) K y') :=
  ((single_indicator U y).pow r).mul (single_indicator U y')

private theorem evaluation_height_bound_witt_vector_polynomial_bounds_2 (U : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) (c0 c1 : ℕ)
    (h0 : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) U) (c0 : ℤ) m (pair_of_polynomials_vector p K r m 0))
    (h1 : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) U) (c1 : ℤ) m (pair_of_polynomials_vector p K r m 1))
    {B : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {i}) B) :
    ev K (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p K r m) P ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (indicator_function_graded_ideal_witt_constructions U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (pair_of_polynomials_vector p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have h_const_apply : ∀ a ∈ P.support, ∀ i : Fin 2, (level_weight p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := mem_closed_sublevel_iff.1 (hP i) a ha
    rw [weight_one_eval_formula, Finset.sum_eq_single i (fun b _ hb => by simp [indicator_function_graded_ideal_witt_constructions, hb]) (by simp)] at h
    simp only [indicator_function_graded_ideal_witt_constructions, Finset.mem_singleton_self, ↓reduceIte, one_mul, const_fin_fun] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have h_filter_eq := filtration_bound_from_coefficients (Q := P) (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) U)
    witt_filtration_valuation_bound.elementary_sym_monotone witt_filtration_valuation_bound.constants_in_filtration_zero_witt_filtration_valuation_bound (z := pair_of_polynomials_vector p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have pair_zero_eq_encode_decode_state := mul_le_mul_of_nonneg_left (h_const_apply a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (h_const_apply a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := witt_filtration_valuation_bound.mem_weighted_set_from_filtration (fun _ => le_refl _) h_filter_eq
  refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem single_weight (ω : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (g : ℕ) :
    field_extension_degree p ω (Finsupp.single (embed_index_pair_with_zero (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [witt_filtration_valuation_bound.witt_vector_single_valuation, monomial_weight]
  simp only [embed_index_pair_with_zero, constant_dim_single_value, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem main_factorization_theorem_witt_vector_polynomial_bounds_2 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ expressible_by_small_circuit p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ witt_vector_family : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m),
      ev (p := p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) P =
      (eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ^ degree_formula_value
          r s l m * witt_vector_family ∧
      witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s)
          : ℕ) : ℝ) ∧
      witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s)
          : ℕ) : ℝ) ∧
      witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three,
          bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, boolean_component_weight⟩ := mem_iff_conjunction.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := degree_formula_value r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, degree_formula_value, bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have cons_le_sum_pairs := boolean_component_weight 0 r hr1 (by nlinarith)
  have hv1 := boolean_component_weight 1 r hr1 (by nlinarith)
  rw [hg] at cons_le_sum_pairs hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := divisibility_by_X_pow_witt_vector_polynomial_bounds_2_2 cons_le_sum_pairs hM
  have h_witness_31 : ∀ b ∈ F.support, p ^ m * g ≤ b (embed_index_pair_with_zero bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) := by
    intro b hb
    have h := divisibility_support_bound (divisibility_by_X_pow_witt_vector_polynomial_bounds_2_3 hv1 hM)
      (by rw [hF]; exact single_plus_support_in_product_support_witt_vector_polynomial_bounds_2_3 _ _ hb)
    simpa [Finsupp.single_apply, distinct_X_values] using h
  obtain ⟨witt_vector_family, h_bound_26⟩ := witt_filtration_valuation_bound.monomial_divides_if_min_degree_at_least_k h_witness_31
  rw [h_bound_26] at hF
  have hB : ∀ (U : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) (c0 c1 : ℕ),
      valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) U) (c0 : ℤ) m
        (pair_of_polynomials_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m 0) →
      valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) U) (c1 : ℤ) m
        (pair_of_polynomials_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m 1) →
      ∀ b ∈ witt_vector_family.support, indicator_function_graded_ideal_witt_constructions U bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * (g : ℝ) + (indicator_function_graded_ideal_witt_constructions U bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience * (g : ℝ) +
          field_extension_degree p (indicator_function_graded_ideal_witt_constructions U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := mem_closed_sublevel_iff.1 (evaluation_height_bound_witt_vector_polynomial_bounds_2 U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact single_plus_support_in_product_support_witt_vector_polynomial_bounds_2_3 _ _ (single_plus_support_in_product_support_witt_vector_polynomial_bounds_2_3 _ _ hb))
    rwa [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, single_weight, single_weight] at h
  have eT : ∀ x : ℕ, ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core, Nat.cast_mul]
  refine ⟨witt_vector_family, by rw [hF, equals_X_pow, equals_X_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two} 1 0 ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two).approx_eq_gamma (by simp))
      ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience = 0 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience = 0 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} 0 1 ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two).approx_eq_gamma (by simp))
      ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience = 0 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience = 0 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience} r 0 ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two).approx_eq_gamma (by simp))
      ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience = 1 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience = 0 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience} 0 r ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two).approx_eq_gamma (by simp))
      ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience = 0 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience = 1 :=
        by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ
        0 0 ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two).approx_eq_gamma (by simp))
      ((linear_combination_witt_vector_polynomial_bounds_2 _ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience,
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience,
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound] at h
    push_cast at h
    linarith

theorem cancellation_of_power_factor (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (witt_vector_family h_valuation : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m))
    (h : (eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ^ g * witt_vector_family =
      (eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ^ g * h_valuation) : witt_vector_family
          = h_valuation := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [equals_X_pow, X_ne_zero]

private theorem weight_decomposition_bound {r : ℕ} (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    (1 : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) y ≤ indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two} y + indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} y + indicator_function_graded_ideal_witt_constructions
        {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience} y + indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience} y +
      indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ) y :=
          by
  simp only [indicator_function_graded_ideal_witt_constructions, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem pair_weight_subadditivity {r : ℕ} (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) y ≤ indicator_function_graded_ideal_witt_constructions
        {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two} y + indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} y := by
  simp only [indicator_function_graded_ideal_witt_constructions, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem additive_witt_vector_polynomial_bounds_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p (ω₁ + ω₂) a = field_extension_degree p ω₁ a + field_extension_degree p ω₂ a := by
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem membership_intersection_poles (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (witt_vector_family : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l +
        s) : ℕ) : ℝ))
    (h₂ : witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l +
        s) : ℕ) : ℝ))
    (h₃ : witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}) ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three,
        bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience}ᶜ)) 0) :
    witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (((r + 1) * (2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) ∧
      witt_vector_family ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) ((2 *
          bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ) := by
  have hA : bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) + bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) + bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l
      + 2 * s * r) + bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 * s * r) ≤
      (r + 1) * (2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m) key]
  refine ⟨mem_closed_sublevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩
  · have hm := weighted_sum_monotone_in_weights (p := p) weight_decomposition_bound a
    simp only [← Pi.add_def, additive_witt_vector_polynomial_bounds_2] at hm
    have hA' : ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ)
        +
        ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) + ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [mem_closed_sublevel_iff.1 h₁ a ha, mem_closed_sublevel_iff.1 h₂ a ha, mem_closed_sublevel_iff.1 h₃ a ha, mem_closed_sublevel_iff.1 h₄ a ha,
      mem_closed_sublevel_iff.1 h₅ a ha]
  · have hm := weighted_sum_monotone_in_weights (p := p) pair_weight_subadditivity a
    simp only [← Pi.add_def, additive_witt_vector_polynomial_bounds_2] at hm
    have hA' : ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ)
        =
        ((2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [mem_closed_sublevel_iff.1 h₁ a ha, mem_closed_sublevel_iff.1 h₂ a ha]

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
