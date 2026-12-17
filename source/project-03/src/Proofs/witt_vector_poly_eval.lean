import Proofs.multivar_poly_endomorphism
import Proofs.witt_congruence_pair

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (sig)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_bounds_prime_factorization_radical_bounds_2)

namespace witt_vector_pair_constructions

theorem ring_hom_commutes_with_aeval_witt_vector_pair_constructions {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_substitution_composition {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : tree_truncation_data p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : computable_with_exp_bound K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (teichm_ller_lift p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_truncate_congruence fun k => ?_) Q
  rw [tree_truncation_data.map, ring_hom_commutes_with_aeval_witt_vector_pair_constructions, ring_hom_commutes_with_aeval_witt_vector_pair_constructions, ring_hom_commutes_with_aeval_witt_vector_pair_constructions]
  congr 2
  funext i
  exact truncate_map_ev_teichmuller (K := K) (dep := fun _ : ι => n) z i

theorem divisibility_support_exponent_bound {ι : Type} {dep : ι → ℕ} {A : computable_with_exp_bound K dep} {v : tree_node_tree_pullback_submodule dep} {M : ℕ} (h : X v ^ M ∣ A) {a : grid_index_type dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := support_mul_decomposition ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

theorem single_add_in_mul_support {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound K dep} (v : tree_node_tree_pullback_submodule dep) (k : ℕ) {a : grid_index_type dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

theorem coeff_zero_power_divides_evaluation {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : tree_truncation_data p (Fin 3) S)
    {Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (hQ : ev K _ (sig_pair_from_fin3 p K m v e) Q ∈ support_growth_submodule p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (const_fin_fun 2 (m + 1)) (fun k => sig v e z (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (canonical_index_one_zero m) ^ M ∣ ev K _ (sig_pair_from_fin3 p K m v e) Q := witt_filtration_valuation_bound.monomial_divides_if_min_degree_at_least_k fun a ha => by
    have h2 : g ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (const_fin_fun 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = sig v e y (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) := by
    intro A _ y k
    have := witt_filtration_valuation_bound.map_sig_component v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : sig_pair_from_fin3 p K m v e = fun k => aeval (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ev_coeff_at_X, h3, ev_substitution_composition] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

theorem aeval_coeff_zero_eq_X (y : finite_index_full_lattice r) : (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 = X (variable_embedding_weight_bound_inductive_estimates y) := by
  simp [teichm_ller_lift, WittVector.coeff_mk, variable_embedding_weight_bound_inductive_estimates]

theorem eq_X_pow_witt_vector_pair_constructions (y : finite_index_full_lattice r) : variable_to_truncated_witt_vector p K r m y = X (variable_embedding_weight_bound_inductive_estimates y) ^ p ^ m := by
  rw [variable_to_truncated_witt_vector, map_stab, aeval_X, aeval_coeff_zero_eq_X]
  rfl

theorem fixes_X {y : finite_index_full_lattice r} (h0 : y ≠ finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J) (h1 : y ≠ finite_index_full_lattice.index_three) : plus_endomorphism p K r m (X (variable_embedding_weight_bound_inductive_estimates y)) = X (variable_embedding_weight_bound_inductive_estimates y) := by
  rw [plus_endomorphism, ev_coeff_at_X]
  show (if y = finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J then _ else if y = finite_index_full_lattice.index_three then _ else teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, aeval_coeff_zero_eq_X]

variable (p K r m) in
def pair_def : tree_truncation_data p (Fin 2) (computable_with_exp_bound K (ring_dim_constant r m)) :=
  ![teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.index_zero_index_type_convenience ^ r * aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_a r),
    teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.index_one_index_type_convenience ^ r * aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_b r)]

theorem ev_composition_witt_vector_pair_constructions (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    plus_endomorphism p K r m (ev K (const_fin_fun 2 (m + 1)) (pair_of_elements p K r m) P) = ev K (const_fin_fun 2 (m + 1)) (pair_def p K r m + pair_of_elements p K r m) P := by
  have h1 : pair_of_elements p K r m = fun k => aeval (teichm_ller_lift p (ring_dim_constant r m) K)
      ((![X finite_index_full_lattice.index_zero_index_type_convenience ^ r * X finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, X finite_index_full_lattice.index_one_index_type_convenience ^ r * X finite_index_full_lattice.index_three] : Fin 2 → MvPolynomial (finite_index_full_lattice r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [pair_of_elements]
  conv_lhs => rw [h1, plus_endomorphism, ev_substitution_composition]
  congr 2
  funext k
  fin_cases k
  · simp [pair_def, pair_of_elements]
    ring
  · simp [pair_def, pair_of_elements]
    ring

theorem coefficient_membership (k : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (ring_dim_constant r m) K (m + 1) {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three} (0 : tree_truncation_data p (finite_index_full_lattice r) K)) (-1) m (pair_of_elements p K r m k) := by
  have h : ∀ y : finite_index_full_lattice r, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (ring_dim_constant r m) K (m + 1) {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three} (0 : tree_truncation_data p (finite_index_full_lattice r) K))
      (if y ∈ ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three} : Finset (finite_index_full_lattice r)) then -1 else 0) m (teichm_ller_lift p (ring_dim_constant r m) K y) := fun y => by
    have := coeff_neg_pow_eval (dep := ring_dim_constant r m) (K := K) (n := m + 1) {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three} (0 : tree_truncation_data p (finite_index_full_lattice r) K) y
      (Nat.lt_succ_self m)
    simpa [tree_truncation_data.map] using this
  fin_cases k
  · exact (((h finite_index_full_lattice.index_zero_index_type_convenience).pow r).mul (h finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J)).approx_eq_gamma (by simp)
  · exact (((h finite_index_full_lattice.index_one_index_type_convenience).pow r).mul (h finite_index_full_lattice.index_three)).approx_eq_gamma (by simp)

theorem sig_vector_identity {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

theorem exists_z_matching_sig {A : Type} [CommRing A] (w : finite_index_full_lattice r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (finite_index_full_lattice.u v j) ∧ ![w finite_index_full_lattice.index_zero_index_type_convenience ^ r * aeval w (multivar_poly_a r), w finite_index_full_lattice.index_one_index_type_convenience ^ r * aeval w (multivar_poly_b r)] =
      fun k => sig v (ex r j) z (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (power_2 r v) = w (finite_index_full_lattice.u v j) ^ ex r j * c := by
    rw [power_2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have idempotent_commutes_with_a : aeval w (multivar_poly_a r) = aeval w (power_2 r 0) *
      (aeval w (power_2 r 2) * w (finite_index_full_lattice.q 1) + w finite_index_full_lattice.index_one_index_type_convenience ^ r * aeval w (power_2 r 1) * w (finite_index_full_lattice.q 2)) := by
    simp only [multivar_poly_a, map_mul, map_add, map_pow, aeval_X]
  have matrix_dim : aeval w (multivar_poly_b r) = aeval w (power_2 r 1) *
      (aeval w (power_2 r 2) * w (finite_index_full_lattice.q 0) - w finite_index_full_lattice.index_zero_index_type_convenience ^ r * aeval w (power_2 r 0) * w (finite_index_full_lattice.q 2)) := by
    simp only [multivar_poly_b, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w finite_index_full_lattice.index_one_index_type_convenience ^ r * aeval w (multivar_poly_b r), w (finite_index_full_lattice.u 0 j), c * w finite_index_full_lattice.index_zero_index_type_convenience ^ r *
      (aeval w (power_2 r 2) * w (finite_index_full_lattice.q 1) + w finite_index_full_lattice.index_one_index_type_convenience ^ r * aeval w (power_2 r 1) * w (finite_index_full_lattice.q 2))], rfl, ?_⟩
    rw [(sig_vector_identity _ _ _ _).1]
    congr 1
    rw [idempotent_commutes_with_a, hc]
    ring
  · refine ⟨![w finite_index_full_lattice.index_zero_index_type_convenience ^ r * aeval w (multivar_poly_a r), w (finite_index_full_lattice.u 1 j), c * w finite_index_full_lattice.index_one_index_type_convenience ^ r *
      (aeval w (power_2 r 2) * w (finite_index_full_lattice.q 0) - w finite_index_full_lattice.index_zero_index_type_convenience ^ r * aeval w (power_2 r 0) * w (finite_index_full_lattice.q 2))], rfl, ?_⟩
    rw [(sig_vector_identity _ _ _ _).2.1]
    congr 2
    rw [matrix_dim, hc]
    ring
  · refine ⟨![w finite_index_full_lattice.index_one_index_type_convenience ^ r * aeval w (multivar_poly_b r), w (finite_index_full_lattice.u 2 j), c *
      (w finite_index_full_lattice.index_zero_index_type_convenience ^ r * aeval w (power_2 r 0) * w (finite_index_full_lattice.q 1) + w finite_index_full_lattice.index_one_index_type_convenience ^ r * aeval w (power_2 r 1) * w (finite_index_full_lattice.q 0))], rfl, ?_⟩
    rw [(sig_vector_identity _ _ _ _).2.2]
    congr 1
    rw [idempotent_commutes_with_a, matrix_dim, hc]
    ring

theorem exists_z_pair_eq_sig (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : tree_truncation_data p (Fin 3) (computable_with_exp_bound K (ring_dim_constant r m)),
    z 1 = teichm_ller_lift p (ring_dim_constant r m) K (finite_index_full_lattice.u v j) ∧ pair_def p K r m = fun k => sig v (ex r j) z (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) :=
  exists_z_matching_sig (teichm_ller_lift p (ring_dim_constant r m) K) v j

theorem log_and_polynomial_bounds_lt_J {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

theorem coefficient_lower_bound_condition.relation_descend {s l : ℕ} {y : finite_index_full_lattice r} (h0 : y ∉ ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three} : Finset (finite_index_full_lattice r))) (h1 : ∀ v j, y ≠ finite_index_full_lattice.u v j)
    {N : ℕ} {a : grid_index_type (ring_dim_constant r m)} (h : coefficient_lower_bound_condition p r s l m (Finsupp.single (variable_embedding_weight_bound_inductive_estimates y) N + a)) : coefficient_lower_bound_condition p r s l m a := by
  rcases h with h | h
  · left
    have e : field_extension_degree p (indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three} : Finset (finite_index_full_lattice r))) (Finsupp.single (variable_embedding_weight_bound_inductive_estimates (m := m) y) N) = 0 := by
      rw [field_extension_degree, Finsupp.weight_single]
      show N • (indicator_function_graded_ideal_witt_constructions _ y * _) = 0
      rw [indicator_function_graded_ideal_witt_constructions, if_neg h0, zero_mul, smul_zero]
    rwa [weighted_sum_additive_in_finsupp, e, zero_add] at h
  · right
    intro v j hj
    have ne : variable_embedding_weight_bound_inductive_estimates (m := m) (finite_index_full_lattice.u v j) ≠ variable_embedding_weight_bound_inductive_estimates y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this

end witt_vector_pair_constructions
open witt_vector_pair_constructions

theorem support_coefficient_condition_holds : support_coefficient_condition_prop := by
  classical
  intro p _ r s l m P tree_truncation_data hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) hE
  rw [ev_composition_witt_vector_pair_constructions, taylor_expansion _ _ P subset_rfl, eq_X_pow_witt_vector_pair_constructions, eq_X_pow_witt_vector_pair_constructions, map_mul, map_pow, map_mul, map_pow, map_pow,
    fixes_X (by simp) (by simp), fixes_X (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := single_add_in_mul_support (variable_embedding_weight_bound_inductive_estimates finite_index_full_lattice.index_zero_index_type_convenience) (p ^ m * helper_expr_a r s l m)
    (single_add_in_mul_support (variable_embedding_weight_bound_inductive_estimates finite_index_full_lattice.index_one_index_type_convenience) (p ^ m * helper_expr_a r s l m) ha)
  rw [← h1] at h2
  refine coefficient_lower_bound_condition.relation_descend (y := finite_index_full_lattice.index_one_index_type_convenience) (N := p ^ m * helper_expr_a r s l m) (by simp) (by simp)
    (coefficient_lower_bound_condition.relation_descend (y := finite_index_full_lattice.index_zero_index_type_convenience) (N := p ^ m * helper_expr_a r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (variable_embedding_weight_bound_inductive_estimates finite_index_full_lattice.index_zero_index_type_convenience) (p ^ m * helper_expr_a r s l m) + (Finsupp.single (variable_embedding_weight_bound_inductive_estimates finite_index_full_lattice.index_one_index_type_convenience) (p ^ m * helper_expr_a r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ field_extension_degree p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := support_mul_decomposition hI
    have h3 := witt_filtration_valuation_bound.evaluation_monomial_membership_witt_filtration_valuation_bound (dep := ring_dim_constant r m) (fun _ => le_rfl) (coefficient_membership (p := p)
      (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) (m := m)) I
    rw [one_zero_id, AlgHom.id_apply] at h3
    have h4 := mem_closed_superlevel_iff.1 h3 c hc
    have h5 := finsupp_nonneg_degree_nonneg (p := p) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three} : Finset (finite_index_full_lattice r))) b
    rw [weighted_sum_additive_in_finsupp]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := exists_z_pair_eq_sig (p := p) (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m := m) v j
    have h3 := mem_derivative_constraint_iff.1 ((mem_iff_conjunction.1 hP).2 v (ex r j) (by omega) (ex_bounds_prime_factorization_radical_bounds_2 (by omega) j).2) I
    have h4 := coeff_zero_power_divides_evaluation (M := (ex r j - 1) * (spectral_decomposition_core m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := log_and_polynomial_bounds_lt_J (T := spectral_decomposition_core m) (e := ex r j) (l := l) (s := s) (m := m) (x := field_extension_degree p 1 I)
        (by rw [spectral_decomposition_core]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [spectral_decomposition_core] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, aeval_coeff_zero_eq_X, ← hb] at h4
    exact divisibility_support_exponent_bound (h4.mul_right _) hI

end bounded_height_framework.A
