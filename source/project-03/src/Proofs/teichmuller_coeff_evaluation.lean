import Proofs.weight_bound_inductive_step
import Proofs.witt_congruence_pair

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (sig)

namespace teichmuller_divisibility_identities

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

theorem sig_vector_identity {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

variable {r m : ℕ}

def embed_residue_class (y : finite_index_full_lattice r) : tree_node_tree_pullback_submodule (ring_dim_constant r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem aeval_coeff_zero_eq_X (y : finite_index_full_lattice r) : (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 = X (embed_residue_class y) := by
  simp [teichm_ller_lift, WittVector.coeff_mk, embed_residue_class]

theorem eq_X_pow_witt_vector_pair_constructions (y : finite_index_full_lattice r) : variable_to_truncated_witt_vector p K r m y = X (embed_residue_class y) ^ p ^ m := by
  rw [variable_to_truncated_witt_vector, map_stab, aeval_X, aeval_coeff_zero_eq_X]
  rfl

theorem embeddings_distinguish_elements : (embed_residue_class (r := r) (m := m) finite_index_full_lattice.index_zero_index_type_convenience) ≠ embed_residue_class finite_index_full_lattice.index_one_index_type_convenience := by
  intro h
  have := congrArg (fun v : tree_node_tree_pullback_submodule (ring_dim_constant r m) => v.1.1) h
  simp [embed_residue_class] at this

theorem divisibility_bound_case_zero {M : ℕ} {g : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (boolean_component_weight : P ∈ derivative_constraint_submodule p K m 0 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (embed_residue_class finite_index_full_lattice.index_zero_index_type_convenience) ^ M ∣ ev K (const_fin_fun 2 (m + 1)) (pair_of_elements p K r m) P := by
  have h0 := mem_derivative_constraint_iff.1 boolean_component_weight 0
  have hd : field_extension_degree p (1 : Fin 2 → ℝ) (0 : grid_index_type (const_fin_fun 2 (m + 1))) = 0 := map_zero _
  rw [diameter_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_zero_power_divides_evaluation (![pair_of_elements p K r m 1, teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.index_zero_index_type_convenience, teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J] :
    tree_truncation_data p (Fin 3) (computable_with_exp_bound K (ring_dim_constant r m))) h0 hM
  rw [(sig_vector_identity r _ _ _).1] at h
  rw [← aeval_coeff_zero_eq_X (p := p) (K := K)]
  exact h

theorem divisibility_bound_case_one {M : ℕ} {g : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (boolean_component_weight : P ∈ derivative_constraint_submodule p K m 1 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (embed_residue_class finite_index_full_lattice.index_one_index_type_convenience) ^ M ∣ ev K (const_fin_fun 2 (m + 1)) (pair_of_elements p K r m) P := by
  have h0 := mem_derivative_constraint_iff.1 boolean_component_weight 0
  have hd : field_extension_degree p (1 : Fin 2 → ℝ) (0 : grid_index_type (const_fin_fun 2 (m + 1))) = 0 := map_zero _
  rw [diameter_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_zero_power_divides_evaluation (![pair_of_elements p K r m 0, teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.index_one_index_type_convenience, teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.index_three] :
    tree_truncation_data p (Fin 3) (computable_with_exp_bound K (ring_dim_constant r m))) h0 hM
  rw [(sig_vector_identity r _ _ _).2] at h
  rw [← aeval_coeff_zero_eq_X (p := p) (K := K)]
  exact h

theorem witt_vector_single_element (U : Finset (finite_index_full_lattice r)) (y : finite_index_full_lattice r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) K (m + 1) U) (if y ∈ U then 1 else 0) m (teichm_ller_lift p (ring_dim_constant r m) K y) := by
  have h := graded_ideal_coefficient_property (p := p) (dep := ring_dim_constant r m) (K := K) (n := m + 1) U y m
  simpa [ring_dim_constant] using h

theorem witt_vector_product_identity (U : Finset (finite_index_full_lattice r)) (y y' : finite_index_full_lattice r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) K (m + 1) U) ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (teichm_ller_lift p (ring_dim_constant r m) K y ^ r * teichm_ller_lift p (ring_dim_constant r m) K y') :=
  ((witt_vector_single_element U y).pow r).mul (witt_vector_single_element U y')

theorem witt_vector_evaluation_bound (U : Finset (finite_index_full_lattice r)) (c0 c1 : ℕ)
    (h0 : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) K (m + 1) U) (c0 : ℤ) m (pair_of_elements p K r m 0))
    (h1 : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) K (m + 1) U) (c1 : ℤ) m (pair_of_elements p K r m 1))
    {B : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {i}) B) :
    ev K (const_fin_fun 2 (m + 1)) (pair_of_elements p K r m) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) K (indicator_function_graded_ideal_witt_constructions U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hc : ∀ i : Fin 2, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) K (m + 1) U) ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m
      (pair_of_elements p K r m i) := by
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
  have h_filter_eq := filtration_bound_from_coefficients (Q := P) (graded_ideal_generator p (ring_dim_constant r m) K (m + 1) U) witt_filtration_valuation_bound.elementary_sym_monotone witt_filtration_valuation_bound.constants_in_filtration_zero_witt_filtration_valuation_bound
    (z := pair_of_elements p K r m) (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have pair_zero_eq_encode_decode_state := mul_le_mul_of_nonneg_left (h_const_apply a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (h_const_apply a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      push_cast
      nlinarith
  have h3 := witt_filtration_valuation_bound.mem_weighted_set_from_filtration (fun _ => le_refl _) h_filter_eq
  refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m)) hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

theorem finsupp_weight_evaluation (ω : finite_index_full_lattice r → ℝ) (y : finite_index_full_lattice r) (g : ℕ) :
    field_extension_degree p ω (Finsupp.single (embed_residue_class (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [witt_filtration_valuation_bound.witt_vector_single_valuation, monomial_weight]
  simp only [embed_residue_class, ring_dim_constant, zero_add, pow_one]
  push_cast
  field_simp
  ring

end teichmuller_divisibility_identities
open teichmuller_divisibility_identities

theorem main_evaluation_factorization : evaluation_factorization_weight_bound_inductive_estimates := by
  classical
  intro p _ r s l m P hr hl _ hP
  obtain ⟨hPi, boolean_component_weight⟩ := mem_iff_conjunction.1 hP
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = (helper_expr_a r s l m : ℝ) := by
    simp only [helper_expr_a, spectral_decomposition_core]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have cons_le_sum_pairs := boolean_component_weight 0 r hr1 (by nlinarith)
  have hv1 := boolean_component_weight 1 r hr1 (by nlinarith)
  rw [hg] at cons_le_sum_pairs hv1
  have hM : ((p ^ m * helper_expr_a r s l m : ℕ) : ℝ) ≤ (helper_expr_a r s l m : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := divisibility_bound_case_zero cons_le_sum_pairs hM
  have h_witness_70 : ∀ b ∈ F.support, p ^ m * helper_expr_a r s l m ≤ b (embed_residue_class finite_index_full_lattice.index_one_index_type_convenience) := by
    intro b hb
    have h := divisibility_support_exponent_bound (divisibility_bound_case_one hv1 hM) (by rw [hF]; exact single_add_in_mul_support (embed_residue_class finite_index_full_lattice.index_zero_index_type_convenience) _ hb)
    rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg embeddings_distinguish_elements, zero_add] at h
  obtain ⟨tree_truncation_data, h_bound_49⟩ := witt_filtration_valuation_bound.monomial_divides_if_min_degree_at_least_k h_witness_70
  rw [h_bound_49] at hF
  have hsupp : ∀ b ∈ tree_truncation_data.support, Finsupp.single (embed_residue_class finite_index_full_lattice.index_zero_index_type_convenience) (p ^ m * helper_expr_a r s l m) +
      (Finsupp.single (embed_residue_class finite_index_full_lattice.index_one_index_type_convenience) (p ^ m * helper_expr_a r s l m) + b) ∈
        (ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) P).support := by
    intro b hb
    rw [hF]
    exact single_add_in_mul_support _ _ (single_add_in_mul_support _ _ hb)
  have hB : ∀ (U : Finset (finite_index_full_lattice r)) (c0 c1 : ℕ),
      valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) U) (c0 : ℤ) m (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m 0) →
      valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) U) (c1 : ℤ) m (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m 1) →
      ∀ b ∈ tree_truncation_data.support, indicator_function_graded_ideal_witt_constructions U finite_index_full_lattice.index_zero_index_type_convenience * (helper_expr_a r s l m : ℝ) + (indicator_function_graded_ideal_witt_constructions U finite_index_full_lattice.index_one_index_type_convenience * (helper_expr_a r s l m : ℝ) + field_extension_degree p (indicator_function_graded_ideal_witt_constructions U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := mem_closed_sublevel_iff.1 (witt_vector_evaluation_bound U c0 c1 h0 h1 hPi) _ (hsupp b hb)
    rwa [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, finsupp_weight_evaluation, finsupp_weight_evaluation] at h
  have eT : ∀ x : ℕ, ((spectral_decomposition_core m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) := by
    intro x; rw [spectral_decomposition_core, Nat.cast_mul]
  refine ⟨tree_truncation_data, by rw [hF, eq_X_pow_witt_vector_pair_constructions, eq_X_pow_witt_vector_pair_constructions, mul_pow, ← pow_mul, ← pow_mul, mul_assoc], ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J} 1 0 ((witt_vector_product_identity _ finite_index_full_lattice.index_zero_index_type_convenience finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J).approx_eq_gamma (by simp)) ((witt_vector_product_identity _ finite_index_full_lattice.index_one_index_type_convenience finite_index_full_lattice.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_zero_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_one_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {finite_index_full_lattice.index_three} 0 1 ((witt_vector_product_identity _ finite_index_full_lattice.index_zero_index_type_convenience finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J).approx_eq_gamma (by simp)) ((witt_vector_product_identity _ finite_index_full_lattice.index_one_index_type_convenience finite_index_full_lattice.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.index_three} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_zero_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.index_three} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_one_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {finite_index_full_lattice.index_zero_index_type_convenience} r 0 ((witt_vector_product_identity _ finite_index_full_lattice.index_zero_index_type_convenience finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J).approx_eq_gamma (by simp)) ((witt_vector_product_identity _ finite_index_full_lattice.index_one_index_type_convenience finite_index_full_lattice.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.index_zero_index_type_convenience} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_zero_index_type_convenience = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.index_zero_index_type_convenience} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_one_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {finite_index_full_lattice.index_one_index_type_convenience} 0 r ((witt_vector_product_identity _ finite_index_full_lattice.index_zero_index_type_convenience finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J).approx_eq_gamma (by simp)) ((witt_vector_product_identity _ finite_index_full_lattice.index_one_index_type_convenience finite_index_full_lattice.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.index_one_index_type_convenience} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_zero_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.index_one_index_type_convenience} : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_one_index_type_convenience = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_closed_sublevel_iff.2 fun b hb => ?_
    have h := hB {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three, finite_index_full_lattice.index_zero_index_type_convenience, finite_index_full_lattice.index_one_index_type_convenience}ᶜ 0 0 ((witt_vector_product_identity _ finite_index_full_lattice.index_zero_index_type_convenience finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J).approx_eq_gamma (by simp))
      ((witt_vector_product_identity _ finite_index_full_lattice.index_one_index_type_convenience finite_index_full_lattice.index_three).approx_eq_gamma (by simp)) b hb
    have choice_I2_lower_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three, finite_index_full_lattice.index_zero_index_type_convenience, finite_index_full_lattice.index_one_index_type_convenience}ᶜ : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_zero_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    have choice_alpha_exponential_bound : indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three, finite_index_full_lattice.index_zero_index_type_convenience, finite_index_full_lattice.index_one_index_type_convenience}ᶜ : Finset (finite_index_full_lattice r)) finite_index_full_lattice.index_one_index_type_convenience = 0 := by simp [indicator_function_graded_ideal_witt_constructions]
    rw [choice_I2_lower_bound, choice_alpha_exponential_bound] at h
    push_cast at h
    linarith

end bounded_height_framework.A
