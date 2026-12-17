module

public import Proofs.index_type_construction

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace same_charpoly_under_rep
variable {𝓛 : complex_structure_circuit_complexity_encoding} {x c s α sc w_val : ℕ}

def property_R_monotone_with_params (γ : 𝓛.isomorphism_data_affine_map_intertwining) (g : bool_vec 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : good_pairing_structure 𝓛 x) (bounded_strip_region : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality ⊕ Bool × 𝓛.idempotent_projection_properties → F) → p_adic_condition)
    (w : bool_vec 𝓛.T → diophantine_approximation_condition_form_preservation_diophantine 𝓛 → F) (γ : 𝓛.isomorphism_data_affine_map_intertwining) (u : bool_vec 𝓛.T → index_type_c 𝓛 → F) : p_adic_condition :=
  lift_equiv (P.good (property_R_monotone_with_params γ)) * ((P.existence_of_bound_constants (property_R_monotone_with_params γ)).gamma_constraint γ (reindex_function_index_type_construction w) * (P.existence_of_bound_constants (property_R_monotone_with_params γ)).consistency_condition_evaluation_encoding 0 γ (extend_with_cons 0 w) (slice_by_index u 0)) *
    (P.existence_of_bound_constants (property_R_monotone_with_params γ)).consistency_condition_evaluation_encoding 1 γ (extend_with_cons 1 w) (slice_by_index u (.last _)) *
    ∏ c, bounded_strip_region c fun g i => combine_functions (P.existence_of_bound_constants (property_R_monotone_with_params γ)) w γ u g (fin_case_split_map c i)

def equiv_index_reindex_index_type_construction (𝓛 : complex_structure_circuit_complexity_encoding) : (bool_vec 𝓛.T → index_type_c 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.pure_shimura_bounds_composite_structure) where
  toFun := slice_by_index
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma fourier_expansion_as_linear_combination (P : good_pairing_structure 𝓛 x) (bounded_strip_region : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality ⊕ Bool × 𝓛.idempotent_projection_properties → F) → p_adic_condition)
    (w : bool_vec 𝓛.T → diophantine_approximation_condition_form_preservation_diophantine 𝓛 → F) :
    ∑ b : bool_vec 𝓛.T → lie_subalgebra_carrier_condition 𝓛 ⊕ index_type_c 𝓛 → F, term P bounded_strip_region w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.four_point_cayley_matrix (reindex_function_index_type_construction w) (fun c z a b => bounded_strip_region c (min_add_x z a b)) (extend_with_cons 0 w) (extend_with_cons 1 w) := by
  rw [@sum_decompose_sum_type_circuit_complexity_encoding_3 Val.multiplicative_map_preserves_nilpotent]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (equiv_index_reindex_index_type_construction 𝓛) _ _ fun u => ?_
  simp only [term, fin_case_split_evaluation_identity]
  rfl

def valuation_condition_index_type_construction (𝓛 : complex_structure_circuit_complexity_encoding) (x sc w_val : ℕ) : Prop :=
  @uniformly_expressible_family Val.multiplicative_map_preserves_nilpotent _ _ _ sc w_val fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → Fin 𝓛.k₀ ⊕ coeffs_in_valuation_ring 𝓛 → F) =>
    lift_equiv (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = function_from_p (P.existence_of_bound_constants fun g k => y g (.inl k)))

lemma valuation_component_characterization {p : pairing_data_structure 𝓛} {y : bool_vec 𝓛.T → coeffs_in_valuation_ring 𝓛 → F} : y = function_from_p p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.color_weight_function c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.mem_open_map_mul (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = lift_equiv (p.source_lookup (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma valuation_le_self (V : Val) : Val.multiplicative_map_preserves_nilpotent.Le V := fun t => Empty.elim t

variable [V : Val] {bounded_strip_region : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality ⊕ Bool × 𝓛.idempotent_projection_properties → F) → p_adic_condition}

lemma term_bound_with_valuation (hc : valuation_condition_index_type_construction 𝓛 x sc w_val) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, expressible_by_small_shifted_circuit_single s α (bounded_strip_region c)) :
    uniformly_expressible_family (card (coeffs_in_valuation_ring 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.triangular_group_structure + 𝓛.semiconj_map) + 2 * (c * card 𝓛.height_pi_product * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
                                  (𝓛.H + 1) * s))) (w_val + (𝓛.H + 1) * α)
      fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → diophantine_approximation_condition_form_preservation_diophantine 𝓛 ⊕ lie_subalgebra_carrier_condition 𝓛 ⊕ index_type_c 𝓛 → F) => term P bounded_strip_region (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨h_simple_computation, bound_iterated, k_leq_R_bound⟩ := polynomial_existence_with_bound (𝓛 := 𝓛)
  obtain ⟨composite_bound_result, l1, choice_q_H_pi_bound⟩ := composite_bound_le_y hn hb 0 0
  obtain ⟨theta_value, r1, r2⟩ := composite_bound_le_y hn hb 1 (.last _)
  have color_weight_function := (uniformly_expressible_family.lift' (valuation_le_self V) hc).project_all
    (κ := is_product_function 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := uniformly_expressible_family.height_prod_le fun c => ((hB c).height_bind_le fun _ : good_pairing_structure 𝓛 x => ()).project_all (fin_case_split_map c)
  have multivariate_eval := color_weight_function.mul ((uniformly_expressible_family.of_exists_and_bound (real_cast_bound_at_level.mul (real_cast_bound_at_level.mul bound_iterated l1) r1)).mul cells)
  refine (uniformly_expressible_family.elim multivariate_eval (fun P y => function_from_p (P.existence_of_bound_constants fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = function_from_p (P.existence_of_bound_constants fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (function_from_p (P.existence_of_bound_constants fun g k => y g (.inr (.inl (.inl k)))) g)) =
        combine_functions (P.existence_of_bound_constants (property_R_monotone_with_params fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (property_R_monotone_with_params fun g k => y g (.inr (.inl k))) := hg
    rw [positive_eq_one ⟨hg, rfl⟩, positive_eq_one rfl, term, positive_eq_one hg', e, k_leq_R_bound, choice_q_H_pi_bound _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [negative_eq_zero hg, zero_mul]
    by_cases h : b = function_from_p (P.existence_of_bound_constants fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (property_R_monotone_with_params fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, negative_eq_zero hg']
      simp only [zero_mul, mul_zero]
    · rw [negative_eq_zero h, zero_mul]

lemma consistency_bound (𝓛 : complex_structure_circuit_complexity_encoding) : expressible_by_small_shifted_circuit_single (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.height_pi_product + 𝓛.semiconj_map)) 𝓛.T
    fun y : bool_vec 𝓛.T → 𝓛.transcendental_witness ⊕ diophantine_approximation_condition_form_preservation_diophantine 𝓛 → F =>
      lift_equiv ((fun g k => y g (.inr k)) = fun g (k : diophantine_approximation_condition_form_preservation_diophantine 𝓛) => 𝓛.reindex_fn (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((uniformly_expressible_family.lift' (valuation_le_self V) (additive_equivariance_property 𝓛.ε (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) fun _ => True)).project_all
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => prop_to_field_indicator_iff ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [complex_structure_circuit_complexity_encoding.reindex_fn] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [complex_structure_circuit_complexity_encoding.reindex_fn] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma main_bound_composition_index_type_construction (hc : valuation_condition_index_type_construction 𝓛 x sc w_val) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, expressible_by_small_shifted_circuit_single s α (bounded_strip_region c)) :
    uniformly_expressible_family (card (diophantine_approximation_condition_form_preservation_diophantine 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.height_pi_product + 𝓛.semiconj_map) + (card (lie_subalgebra_carrier_condition 𝓛 ⊕ index_type_c 𝓛) +
                                  (card (coeffs_in_valuation_ring 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.triangular_group_structure + 𝓛.semiconj_map) + 2 * (c * card 𝓛.height_pi_product * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
                                  (𝓛.H + 1) * s)))))) (𝓛.T + (w_val + (𝓛.H + 1) * α)) fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → 𝓛.transcendental_witness → F) =>
      P.four_point_cayley_matrix (fun a => 𝓛.reindex_fn y (a.1, .inr a.2)) (fun c z a b => bounded_strip_region c (min_add_x z a b)) (𝓛.unit_factor_two 0 y) (𝓛.unit_factor_two 1 y) := by
  have feasible_set_def : uniformly_expressible_family _ _ fun (P : good_pairing_structure 𝓛 x) (w : bool_vec 𝓛.T → diophantine_approximation_condition_form_preservation_diophantine 𝓛 → F) =>
      P.four_point_cayley_matrix (reindex_function_index_type_construction w) (fun c z a b => bounded_strip_region c (min_add_x z a b)) (extend_with_cons 0 w) (extend_with_cons 1 w) :=
    (term_bound_with_valuation hc hn hb hB).height_sum_le_bounded_arithmetic_instances_3.mono le_rfl le_rfl fun P w => fourier_expansion_as_linear_combination P bounded_strip_region w
  refine uniformly_expressible_family.elim (((consistency_bound 𝓛).height_bind_le fun _ => ()).mul (feasible_set_def.project_all (κ := 𝓛.transcendental_witness ⊕ diophantine_approximation_condition_form_preservation_diophantine 𝓛) .inr))
    (fun _ y g k => 𝓛.reindex_fn y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.reindex_fn y (g, k.1) k.2
  · subst h; rfl
  · rw [negative_eq_zero h, zero_mul, zero_mul]

omit V in
lemma cardinality_bound_sigma_product {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (reduction_coordinate_height_dichotomy : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have opaque_implication_3 : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have implies_four_properties : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans implies_four_properties)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (reduction_coordinate_height_dichotomy.trans implies_four_properties)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) opaque_implication_3).trans h7
  have a_le_t_minus_invR_times_J_with_Q : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma polynomial_inequality_final (W semiconj_map cubic_rational_function_identity triangular_group_structure H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + semiconj_map) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + semiconj_map) + (cubic_rational_function_identity + (triangular_group_structure + semiconj_map)) * (L * 2) + (H + 1 + 1) * (W * L) + triangular_group_structure +
      L * 2 * (triangular_group_structure + semiconj_map) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (cubic_rational_function_identity + (triangular_group_structure + semiconj_map))) := by
  have := Nat.mul_le_mul_left triangular_group_structure hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (semiconj_map * L), Nat.zero_le (cubic_rational_function_identity * L), Nat.zero_le (triangular_group_structure * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * semiconj_map * L), Nat.zero_le (l * cubic_rational_function_identity * L), Nat.zero_le (l * triangular_group_structure * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma combined_card_bound (h5 : 10 ^ 8 ≤ 𝓛.T) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.centralizing_element + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (diophantine_approximation_condition_form_preservation_diophantine 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.height_pi_product + 𝓛.semiconj_map) + (card (lie_subalgebra_carrier_condition 𝓛 ⊕ index_type_c 𝓛) +
        (card (coeffs_in_valuation_ring 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.triangular_group_structure + 𝓛.semiconj_map) +
        2 * (c * card 𝓛.height_pi_product * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.height_pi_product + (𝓛.l + 2) * card 𝓛.triple_coproduct_type) := by
  have h1 := cardinality_bound_sigma_product (A := (𝓛.H + 1) * card 𝓛.centralizing_element) h5 reduction_coordinate_height_dichotomy (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := polynomial_inequality_final (card 𝓛.height_pi_product) 𝓛.semiconj_map 𝓛.cubic_rational_function_identity 𝓛.triangular_group_structure 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (diophantine_approximation_condition_form_preservation_diophantine 𝓛) = (card 𝓛.height_pi_product + 𝓛.semiconj_map) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (lie_subalgebra_carrier_condition 𝓛 ⊕ index_type_c 𝓛) = 𝓛.k₀ + (𝓛.cubic_rational_function_identity + (𝓛.triangular_group_structure + 𝓛.semiconj_map)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.height_pi_product * 2 ^ 𝓛.l) := by simp [pow_succ]
  have abs_le_one_cases : card (coeffs_in_valuation_ring 𝓛) = (𝓛.H + 1) * card 𝓛.centralizing_element + (card 𝓛.height_pi_product * 𝓛.b + 𝓛.triangular_group_structure) := by simp
  have main_result_step_three : card 𝓛.triple_coproduct_type = 𝓛.cubic_rational_function_identity + (𝓛.triangular_group_structure + 𝓛.semiconj_map) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, abs_le_one_cases, main_result_step_three, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.height_pi_product)]
  omega

omit V in
lemma linear_bound_in_T {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end same_charpoly_under_rep

end
end entropy_decomposition_determinant.circuit_complexity_encoding
