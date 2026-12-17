module

public import Proofs.box_circuit_complexity
import Proofs.equivariant_decoding
import Proofs.nested_coproduct_case_analysis
import Proofs.role_dispatch_surjectivity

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

open bounded_approximation_arrays

def decomposition_property_circuit_complexity_encoding_3 (P : approx_params) (k σ₁ nR : ℕ) (perturbation_weight sz : Bool → ℕ) {X index_type_third_coproduct : Type} [Fintype X] [Fintype index_type_third_coproduct]
    (E : (index_type_third_coproduct → F) → p_adic_condition) (f : (X → F) → p_adic_condition) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (scaled_ker_projection : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → p_adic_condition),
    main_data_structure_sieve_bilinear_intersection_axioms_2 P k f scaled_ker_projection V ∧
    card R ≤ nR ∧ ∀ tower_one_lower_bound, ∃ auxiliary_structure_analytic_functions_and_graded_rings : ((R ⊕ X) ⊕ Fin (perturbation_weight tower_one_lower_bound) × index_type_third_coproduct → F) → p_adic_condition,
      expressible_by_small_circuit_val (sz tower_one_lower_bound) auxiliary_structure_analytic_functions_and_graded_rings ∧ (∀ x, is_sign_type_value (auxiliary_structure_analytic_functions_and_graded_rings x)) ∧
      ∀ κ, tower_one_lower_bound = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ scaled_ker_projection κ → ∀ x,
        V κ x = ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem decomposition_size_bound {P : approx_params} {k σ₁ nR z_j_not_in_T G q₀ u l Λ : ℕ} {idx_2 : Bool → ℕ} {X auxiliary_structure_hypotheses_transcendence_flatness_framework AuxiliaryDataStructure bounded_by_s_class : Type}
    [Fintype X] [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] [Fintype AuxiliaryDataStructure] [Fintype bounded_by_s_class] (e : X ≃ auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l)
    {E : (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l → F) → p_adic_condition} {f : (X → F) → p_adic_condition}
    (h : displacement_bound_condition P k σ₁ nR z_j_not_in_T G q₀ u idx_2 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (idx_2 b * (u + card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    decomposition_property_circuit_complexity_encoding_3 P k σ₁ nR idx_2 (fun b => 2 * idx_2 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (idx_2 b * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, structure_main_conditions, _, _, scaled_ker_projection, V, hV, hR, h_threshold_le_t, hS⟩ := h
  let ε : (X → F) ≃ (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX : card X = card (auxiliary_structure_hypotheses_transcendence_flatness_framework × bool_vec l) := Fintype.card_congr e
  have h_indicator_sum : card auxiliary_structure_hypotheses_transcendence_flatness_framework ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, scaled_ker_projection, fun κ x => V κ (ε x), ?_, hR, fun tower_one_lower_bound => ?_⟩
  · convert hV.option_equiv_index_type ε using 1
    funext x
    simp [ε]
  have hb := h1 tower_one_lower_bound
  obtain ⟨supported_by_K_only, hL⟩ := option_injective_embedding_into_functions (A := auxiliary_structure_hypotheses_transcendence_flatness_framework) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨matrix_to_complex, hw⟩ := option_injective_embedding_into_functions (A := structure_main_conditions) (K := Fin Λ) (by simpa using h_threshold_le_t.trans_lt h2)
  obtain ⟨monomial_inverse_map, tg, hF, -, intro_hypothesis⟩ := hS tower_one_lower_bound (Fin (idx_2 tower_one_lower_bound)) (Fin Λ) (Fin Λ) supported_by_K_only matrix_to_complex
    (idx_2 tower_one_lower_bound * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (idx_2 tower_one_lower_bound * card (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l))]) h3
  have hI : card (name_consistent_decoding.state_with_optional_step (Fin (idx_2 tower_one_lower_bound) × bounded_by_s_class) auxiliary_structure_hypotheses_transcendence_flatness_framework l) ≤ 2 ^ Λ := by
    refine (name_consistent_decoding.multilinear_index_card_bound (auxiliary_structure_hypotheses_transcendence_flatness_framework := auxiliary_structure_hypotheses_transcendence_flatness_framework) (index_data_spec := Fin (idx_2 tower_one_lower_bound)) (AuxiliaryDataStructure := AuxiliaryDataStructure) (bounded_by_s_class := bounded_by_s_class)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (idx_2 tower_one_lower_bound * u)]
  have hA : idx_2 tower_one_lower_bound * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * idx_2 tower_one_lower_bound * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.multiplicative_map_preserves_nilpotent
  refine ⟨_, degree_monotone_circuit_complexity_encoding (name_consistent_decoding.multivariate_eval e hL hw hF hI) ?_, fun x => is_sign_type_value.lift_equiv _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact name_consistent_decoding.expand_v_via_sum_product (intro_hypothesis κ hκ) (ε x)

theorem decomposition_implies_complexity_bound [Val] {P : approx_params} {k σ₁ nR T analytic_continuation_data x : ℕ} {perturbation_weight sz : Bool → ℕ} {X index_type_third_coproduct Q : Type}
    [Fintype X] [Fintype index_type_third_coproduct] [Fintype Q] {E : (index_type_third_coproduct → F) → p_adic_condition} {f : (X → F) → p_adic_condition}
    (h : decomposition_property_circuit_complexity_encoding_3 P k σ₁ nR perturbation_weight sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (analytic_continuation_data * 2 ^ T))
    (h3 : (card Q + analytic_continuation_data + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    main_hypothesis_bundle_derivation_property_equivalence P.period_domain_seminorm_axiom_bundle P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + perturbation_weight false * card index_type_third_coproduct + nR + (k + 1) * T) +
                                                           analytic_continuation_data * (sz true + perturbation_weight true * card index_type_third_coproduct + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
                                                           x * T ^ 2,
                                                           card Q * (nR + perturbation_weight false * card index_type_third_coproduct + 3 * T) + analytic_continuation_data * (nR + card X + perturbation_weight true * card index_type_third_coproduct + 3 * T)⟩
      (product_of_evaluations_circuit_complexity_encoding (T := T) (J := Q) f)
      (both (product_no_Q_index (J := Q ⊕ Fin analytic_continuation_data) (hensel_lift_structure := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (product_of_evaluations_circuit_complexity_encoding (J := Q × Fin (perturbation_weight false) ⊕ Fin analytic_continuation_data × Fin (perturbation_weight true)) E)) := by
  obtain ⟨R, _, scaled_ker_projection, V, hV, hR, h⟩ := h
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left analytic_continuation_data hR
  have tuple_x : card (bool_vec T × Fin analytic_continuation_data) = analytic_continuation_data * 2 ^ T := by simp [mul_comm]
  have hW : analytic_continuation_data ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right analytic_continuation_data (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open combined_choice_construction in
  refine ⟨bounded_pole_structure Q (Fin analytic_continuation_data) R X (Fin T ⊕ Fin T) (Fin (perturbation_weight false)) (Fin (perturbation_weight true)) index_type_third_coproduct, inferInstance,
    int_valuation (sign_to_pair finSumFinEquiv) scaled_ker_projection P.σ σ₁ R₀ R₁, bound_witness e, ?_,
    (cardinality_bound_result hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (cd_preserves_property s₀ s₁ z).ball_bounds, (cd_preserves_property s₀ s₁ z).term_soudpy⟩,
    evaluation_surjective_on_polynomial_space e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left analytic_continuation_data (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      perturbation_weight false * card index_type_third_coproduct = u, perturbation_weight true * card index_type_third_coproduct = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm analytic_continuation_data, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := bool_vec T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : bool_vec T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => is_sign_type_value.one_2.term_soudpy) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [product_of_evaluations_circuit_complexity_encoding, Fintype.prod_prod_type]
    · open combined_choice_construction in
      rw [main_counting_identity_combined_choice_construction_3 hV.1 (tuple_x ▸ h2)
        (encoding_injective_on_range _ (by rw [tuple_x, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

def sign_type_with_integer (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (approx_norm v : ℤ) - 2 ^ d)

theorem key_value_decomposition [V : Val] {period_domain_seminorm_axiom_bundle : Frame} {T i c h D₁ m d k W : ℕ} {J index_type_third_coproduct : Type} [Fintype J] [Fintype index_type_third_coproduct]
    {E : (index_type_third_coproduct → F) → p_adic_condition}
    (hE : ∀ x, p_adic_norm_formula D₁ (E x) ≤ 2 ^ m ∧ central_idempotent_structure 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ period_domain_seminorm_axiom_bundle.D)
    (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_with_integer d)) (h3 : card index_type_third_coproduct + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + period_domain_seminorm_axiom_bundle.s ≤ h) :
    main_hypothesis_bundle_derivation_property_equivalence period_domain_seminorm_axiom_bundle i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (product_of_evaluations_circuit_complexity_encoding (T := T) (J := J) E)
      (product_without_bool_split (Q := Fin W) (J := Fin (2 ^ (2 * k))) (hensel_lift_structure := Fin (k - 2)) (Kv := Fin 2)) := by
  exact sign_type_construction.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end entropy_decomposition_determinant.circuit_complexity_encoding
