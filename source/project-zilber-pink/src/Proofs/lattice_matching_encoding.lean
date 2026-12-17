module
public import Proofs.option_embedding_injective
import Proofs.permutation_sum_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {auxiliary_structure_hypotheses_transcendence_flatness_framework structure_main_conditions structure_equiv_lift ι : Type} [Fintype structure_main_conditions] [Fintype structure_equiv_lift]

lemma permutation_invariance_of_relation_lattice_matching_encoding_3 {index_data_spec AuxiliaryDataStructure bounded_by_s_class : Type} [Fintype index_data_spec] {l : ℕ} {E : (AuxiliaryDataStructure ⊕ bounded_by_s_class × bool_vec l → F) → p_adic_condition} {monomial_inverse_map : index_data_spec → AuxiliaryDataStructure → F}
    {tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)} {v : (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula l) → p_adic_condition} (h : tensor_decomposition_property_circuit_complexity_encoding E monomial_inverse_map tg v) (τ : Equiv.Perm index_data_spec) :
    tensor_decomposition_property_circuit_complexity_encoding E (fun j => monomial_inverse_map (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : index_data_spec × bounded_by_s_class → Prop, (∃! s : index_data_spec × bounded_by_s_class, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl bounded_by_s_class)) fun _ => Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t =>
    (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o => (hu _).2 (h1 o), fun t => ?_, fun x => ?_⟩
  · rcases h2 t with h | h
    · exact .inl fun b => (hu _).2 (h b)
    · exact .inr fun b => (hn _).2 (h b)
  · rw [h3 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hn]
    congr 1
    exact (Equiv.prod_comp τ _).symm

variable {ν : auxiliary_structure_hypotheses_transcendence_flatness_framework ≃ monotone_predicate_le 𝓛} {matrix_to_complex : Option structure_main_conditions ↪ (Option structure_equiv_lift → F)} {hypothesis_structure_nonzero_weights : (ι → F) → Prop}
  {monomial_inverse_map : (ι → F) → 𝓛.index_data_spec → 𝓛.AuxiliaryDataStructure → F} {tg : (ι → F) → 𝓛.index_data_spec → 𝓛.bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)}
  {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition} {v : (ι → F) → (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula (𝓛.l + 1)) → p_adic_condition} {s N q σ : ℕ}

lemma permuted_weighted_sum_bound (hF : bracket_structure s fun x => tensor_eval_helper (option_embedding_into_bool_sum_field ν) matrix_to_complex (monomial_inverse_map x) (tg x)) (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card structure_equiv_lift + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.index_data_spec,
    bracket_structure (s + N * q ^ 50) (fun x => tensor_eval_helper (option_embedding_into_bool_sum_field ν) matrix_to_complex (fun j => monomial_inverse_map x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt (fun s => option_to_f ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => option_to_f ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.bounded_by_s_class := by
  have six_fifths_q_le_pow5 : 10 ^ 5 ≤ q := by omega
  have q_map_sigma_eq : σ ≤ q := by omega
  have hR : card 𝓛.index_data_spec * card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit)) ≤ N * q := h1.conditional_field_construction (by omega)
  let ac : 𝓛.bounded_by_s_class ↪ 𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let swap_flag : (bool_vec 𝓛.T × 𝓛.W_x_T_l) × Fin (𝓛.H + 1) ≃ 𝓛.index_data_spec :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := bracket_structure.permutation_sum_and_complexity_bound (q := q ^ 2) swap_flag ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (tensor_eval_helper (option_embedding_into_bool_sum_field ν) matrix_to_complex (monomial_inverse_map x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have h_pow_le_pow_37 : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have lower_bound_9 : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at h_pow_le_pow_37 lower_bound_9
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ h_pow_le_pow_37
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (tensor_eval_helper (option_embedding_into_bool_sum_field ν) matrix_to_complex (monomial_inverse_map x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (tensor_eval_helper (option_embedding_into_bool_sum_field ν) matrix_to_complex (monomial_inverse_map x) (tg x)))
      (fun p => wt fun s => option_to_f ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem existence_of_structured_assignment (c0 : matrix_to_complex none = 0) (c1 : ∀ t, matrix_to_complex (some t) none = 1)
    (hF : bracket_structure s fun x => tensor_eval_helper (option_embedding_into_bool_sum_field ν) matrix_to_complex (monomial_inverse_map x) (tg x)) (hw : ∀ x, hypothesis_structure_nonzero_weights x → tensor_decomposition_property_circuit_complexity_encoding E (monomial_inverse_map x) (tg x) (v x))
    (hc : ∀ x, hypothesis_structure_nonzero_weights x → #{p : 𝓛.index_data_spec × 𝓛.bounded_by_s_class | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.triangular_group_structure * 2 ^ 𝓛.T)
    (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card structure_equiv_lift + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.bounded_by_s_class ≤ 2 ^ 𝓛.T) : ∃ existence_of_bound_constants : (ι → F) → pairing_data_structure 𝓛,
    (∀ x, hypothesis_structure_nonzero_weights x → (existence_of_bound_constants x).base_change_data ∧ ∀ w, (existence_of_bound_constants x).val E w = v x fun o => w (ν o)) ∧
    encoding_exists hypothesis_structure_nonzero_weights (s + N * q ^ 50 + N * q ^ 100) fun x (y : bool_vec 𝓛.T × Option _) => y.2.elim 1 ((existence_of_bound_constants x).property_analytic_covering y.1) := by
  obtain ⟨τ, pow_ne_zero_3, h_u_exists_4⟩ := permuted_weighted_sum_bound hF h1 h2 (by omega)
  have hw' : ∀ x, hypothesis_structure_nonzero_weights x → tensor_decomposition_property_circuit_complexity_encoding E (fun j => monomial_inverse_map x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => permutation_invariance_of_relation_lattice_matching_encoding_3 (hw x hx) (τ x)
  have hc' : ∀ x, hypothesis_structure_nonzero_weights x → #{p : 𝓛.index_data_spec × 𝓛.bounded_by_s_class | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.triangular_group_structure * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => build_matching ν (extract_option_from_tag fun j => tg x (τ x j)) (fun j => monomial_inverse_map x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 pow_ne_zero_3 hc' h1 h2' h3⟩
  have ho := tagging_property_under_cardinality (hw' x hx) (hc' x hx)
  exact ⟨inverse_map_property_under_cardinality_and_sum_bounds ho (hw' x hx) h4 (h_u_exists_4 x), val_evaluation_formula ho (hw' x hx)⟩

def equiv_product_swap (𝓛 : complex_structure_circuit_complexity_encoding) : 𝓛.transcendental_witness × bool_vec 𝓛.T' ≃ monotone_predicate_le 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def feasible_set_def (𝓛 : complex_structure_circuit_complexity_encoding) : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) ≃ (Unit → 𝓛.transcendental_witness × bool_vec 𝓛.T' → boolean_formula (𝓛.l + 1)) where
  toFun y _ o := 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [complex_structure_circuit_complexity_encoding.reindex_fn, equiv_product_swap]
  right_inv w := by funext _ o j; simp [complex_structure_circuit_complexity_encoding.reindex_fn, equiv_product_swap]

lemma polynomial_evaluation_bound_lattice_matching_encoding {P : approx_params} {k : ℕ} {R : Type} [Fintype R] {scaled_ker_projection : R → Option (ℕ × Bool)}
    {f : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition} {V : (R → F) → (𝓛.transcendental_witness × bool_vec 𝓛.T' → boolean_formula (𝓛.l + 1)) → p_adic_condition}
    (h : main_data_structure_sieve_bilinear_intersection_axioms_2 P k (fun w : 𝓛.transcendental_witness × bool_vec 𝓛.T' → boolean_formula (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) scaled_ker_projection V) (hQ : 1 ≤ P.Q) (e : R ↪ bool_vec 𝓛.T × Fin 𝓛.k₀)
    (L : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition) (h1 : ∀ y, central_idempotent_structure 0 P.i₀ (L y)) (h2 : ∑ y, p_adic_norm_formula P.period_domain_seminorm_axiom_bundle.D (L y) ≤ 2 ^ P.c) :
    approx_mod_integer (2 * k / 2 ^ P.period_domain_seminorm_axiom_bundle.s) (phi_from_scaled P.period_domain_seminorm_axiom_bundle.H P.i₀ (∑ y, L y * f y)) (phi_from_scaled P.period_domain_seminorm_axiom_bundle.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F, lift_equiv ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ scaled_ker_projection fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o))) := by
  set W := feasible_set_def 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => p_adic_norm_formula P.period_domain_seminorm_axiom_bundle.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.transcendental_witness × bool_vec 𝓛.T' → boolean_formula (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F, lift_equiv ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ scaled_ker_projection fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)) =
      ∑ κ : Unit → R → F, lift_equiv (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← prop_to_field_indicator_mul, mul_assoc]
    rw [sum_extend_by_default (0 : F) e e.injective (fun κ => lift_equiv (bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ scaled_ker_projection κ) * V κ fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds]
    exact .inl rfl
  have g_inverse_lipschitz : (∑ y, L y * ∑ κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F, lift_equiv ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ scaled_ker_projection fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, lift_equiv (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, g_inverse_lipschitz]
  exact H

lemma height_correction_term_height_correction_bilinear_congruence {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.triangular_group_structure + 𝓛.semiconj_map +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ integer_matrix_height_bounds 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.index_data_spec * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.index_data_spec = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.W_x_T_l) := by simp [complex_structure_circuit_complexity_encoding.index_data_spec, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold integer_matrix_height_bounds
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.triangular_group_structure + 𝓛.semiconj_map + (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.W_x_T_l) * (card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.triangular_group_structure + 𝓛.semiconj_map + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.W_x_T_l * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.triangular_group_structure + 𝓛.semiconj_map + (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.W_x_T_l) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.triangular_group_structure + 𝓛.semiconj_map +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) + 1)) := by ring
    omega

lemma power_of_two_upper_bounds {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hA1 : 1 ≤ A := by omega
  have integral_valued_implies_bounded_denominator : 0 < q ^ 1030 := by positivity
  have h_eq_q : q ^ 1 ≤ q ^ 1030 := pow_le_pow_right₀ hq (by norm_num)
  rw [pow_one] at h_eq_q
  have h_transpose_eq : A * q ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ h_eq_q) h
  have hA2 : A ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_transpose_eq
  have norm_inv_two_rat_le_one : q ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h_transpose_eq
  have hT : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have e1 : 2 ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by ring
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_comm A, mul_assoc]; gcongr
  · rw [e2]; gcongr
  · rw [e1]; nlinarith
  · nlinarith

lemma polynomial_degree_bound_lattice_matching_encoding {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have integral_valued_implies_bounded_denominator : 1 ≤ q := by omega
  have p1 : q ^ 1 ≤ q ^ 1020 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  rw [pow_one] at p1
  have h_pow_le_pow_13 : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  have pow_le_pow_bound_3 : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  have w_pow_le_pow : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  rw [pow_one] at w_pow_le_pow
  have h_w_pos_2 : 1000 ≤ q ^ 10 := le_trans hq w_pow_le_pow
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have h_pow_le_9 : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_pow_le_pow_13
  have nq_pow_le : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ pow_le_pow_bound_3
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have analytic_range_cont : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ h_w_pos_2
  omega

end lattice_matching_encoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding
