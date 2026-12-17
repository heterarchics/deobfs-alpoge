module
public import Proofs.option_embedding_injective
import Proofs.permutation_sum_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.sub_base_case

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {option_bool_fin_pair_type option_bool_fin_sum_type diagram_energy_bounds ι : Type} [Fintype option_bool_fin_sum_type] [Fintype diagram_energy_bounds]

lemma permutation_invariance_of_relation_lattice_matching_encoding_3 {source_index_type AuxiliaryDataStructure subexponential_growth : Type} [Fintype source_index_type] {l : ℕ} {E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → valuation_and_derivative_properties} {val_le_sup : source_index_type → AuxiliaryDataStructure → F}
    {tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)} {v : (option_bool_fin_pair_type → polynomial_function l) → valuation_and_derivative_properties} (h : tensor_decomposition_property_circuit_complexity_encoding E val_le_sup tg v) (τ : Equiv.Perm source_index_type) :
    tensor_decomposition_property_circuit_complexity_encoding E (fun j => val_le_sup (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : source_index_type × subexponential_growth → Prop, (∃! s : source_index_type × subexponential_growth, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl subexponential_growth)) fun _ => Iff.rfl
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

variable {ν : option_bool_fin_pair_type ≃ tendsto_to_zero_transverse_tendsto 𝓛} {mk_renaming_perm : Option option_bool_fin_sum_type ↪ (Option diagram_energy_bounds → F)} {quadruple_with_auxiliary_type : (ι → F) → Prop}
  {val_le_sup : (ι → F) → 𝓛.source_index_type → 𝓛.AuxiliaryDataStructure → F} {tg : (ι → F) → 𝓛.source_index_type → 𝓛.subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)}
  {E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties} {v : (ι → F) → (option_bool_fin_pair_type → polynomial_function (𝓛.l + 1)) → valuation_and_derivative_properties} {s N q σ : ℕ}

lemma permuted_weighted_sum_bound (hF : expressible_with_equality_constraint s fun x => tensor_eval_helper (option_embedding_into_bool_sum_field ν) mk_renaming_perm (val_le_sup x) (tg x)) (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card diagram_energy_bounds + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.source_index_type,
    expressible_with_equality_constraint (s + N * q ^ 50) (fun x => tensor_eval_helper (option_embedding_into_bool_sum_field ν) mk_renaming_perm (fun j => val_le_sup x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt (fun s => option_to_f ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => option_to_f ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.subexponential_growth := by
  have six_fifths_q_le_pow5 : 10 ^ 5 ≤ q := by omega
  have q_map_sigma_eq : σ ≤ q := by omega
  have hR : card 𝓛.source_index_type * card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit)) ≤ N * q := h1.conditional_field_construction (by omega)
  let ac : 𝓛.subexponential_growth ↪ 𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let swap_flag : (bool_vec 𝓛.T × 𝓛.W_x_T_l) × Fin (𝓛.H + 1) ≃ 𝓛.source_index_type :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := expressible_with_equality_constraint.permutation_sum_and_complexity_bound (q := q ^ 2) swap_flag ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (tensor_eval_helper (option_embedding_into_bool_sum_field ν) mk_renaming_perm (val_le_sup x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have h_pow_le_pow_61 : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have lower_bound_9 : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at h_pow_le_pow_61 lower_bound_9
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ h_pow_le_pow_61
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (tensor_eval_helper (option_embedding_into_bool_sum_field ν) mk_renaming_perm (val_le_sup x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (tensor_eval_helper (option_embedding_into_bool_sum_field ν) mk_renaming_perm (val_le_sup x) (tg x)))
      (fun p => wt fun s => option_to_f ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem existence_of_structured_assignment (c0 : mk_renaming_perm none = 0) (c1 : ∀ t, mk_renaming_perm (some t) none = 1)
    (hF : expressible_with_equality_constraint s fun x => tensor_eval_helper (option_embedding_into_bool_sum_field ν) mk_renaming_perm (val_le_sup x) (tg x)) (hw : ∀ x, quadruple_with_auxiliary_type x → tensor_decomposition_property_circuit_complexity_encoding E (val_le_sup x) (tg x) (v x))
    (hc : ∀ x, quadruple_with_auxiliary_type x → #{p : 𝓛.source_index_type × 𝓛.subexponential_growth | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.option_eval_logheight * 2 ^ 𝓛.T)
    (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card diagram_energy_bounds + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.subexponential_growth ≤ 2 ^ 𝓛.T) : ∃ existence_of_bound_constants : (ι → F) → pairing_data_structure 𝓛,
    (∀ x, quadruple_with_auxiliary_type x → (existence_of_bound_constants x).valid_encoding_structure_conditional_midpoint_protocol ∧ ∀ w, (existence_of_bound_constants x).val E w = v x fun o => w (ν o)) ∧
    encoding_exists quadruple_with_auxiliary_type (s + N * q ^ 50 + N * q ^ 100) fun x (y : bool_vec 𝓛.T × Option _) => y.2.elim 1 ((existence_of_bound_constants x).combined_evaluation_function y.1) := by
  obtain ⟨τ, pow_ne_zero_2, h_u_exists_4⟩ := permuted_weighted_sum_bound hF h1 h2 (by omega)
  have hw' : ∀ x, quadruple_with_auxiliary_type x → tensor_decomposition_property_circuit_complexity_encoding E (fun j => val_le_sup x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => permutation_invariance_of_relation_lattice_matching_encoding_3 (hw x hx) (τ x)
  have hc' : ∀ x, quadruple_with_auxiliary_type x → #{p : 𝓛.source_index_type × 𝓛.subexponential_growth | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.option_eval_logheight * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => build_matching ν (extract_option_from_tag fun j => tg x (τ x j)) (fun j => val_le_sup x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 pow_ne_zero_2 hc' h1 h2' h3⟩
  have ho := tagging_property_under_cardinality (hw' x hx) (hc' x hx)
  exact ⟨inverse_map_property_under_cardinality_and_sum_bounds ho (hw' x hx) h4 (h_u_exists_4 x), val_evaluation_formula ho (hw' x hx)⟩

def equiv_product_swap (𝓛 : complex_structure_circuit_complexity_encoding) : 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' ≃ tendsto_to_zero_transverse_tendsto 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def feasible_set_def (𝓛 : complex_structure_circuit_complexity_encoding) : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) ≃ (Unit → 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → polynomial_function (𝓛.l + 1)) where
  toFun y _ o := 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [complex_structure_circuit_complexity_encoding.reindex_fn, equiv_product_swap]
  right_inv w := by funext _ o j; simp [complex_structure_circuit_complexity_encoding.reindex_fn, equiv_product_swap]

lemma polynomial_evaluation_bound_lattice_matching_encoding {P : approx_params} {k : ℕ} {R : Type} [Fintype R] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)}
    {f : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties} {V : (R → F) → (𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → polynomial_function (𝓛.l + 1)) → valuation_and_derivative_properties}
    (h : constraint_satisfaction_property P k (fun w : 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → polynomial_function (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) approximation_step_frobenius_approximation_convergence V) (hQ : 1 ≤ P.Q) (e : R ↪ bool_vec 𝓛.T × Fin 𝓛.k₀)
    (L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties) (h1 : ∀ y, support_in_range 0 P.i₀ (L y)) (h2 : ∑ y, norm_from_origin P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L y) ≤ 2 ^ P.c) :
    approx_mod_integer (2 * k / 2 ^ P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (phi_from_scaled P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H P.i₀ (∑ y, L y * f y)) (phi_from_scaled P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F, of_submodule ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ approximation_step_frobenius_approximation_convergence fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o))) := by
  set W := feasible_set_def 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => norm_from_origin P.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → polynomial_function (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F, of_submodule ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ approximation_step_frobenius_approximation_convergence fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)) =
      ∑ κ : Unit → R → F, of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← prop_to_field_indicator_mul, mul_assoc]
    rw [sum_extend_by_default (0 : F) e e.injective (fun κ => of_submodule (bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ approximation_step_frobenius_approximation_convergence κ) * V κ fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds]
    exact .inl rfl
  have eval_rename_sum_inr_eq_aeval_map : (∑ y, L y * ∑ κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F, of_submodule ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ approximation_step_frobenius_approximation_convergence fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, eval_rename_sum_inr_eq_aeval_map]
  exact H

lemma lower_bound_and_cardinality_inequalities {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.rescale_modulus +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ integer_matrix_height_bounds 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.source_index_type * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.source_index_type = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.W_x_T_l) := by simp [complex_structure_circuit_complexity_encoding.source_index_type, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold integer_matrix_height_bounds
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.rescale_modulus + (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.W_x_T_l) * (card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.option_eval_logheight + 𝓛.rescale_modulus + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.W_x_T_l * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.rescale_modulus + (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.W_x_T_l) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.rescale_modulus +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1)) := by ring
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
  have h_pow_le_pow_17 : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  have pow_le_pow_bound_2 : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  have w_pow_le_pow : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  rw [pow_one] at w_pow_le_pow
  have h_w_pos : 1000 ≤ q ^ 10 := le_trans hq w_pow_le_pow
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have h_pow_le_12 : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_pow_le_pow_17
  have nq_pow_le : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ pow_le_pow_bound_2
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have analytic_range_cont : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ h_w_pos
  omega

end lattice_matching_encoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding
