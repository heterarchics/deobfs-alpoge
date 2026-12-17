module

public import Proofs.option_embedding_injection
import Proofs.sorted_perm_weighted_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.valuation_trivial

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {option_bool_fin_pair_type option_bool_fin_sum_type diagram_energy_bounds ι : Type} [Fintype option_bool_fin_sum_type] [Fintype diagram_energy_bounds]

lemma permutation_invariance_of_relation_lattice_matching_encoding_2 {source_index_type AuxiliaryDataStructure subexponential_growth : Type} [Fintype source_index_type] {l : ℕ} {E : (AuxiliaryDataStructure ⊕ subexponential_growth × bool_vec l → F) → nnreal_weighted_index} {val_le_sup : source_index_type → AuxiliaryDataStructure → F}
    {tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)} {v : (option_bool_fin_pair_type → boolean_formula l) → nnreal_weighted_index} (h : consistency_condition_circuit_complexity_encoding E val_le_sup tg v) (τ : Equiv.Perm source_index_type) :
    consistency_condition_circuit_complexity_encoding E (fun j => val_le_sup (τ j)) (fun j => tg (τ j)) v := by
  have u : ∀ z, (∃! s : source_index_type × subexponential_growth, tg s.1 s.2 = z) → ∃! s : source_index_type × subexponential_growth, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl subexponential_growth)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (val_le_sup j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma cardinality_invariant_under_perm {source_index_type subexponential_growth : Type} [Fintype source_index_type] [Fintype subexponential_growth] (tg : source_index_type → subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool))
    (τ : Equiv.Perm source_index_type) : #{s : source_index_type × subexponential_growth | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : source_index_type × subexponential_growth | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl subexponential_growth)) fun s => by simp

variable {ν : option_bool_fin_pair_type ≃ submodule_predicate_via_naturals 𝓛} {option_indexed_sequence : Option option_bool_fin_sum_type ↪ (Option diagram_energy_bounds → F)} {nonzero_c4_c6 : (ι → F) → Prop}
  {val_le_sup : (ι → F) → 𝓛.source_index_type → 𝓛.AuxiliaryDataStructure → F} {tg : (ι → F) → 𝓛.source_index_type → 𝓛.subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)}
  {E : (𝓛.index_type_third_coproduct → F) → nnreal_weighted_index} {v : (ι → F) → (option_bool_fin_pair_type → boolean_formula (𝓛.l + 1)) → nnreal_weighted_index} {s N q σ : ℕ}

lemma exists_permutation_with_weight_bound (hF : transcendental_extension_class_valuation_derivation_degree s fun x => eval_weighted_pair (option_embedding_into_bool_sum_field ν) option_indexed_sequence (val_le_sup x) (tg x)) (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card diagram_energy_bounds + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.source_index_type,
    transcendental_extension_class_valuation_derivation_degree (s + N * q ^ 50) (fun x => eval_weighted_pair (option_embedding_into_bool_sum_field ν) option_indexed_sequence (fun j => val_le_sup x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt (fun s => option_to_f ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => option_to_f ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.subexponential_growth := by
  have hr := h1.pair_elimination_map (diagram_energy_bounds := diagram_energy_bounds) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := transcendental_extension_class_valuation_derivation_degree.sorted_perm_weighted_bound (q := q ^ 2)
    ((Equiv.prodAssoc (bool_vec 𝓛.T) 𝓛.W_x_T_l (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (sign_order_encard_bounds := 𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (eval_weighted_pair (option_embedding_into_bool_sum_field ν) option_indexed_sequence (val_le_sup x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (eval_weighted_pair (option_embedding_into_bool_sum_field ν) option_indexed_sequence (val_le_sup x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => option_to_f ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem main_construction_theorem_lattice_matching_encoding (c0 : option_indexed_sequence none = 0) (c1 : ∀ t, option_indexed_sequence (some t) none = 1)
    (hF : transcendental_extension_class_valuation_derivation_degree s fun x => eval_weighted_pair (option_embedding_into_bool_sum_field ν) option_indexed_sequence (val_le_sup x) (tg x)) (hw : ∀ x, nonzero_c4_c6 x → consistency_condition_circuit_complexity_encoding E (val_le_sup x) (tg x) (v x))
    (hc : ∀ x, nonzero_c4_c6 x → #{p : 𝓛.source_index_type × 𝓛.subexponential_growth | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.option_eval_logheight * 2 ^ 𝓛.T)
    (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card diagram_energy_bounds + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.subexponential_growth ≤ 2 ^ 𝓛.T) : ∃ existence_of_encoding_with_bounds : (ι → F) → pairing_data_structure 𝓛,
    (∀ x, nonzero_c4_c6 x → (existence_of_encoding_with_bounds x).valid_encoding_structure_conditional_midpoint_protocol ∧ ∀ w, (existence_of_encoding_with_bounds x).val E w = v x fun o => w (ν o)) ∧
    encoding_exists nonzero_c4_c6 (s + N * q ^ 50 + N * q ^ 100) fun x (y : bool_vec 𝓛.T × Option _) => y.2.elim 1 ((existence_of_encoding_with_bounds x).combined_evaluation_function y.1) := by
  obtain ⟨τ, t1, t2⟩ := exists_permutation_with_weight_bound hF h1 h2 (by omega)
  have hw' := fun x hx => permutation_invariance_of_relation_lattice_matching_encoding_2 (hw x hx) (τ x)
  have hc' := fun x hx => (cardinality_invariant_under_perm (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => extract_option_satisfies_property (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨main_bound_under_hypotheses_lattice_matching_encoding (ho x hx) (hw' x hx) h4 (t2 x), val_evaluation (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

def equiv_product_swap (𝓛 : complex_structure_circuit_complexity_encoding) : 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' ≃ submodule_predicate_via_naturals 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def feasible_set_def (𝓛 : complex_structure_circuit_complexity_encoding) : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) ≃ (Unit → 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → boolean_formula (𝓛.l + 1)) where
  toFun y _ o := 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [complex_structure_circuit_complexity_encoding.reindex_fn, equiv_product_swap]
  right_inv w := by funext _ o j; simp [complex_structure_circuit_complexity_encoding.reindex_fn, equiv_product_swap]

lemma polynomial_method_key_inequality {P : approx_params} {k : ℕ} {R : Type} [Fintype R] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)}
    {f : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → nnreal_weighted_index} {V : (R → F) → (𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → boolean_formula (𝓛.l + 1)) → nnreal_weighted_index}
    (h : main_data_structure_sieve_bilinear_intersection_axioms_2 P k (fun w : 𝓛.place_type_measure_minkowski_constructions × bool_vec 𝓛.T' → boolean_formula (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) approximation_step_frobenius_approximation_convergence V) (hQ : 1 ≤ P.Q) (e : R ↪ bool_vec 𝓛.T × Fin 𝓛.k₀)
    (L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → nnreal_weighted_index) (h1 : ∀ y, support_in_range 0 P.i₀ (L y)) (h2 : ∑ y, poly_resultant P.dual_pair_separation.D (L y) ≤ 2 ^ P.c) :
    approx_mod_integer (2 * k / 2 ^ P.dual_pair_separation.s) (eval_with_bound P.dual_pair_separation.H P.i₀ (∑ y, L y * f y)) (eval_with_bound P.dual_pair_separation.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F, is_unit_of_is_unit_submodule ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ approximation_step_frobenius_approximation_convergence fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o))) := by
  have H := h.2 Unit (by simpa) (fun w => L ((feasible_set_def 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(feasible_set_def 𝓛).symm.sum_comp fun y => poly_resultant P.dual_pair_separation.D (L y)])
  rw [← (feasible_set_def 𝓛).sum_comp, ← (feasible_set_def 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((feasible_set_def 𝓛).left_inv y).symm
  simp only [← prop_to_field_indicator_mul, mul_assoc]
  rw [sum_extend_by_default 0 e e.injective fun κ => is_unit_of_is_unit_submodule (bounded_approximation_arrays.good_function_structure_probabilistic_independence_bounds P.σ approximation_step_frobenius_approximation_convergence κ) * V κ fun o => 𝓛.reindex_fn y (equiv_product_swap 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma height_correction_term_height_correction_bilinear_congruence {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.semiconj_map +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.W_x_T_l * (u + card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ integer_matrix_height_bounds 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.source_index_type * u ≤ A * 2 ^ 𝓛.T := by
  have power_of_two_bound_approximation_framework : card 𝓛.source_index_type = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.W_x_T_l) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.option_eval_logheight + 𝓛.semiconj_map + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.W_x_T_l * u +
      (𝓛.H + 1) * card 𝓛.W_x_T_l * (card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [integer_matrix_height_bounds, power_of_two_bound_approximation_framework, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [power_of_two_bound_approximation_framework, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma power_of_two_bounds {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have h_a_le_bound : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans h_a_le_bound
  have norm_inv_two_rat_le_one : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans h_a_le_bound
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, norm_inv_two_rat_le_one.trans (pow_two_mono_sorting_network_permutation_bounds (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma cardinality_upper_bound_lattice_matching_encoding {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end lattice_matching_encoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding
