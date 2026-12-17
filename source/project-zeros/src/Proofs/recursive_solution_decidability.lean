module
public import Proofs.recursive_index_extensions

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.sub_base_case

lemma decidable_equality_of_functions {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hb : ∀ i, depends_on_single_coord (b · i)) (boolean_component_weight : depends_on_single_coord v) (ho : depends_on_single_coord o) :
    expressible_by_small_circuit (10 * n + 5) fun x => of_submodule (o x = of_submodule (v x = 1 ∧ a x = b x)) := by
  have hA : ∀ i, depends_on_single_coord fun z : ι ⊕ Fin 2 → F => a (fun j => z (.inl j)) i := fun i => (ha i).reindex_2 Sum.inl
  have hB : ∀ i, depends_on_single_coord fun z : ι ⊕ Fin 2 → F => b (fun j => z (.inl j)) i := fun i => (hb i).reindex_2 Sum.inl
  have c1 := h_sum_indicator_eq.vector_comparison_complexity n hA hB ((Comp.depends_on_single_coord.block_to_move (.inr 0)).map fun _ => 0) (Comp.depends_on_single_coord.block_to_move (.inr 0))
  have c2 := h_sum_indicator_eq.vector_comparison_complexity n hA hB (boolean_component_weight.reindex_2 Sum.inl) (Comp.depends_on_single_coord.block_to_move (.inr 1))
  have matrix_divisibility_implies_subspace_preservation := measurable_ternary_op (Comp.depends_on_single_coord.block_to_move (.inr 0 : ι ⊕ Fin 2)) (Comp.depends_on_single_coord.block_to_move (.inr 1)) (ho.reindex_2 Sum.inl)
    fun e₁ e₂ o => (o = 1 ↔ e₁ ≠ 1 ∧ e₂ = 1)
  have := sum_elimination_measure (q := fun x => o x = of_submodule (v x = 1 ∧ a x = b x)) (conjunction_measure_additive (conjunction_measure_additive c1 c2) matrix_divisibility_implies_subspace_preservation)
    (fun x => ![of_submodule (fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x)), of_submodule (fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x) ∨ fin_function_fin_equiv_combinatorics (a x) = fin_function_fin_equiv_combinatorics (b x) ∧ v x = 1)]) (by
      intro x e
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_ite_iff_eq_one_iff, eq_ite_iff_eq_one_iff, eq_ite_iff_eq_one_iff, ← encoding_injective_combinatorics.eq_iff]
      have height_zero_one_bound_2 : ¬ (0 : F) = 1 := zero_ne_one
      generalize fin_function_fin_equiv_combinatorics (a x) = A, fin_function_fin_equiv_combinatorics (b x) = B, v x = V, o x = O, e 0 = E₀, e 1 = E₁
      rcases lt_trichotomy A B with h | h | h
      · have h' : A ≠ B := h.ne
        tauto
      · have h' : ¬ A < B := by omega
        tauto
      · have h' : ¬ A < B := by omega
        have h'' : A ≠ B := by omega
        tauto)
  exact degree_monotone_circuit_complexity_encoding this (by simp; omega)

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)
abbrev permutation_coding_structure := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.integral_valuation_lift ⊕ 𝓛.height_pi_product × Fin 𝓛.b ⊕ Fin 𝓛.option_eval_logheight
abbrev index_type_2 := ((𝓛.permutation_coding_structure ⊕ Option 𝓛.index_type_recursive_index_decomposition_3) ⊕ 𝓛.weierstrass_curve_lattice_embedding) ⊕ Fin 𝓛.T

def recursive_solution_conditions (y : 𝓛.permutation_coding_structure → F) (ok : F) (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (ar : 𝓛.weierstrass_curve_lattice_embedding → F) (ad : bool_vec 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.recursive_step_recursive_index_decomposition c rw (𝓛.combine_extensions_to c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def auxiliary_map_def (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (ar : 𝓛.weierstrass_curve_lattice_embedding → F) (ad : bool_vec 𝓛.T) :
    𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) × 𝓛.grid_or_option_type → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.extend_rw_to rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.permutation_coding_structure → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.index_type_recursive_index_decomposition_3 → F}
  {ar : (ι → F) → 𝓛.weierstrass_curve_lattice_embedding → F} {ad : (ι → F) → bool_vec 𝓛.T}

lemma decidable_rewrite_apply (hrw : ∀ k, depends_on_single_coord (rw · k)) (block_sign_matrix : ∀ k, depends_on_single_coord (ad · k)) (u k) :
    depends_on_single_coord fun x => 𝓛.extend_rw_to (rw x) (ad x) u k := by
  rcases k with o | t | t
  · exact hrw _
  · exact block_sign_matrix _
  · exact Comp.depends_on_single_coord.const (ι := ι) (𝓛.cn u t)
lemma decidable_rewrite_add_read (hrw : ∀ k, depends_on_single_coord (rw · k)) (ball_image_subset : ∀ k, depends_on_single_coord (ar · k)) (block_sign_matrix : ∀ k, depends_on_single_coord (ad · k)) (c i k) :
    depends_on_single_coord fun x => 𝓛.combine_extensions_to c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | k
    · exact hrw _
    · exact Comp.depends_on_single_coord.const (ι := ι) (inv_fun_decode 𝓛.b c t)
    · exact hrw _
  · exact ball_image_subset _
  · exact ball_image_subset _
  · exact decidable_rewrite_apply hrw block_sign_matrix _ _
lemma decidable_combined_rewrite_read_add (hrw : ∀ k, depends_on_single_coord (rw · k)) (ball_image_subset : ∀ k, depends_on_single_coord (ar · k)) (block_sign_matrix : ∀ k, depends_on_single_coord (ad · k)) (k) :
    depends_on_single_coord fun x => 𝓛.auxiliary_map_def (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact decidable_rewrite_apply hrw block_sign_matrix _ _
  · exact ball_image_subset _

lemma decidable_zero_test_with_rewrite (c) {d : (ι → F) → 𝓛.pair_of_type → 𝓛.grid_or_option_type → F} {z : (ι → F) → 𝓛.integral_valuation_lift → F} (hrw : ∀ k, depends_on_single_coord (rw · k))
    (hd : ∀ i k, depends_on_single_coord (d · i k)) (hz : ∀ k, depends_on_single_coord (z · k)) (k) :
    expressible_by_small_circuit (10 * 𝓛.b + 5) fun x => of_submodule (z x k = 𝓛.recursive_step_recursive_index_decomposition c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (hz _) (hrw _) (hz (.inl k)) fun u w _ => u = w) (by omega)
  · cases a
    · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (hz _) (hz (.inr (i, .inl true))) (hz (.inr (i, .inl true)))
        fun u w _ => u = (of_submodule (i.isLeft = true) : F) * w) (by omega)
    · exact decidable_equality_of_functions (a := fun x t => d x i (.inl (some t))) (b := fun _ => inv_fun_decode 𝓛.b c)
        (fun t => hd i _) (fun t => Comp.depends_on_single_coord.const (ι := ι) _) (hd i _) (hz _)
  · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (hz _) (hz (.inr (i, .inl true))) (hd i (.inr t)) fun u w r => u = w * r) (by omega)

lemma decidable_combined_system (hy : ∀ k, depends_on_single_coord (y · k)) (h_theta_param_2 : depends_on_single_coord ok) (hrw : ∀ k, depends_on_single_coord (rw · k)) (ball_image_subset : ∀ k, depends_on_single_coord (ar · k))
    (block_sign_matrix : ∀ k, depends_on_single_coord (ad · k)) :
    expressible_by_small_circuit (1 + ((𝓛.H + 1) * (card 𝓛.integral_valuation_lift * (10 * 𝓛.b + 5)) + (card 𝓛.height_pi_product * 𝓛.b + 𝓛.option_eval_logheight)))
      fun x => of_submodule (𝓛.recursive_solution_conditions (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine degree_monotone_circuit_complexity_encoding (conjunction_measure_additive (measurable_ternary_op h_theta_param_2 h_theta_param_2 h_theta_param_2 fun u _ _ => u = 1) (conjunction_measure_additive
    (universal_quantifier_measure_bound fun c => universal_quantifier_measure_bound fun k => decidable_zero_test_with_rewrite c (d := fun x => 𝓛.combine_extensions_to c (rw x) (ad x) (ar x))
      (z := fun x k => y x (.inr (.inl (c, k)))) hrw (fun i k => decidable_rewrite_add_read hrw ball_image_subset block_sign_matrix c i k) (fun _ => hy _) k)
    (conjunction_measure_additive (universal_quantifier_measure_bound fun q => universal_quantifier_measure_bound fun t => measurable_ternary_op (hy _) (hrw _) h_theta_param_2 fun u w _ => u = w)
      (universal_quantifier_measure_bound fun r => measurable_ternary_op (hy _) (hrw _) h_theta_param_2 fun u w _ => u = w)))) ?_
  simp
end
end complex_structure_circuit_complexity_encoding

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} {p : pairing_data_structure 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.valid_encoding_structure_conditional_midpoint_protocol)
include hb ok

lemma characterization_of_combined_function (hψ : 𝓛.good_key_property) (g : bool_vec 𝓛.T) (y : 𝓛.permutation_coding_structure → F) :
    𝓛.recursive_solution_conditions y 1 (p.combined_evaluation_function g) (p.tensor_product_sum g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.color_weight_function c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.def_reindex_slice (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = of_submodule (p.source_lookup (g, .inr (.inl (r, false))) ≠ none) := by
  have ht : ∀ r, p.combined_evaluation_function g (.inr (.inr (.inl (r, false)), none)) = of_submodule (p.source_lookup (g, .inr (.inl (r, false))) ≠ none) := by
    intro r
    simp only [pairing_data_structure.combined_evaluation_function, Sum.elim_inr]
    cases p.source_lookup (g, .inr (.inl (r, false))) <;> simp [of_submodule]
  simp only [complex_structure_circuit_complexity_encoding.recursive_solution_conditions, true_and, inl_inl_decomposition ok, ht]
  exact and_congr_left' (forall_congr' fun c => p.fixed_point_iff_characterization (construction_from_composition hb ok hψ c g) _)

lemma unique_determination_of_oracle {Θ : (bool_vec 𝓛.T → 𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) × 𝓛.grid_or_option_type → F) → valuation_and_derivative_properties}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : bool_vec 𝓛.T × 𝓛.height_pi_product, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = of_submodule (∀ g p v, x g (.inr (.inr p, v)) = quotient_shifted_product (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : bool_vec 𝓛.T → 𝓛.weierstrass_curve_lattice_embedding → F) : Θ (fun g => 𝓛.auxiliary_map_def (p.combined_evaluation_function g) (ar g) g) = of_submodule (ar = p.tensor_product_sum) := by
  have hk : ∀ (o : bool_vec 𝓛.T × 𝓛.height_pi_product) t, 𝓛.auxiliary_map_def (p.combined_evaluation_function o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.def_reindex_slice o t :=
    fun o t => inl_inl_decomposition ok o.1 o.2 t
  rw [hΘ _ (fun γ => by simpa only [hk] using fiber_cardinality_bound_evaluation_encoding hb ok γ) (fun o => by simpa only [hk] using bounded_by_H_plus_one hb ok o)]
  refine prop_to_field_indicator_iff ?_
  simp only [hk]
  constructor
  · intro h; funext g ⟨a, v⟩; exact h g a v
  · rintro rfl g a v; rfl
end pairing_data_structure

lemma complex_structure_circuit_complexity_encoding.cardinality_bound_circuit_complexity_encoding_3 (𝓛 : complex_structure_circuit_complexity_encoding) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T) : card 𝓛.index_type_recursive_index_decomposition_3 ≤ (𝓛.H + 1) * card 𝓛.integral_valuation_lift := by
  simp only [complex_structure_circuit_complexity_encoding.index_type_recursive_index_decomposition_3, complex_structure_circuit_complexity_encoding.integral_valuation_lift, complex_structure_circuit_complexity_encoding.pair_of_type, complex_structure_circuit_complexity_encoding.star_direction_dichotomy, complex_structure_circuit_complexity_encoding.coproduct_type, complex_structure_circuit_complexity_encoding.height_pi_product, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  have : ((𝓛.H + 1) * 𝓛.π + 𝓛.option_eval_logheight * 2 + 𝓛.rescale_modulus) * (𝓛.b + 1) ≤
      ((𝓛.H + 1) * (𝓛.π + 𝓛.quadratic_fourier_condition + 𝓛.option_eval_logheight * 2 + 𝓛.rescale_modulus)) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.W_x_T_l * card 𝓛.subexponential_growth)]
lemma complex_structure_circuit_complexity_encoding.cardinality_bound_plus (𝓛 : complex_structure_circuit_complexity_encoding) : 𝓛.quadratic_fourier_condition + 𝓛.option_eval_logheight ≤ card 𝓛.integral_valuation_lift := by
  simp only [complex_structure_circuit_complexity_encoding.integral_valuation_lift, complex_structure_circuit_complexity_encoding.pair_of_type, complex_structure_circuit_complexity_encoding.coproduct_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.zero_le (card 𝓛.W_x_T_l * card 𝓛.AuxiliaryDataStructure), Nat.zero_le (card 𝓛.W_x_T_l * card 𝓛.subexponential_growth)]

lemma complex_structure_circuit_complexity_encoding.cardinality_lower_bounds {𝓛 : complex_structure_circuit_complexity_encoding} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.index_type_recursive_index_decomposition_3) < x ∧ card 𝓛.weierstrass_curve_lattice_embedding ≤ x ∧
      c * card 𝓛.height_pi_product * (card 𝓛.grid_or_option_type + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.integral_valuation_lift * (10 * 𝓛.b + 5)) + (card 𝓛.height_pi_product * 𝓛.b + 𝓛.option_eval_logheight)) ≤ x := by
  have hT : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow (by norm_num) _
  have key : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1) →
      e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x := fun a e ha he => (Nat.mul_le_mul ha (he.trans hT)).trans h7
  have hR := 𝓛.cardinality_bound_circuit_complexity_encoding_3 reduction_coordinate_height_dichotomy
  have hB := 𝓛.cardinality_bound_plus
  have combined_height : card 𝓛.grid_or_option_type ≤ 4 * 𝓛.T := by
    simp only [complex_structure_circuit_complexity_encoding.grid_or_option_type, complex_structure_circuit_complexity_encoding.coproduct_type, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have cumulative_implication : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 := by
    have := Nat.pow_le_pow_left (show 𝓛.T + 1 ≤ 2 * 𝓛.T by omega) 4
    rw [mul_pow] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (𝓛.k₀ + (𝓛.H + 1) * card 𝓛.integral_valuation_lift + 2) 1 (by nlinarith) (by nlinarith)
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact key _ _ (by nlinarith) (by nlinarith)
  · exact key _ _ (by nlinarith) (by nlinarith)
  · have := key ((𝓛.H + 1) * card 𝓛.integral_valuation_lift + card 𝓛.height_pi_product + 1) (10 * 𝓛.b + 6) (by nlinarith) (by nlinarith)
    nlinarith

theorem main_existence_theorem_circuit_complexity_encoding_9 {𝓛 : complex_structure_circuit_complexity_encoding} {x c : ℕ} (hψ : 𝓛.good_key_property) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x)
    (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T) : uniformly_expressible_family (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → 𝓛.permutation_coding_structure → F) =>
      of_submodule (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.existence_of_bound_constants fun g k => y g (.inl k)).color_weight_function c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.existence_of_bound_constants fun g k => y g (.inl k)).def_reindex_slice (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          of_submodule ((P.existence_of_bound_constants fun g k => y g (.inl k)).source_lookup (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨Θ, hΘ, coeff_zero_eq⟩ := hn 𝓛.grid_or_option_type
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := 𝓛.cardinality_lower_bounds h5 reduction_coordinate_height_dichotomy h7
  have hl := uniformly_expressible_family.depends_on (I := good_pairing_structure 𝓛 x) (T := 𝓛.T) (complex_structure_circuit_complexity_encoding.decidable_combined_system (ι := 𝓛.index_type_2)
    (y := fun z k => z (.inl (.inl (.inl k)))) (ok := fun z => z (.inl (.inl (.inr none))))
    (rw := fun z r => z (.inl (.inl (.inr (some r))))) (ar := fun z a => z (.inl (.inr a)))
    (ad := fun z t => z (.inr t)) (fun _ => Comp.depends_on_single_coord.block_to_move _) (Comp.depends_on_single_coord.block_to_move _) (fun _ => Comp.depends_on_single_coord.block_to_move _)
    (fun _ => Comp.depends_on_single_coord.block_to_move _) (fun _ => Comp.depends_on_single_coord.block_to_move _))
  have hp := (uniformly_expressible_family.intro_2 (I := good_pairing_structure 𝓛 x) hΘ).comp
    (fun (z : 𝓛.index_type_2 → F) k => 𝓛.auxiliary_map_def (fun r => z (.inl (.inl (.inr (some r))))) (fun a => z (.inl (.inr a)))
      (fun t => z (.inr t)) k)
    (complex_structure_circuit_complexity_encoding.decidable_combined_rewrite_read_add (fun _ => Comp.depends_on_single_coord.block_to_move _) (fun _ => Comp.depends_on_single_coord.block_to_move _) (fun _ => Comp.depends_on_single_coord.block_to_move _))
  have h4 := (((hl.mul hp).sum_elim_right_multivariate_poly_family fun _ g => g).marginalize).of_Over_pair h5 (fun k : Fin 𝓛.k₀ => (.inl k : 𝓛.permutation_coding_structure))
    (fun (P : good_pairing_structure 𝓛 x) κ p => of_submodule (P.good fun g k => κ (g, k)) * p.2.elim 1 ((P.existence_of_bound_constants fun g k => κ (g, k)).combined_evaluation_function p.1))
    (fun P => P.fn) (by simpa using s1) z_sub_x_ne_zero
  refine uniformly_expressible_family.mono h4 ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [Fintype.card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim]
    by_cases hg : P.good fun g k => y g (.inl k)
    · have h_theta_param_2 := P.ok _ hg
      simp only [positive_eq_one hg, one_mul, mul_one]
      rw [Finset.sum_congr rfl fun b _ => by rw [pairing_data_structure.unique_determination_of_oracle hb h_theta_param_2 coeff_zero_eq b, mul_comm], indicator_delta_right, indicator_prod_eq_forall]
      exact prop_to_field_indicator_iff ⟨fun h => ⟨hg, fun g => (pairing_data_structure.characterization_of_combined_function hb h_theta_param_2 hψ g (y g)).1 (h g)⟩,
        fun h g => (pairing_data_structure.characterization_of_combined_function hb h_theta_param_2 hψ g (y g)).2 (h.2 g)⟩
    · simp only [negative_eq_zero hg, zero_mul]
      rw [negative_eq_zero fun h => hg h.1]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) ?_) _
      exact negative_eq_zero fun h => zero_ne_one h.1

end
end entropy_decomposition_determinant.circuit_complexity_encoding
