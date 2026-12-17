module

public import Proofs.circuit_complexity_encoding_2
public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multi_step_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
variable {𝓛 : complex_structure_circuit_complexity_encoding}

abbrev delta_function_type (𝓛 : complex_structure_circuit_complexity_encoding) := bool_vec 𝓛.T → bool_vec (𝓛.l + 1) × Fin 𝓛.semiconj_map → F

def extract_from_word (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else neg_twice_imag_part) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def feasible_set_def (δ : delta_function_type 𝓛) (a : bool_vec 𝓛.T × Fin 𝓛.semiconj_map) : boolean_formula (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma delta_extension_reindex_agreement (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) : (fun a => 𝓛.reindex_fn (extract_from_word δ xl neg_twice_imag_part) (a.1, .inr a.2)) = feasible_set_def δ := rfl

lemma selector_eval_at_zero (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) (s : F) : 𝓛.pair_of_fin2 s (extract_from_word δ xl neg_twice_imag_part) = if s = 0 then xl else neg_twice_imag_part := by
  funext g p
  simp [complex_structure_circuit_complexity_encoding.pair_of_fin2, complex_structure_circuit_complexity_encoding.reindex_fn, extract_from_word]

def residue_map_valuation_subring (x : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) : Prop :=
  ∀ g (p : bool_vec (𝓛.l + 1) × 𝓛.height_pi_product), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma selector_independent_iff_eq (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) : residue_map_valuation_subring (extract_from_word δ xl neg_twice_imag_part) ↔ xl = neg_twice_imag_part := by
  have ht : ∀ j : bool_vec (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : bool_vec (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [extract_from_word, ht] using this
  · rintro rfl g p
    simp [extract_from_word, ht]

lemma cardinality_bound_exists : @expressible_by_small_shifted_circuit Val.valuation_trivial _ _ (card 𝓛.place_type_measure_minkowski_constructions) fun x : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F => ite_one_zero (residue_map_valuation_subring x) := by
  let _ := Val.valuation_trivial
  refine complexity_monotone_extension (product_shift_low_complexity (measurable_forall fun p : bool_vec (𝓛.l + 1) × 𝓛.height_pi_product =>
    measurable_ternary_op (depends_on_single_coord.block_to_move (0, (p.1, .inl p.2))) (depends_on_single_coord.block_to_move (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (depends_on_single_coord.block_to_move (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_ite_eq_ite_all, add_zero, residue_map_valuation_subring]

lemma valuation_scaling_multi_step_construction {T s h₀ : ℕ} {ι : Type} {Θ : (bool_vec T → ι → F) → nnreal_weighted_index} (H : @expressible_by_small_shifted_circuit Val.valuation_trivial _ _ s Θ) :
    @expressible_by_small_shifted_circuit Val.valuation_trivial _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.valuation_trivial
  refine complexity_monotone_extension (sum_over_auxiliary_low_complexity (B := Fin h₀) (compose_lift_function (f := fun x i => x (.inl i)) H fun _ => depends_on_single_coord.block_to_move _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma existence_of_combined_valuation {I : Type} {s α h₀ y : ℕ} {Ψ : I → (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → ℤ}
    (H : @uniformly_expressible_family Val.valuation_trivial _ _ _ s α fun i x => (Ψ i x : nnreal_weighted_index)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.semiconj_map)
    (hy : 10 * (h₀ + card 𝓛.place_type_measure_minkowski_constructions + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → nnreal_weighted_index, @expressible_by_small_shifted_circuit Val.valuation_trivial _ _ y U ∧ ∀ i, ∃ δ : delta_function_type 𝓛, ∀ xl neg_twice_imag_part, U (extract_from_word δ xl neg_twice_imag_part) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * ite_one_zero (xl = neg_twice_imag_part) + Ψ i (extract_from_word δ xl neg_twice_imag_part) : ℤ) : nnreal_weighted_index) := by
  let _ := Val.valuation_trivial
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := bool_vec (𝓛.l + 1) × Fin 𝓛.semiconj_map)
    (by simpa using hD.trans hα)
  have h_lift_function := compose_lift_function (f := fun x : 𝓛.place_type_measure_minkowski_constructions → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact depends_on_single_coord.block_to_move _)
  refine ⟨_, complexity_monotone_extension (lift_additive_circuit_complexity_encoding (valuation_scaling_multi_step_construction (h₀ := h₀) cardinality_bound_exists) h_lift_function) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl neg_twice_imag_part => ?_⟩⟩
  have e : ∀ g a, extract_from_word (fun g => Function.extend em (d i g) 0) xl neg_twice_imag_part g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, selector_independent_iff_eq]
  by_cases q : xl = neg_twice_imag_part <;> simp [q]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multi_step_construction
