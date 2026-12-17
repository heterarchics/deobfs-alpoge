module
public import Proofs.circuit_complexity_encoding_3
public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
variable {𝓛 : complex_structure_circuit_complexity_encoding}

abbrev delta_function_type (𝓛 : complex_structure_circuit_complexity_encoding) := bool_vec 𝓛.T → bool_vec (𝓛.l + 1) × Fin 𝓛.semiconj_map → F

def extract_from_word (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) : bool_vec 𝓛.T → 𝓛.transcendental_witness → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else neg_twice_imag_part) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def feasible_set_def (δ : delta_function_type 𝓛) (a : bool_vec 𝓛.T × Fin 𝓛.semiconj_map) : boolean_formula (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma delta_extension_reindex_agreement (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) : (fun a => 𝓛.reindex_fn (extract_from_word δ xl neg_twice_imag_part) (a.1, .inr a.2)) = feasible_set_def δ := rfl

lemma conditional_swap_eval (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) (s : F) : 𝓛.unit_factor_two s (extract_from_word δ xl neg_twice_imag_part) = if s = 0 then xl else neg_twice_imag_part := by
  funext g p
  by_cases hs : s = 0 <;> simp [complex_structure_circuit_complexity_encoding.unit_factor_two, complex_structure_circuit_complexity_encoding.reindex_fn, extract_from_word, hs]

def residue_map_valuation_subring (x : bool_vec 𝓛.T → 𝓛.transcendental_witness → F) : Prop :=
  ∀ g (p : bool_vec (𝓛.l + 1) × 𝓛.height_pi_product), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

private lemma epsilon_symm_add_single (g : bool_vec 𝓛.T) :
    𝓛.ε.symm (g + 𝓛.ε (0, Pi.single 0 1)) = 𝓛.ε.symm g + (0, Pi.single 0 1) := by
  simp [map_add]

private lemma fin_tail_invariant_under_single {n : ℕ} (j : bool_vec (n + 1)) : Fin.tail (j + Pi.single 0 1) = Fin.tail j := by
  funext i; simp [Fin.tail, Fin.succ_ne_zero]

lemma conditional_swap_eq_iff (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) : residue_map_valuation_subring (extract_from_word δ xl neg_twice_imag_part) ↔ xl = neg_twice_imag_part := by
  constructor
  · intro h
    funext G k
    have := h (𝓛.ε ((𝓛.ε.symm G).1, Fin.cons 0 k.2)) ((𝓛.ε.symm G).2, k.1)
    simp only [extract_from_word, epsilon_symm_add_single, Sum.elim_inl, AddEquiv.symm_apply_apply] at this
    simpa [Prod.ext_iff, fin_tail_invariant_under_single] using this
  · rintro rfl g p
    simp [extract_from_word, epsilon_symm_add_single, fin_tail_invariant_under_single]

lemma val_card_predicate_holds : @expressible_by_small_shifted_circuit Val.multiplicative_map_preserves_nilpotent _ _ (card 𝓛.transcendental_witness) fun x : bool_vec 𝓛.T → 𝓛.transcendental_witness → F => lift_equiv (residue_map_valuation_subring x) := by
  let _ : Val := Val.multiplicative_map_preserves_nilpotent
  have h := approx_product_shift (T := 𝓛.T) (ι := 𝓛.transcendental_witness) <| universal_quantifier_measure_bound (J := bool_vec (𝓛.l + 1) × 𝓛.height_pi_product) fun p =>
    measurable_ternary_op (f := fun y : bool_vec 𝓛.T × 𝓛.transcendental_witness → F => y (0, (p.1, .inl p.2)))
      (g := fun y => y (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2))) (k := fun y => y (0, (p.1, .inl p.2)))
      (depends_on_single_coord.projection_2 _) (depends_on_single_coord.projection_2 _) (depends_on_single_coord.projection_2 _) fun a b _ => a = b
  refine approx_monotone_increasing h ?_ fun x => ?_
  · simp only [complex_structure_circuit_complexity_encoding.transcendental_witness, Fintype.card_prod, Fintype.card_sum, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · rw [indicator_prod_eq_forall]; exact prop_to_field_indicator_iff (by simp [residue_map_valuation_subring])

lemma val_scaled_predicate_extension {T s h₀ : ℕ} {ι : Type} {Θ : (bool_vec T → ι → F) → p_adic_condition} (H : @expressible_by_small_shifted_circuit Val.multiplicative_map_preserves_nilpotent _ _ s Θ) :
    @expressible_by_small_shifted_circuit Val.multiplicative_map_preserves_nilpotent _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ : Val := Val.multiplicative_map_preserves_nilpotent
  have h := approx_sum_type_extend (B := Fin h₀) (approx_compose (f := fun (z : ι ⊕ Fin h₀ → F) i => z (.inl i)) H fun _ => depends_on_single_coord.projection_2 _)
  refine approx_monotone_increasing h (by simp) fun x => ?_
  simp only [Sum.elim_inl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rw [← pow_mul]

lemma existence_of_approximation_structure {I : Type} {s α h₀ y : ℕ} {Ψ : I → (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → ℤ}
    (H : @uniformly_expressible_family Val.multiplicative_map_preserves_nilpotent _ _ _ s α fun i x => (Ψ i x : p_adic_condition)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.semiconj_map)
    (hy : 10 * (h₀ + card 𝓛.transcendental_witness + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition, @expressible_by_small_shifted_circuit Val.multiplicative_map_preserves_nilpotent _ _ y U ∧ ∀ i, ∃ δ : delta_function_type 𝓛, ∀ xl neg_twice_imag_part, U (extract_from_word δ xl neg_twice_imag_part) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * lift_equiv (xl = neg_twice_imag_part) + Ψ i (extract_from_word δ xl neg_twice_imag_part) : ℤ) : p_adic_condition) := by
  let _ : Val := Val.multiplicative_map_preserves_nilpotent
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := bool_vec (𝓛.l + 1) × Fin 𝓛.semiconj_map)
    (hD.trans (by simpa using hα))
  let f : (𝓛.transcendental_witness → F) → D ⊕ 𝓛.transcendental_witness → F := fun z => Sum.elim (fun a => z ((e a).1, .inr (e a).2)) z
  have hf : ∀ j, depends_on_single_coord (f · j) := by rintro (a | p) <;> exact depends_on_single_coord.projection_2 _
  refine ⟨_, approx_monotone_increasing (combined_condition_additive (val_scaled_predicate_extension (h₀ := h₀) val_card_predicate_holds) (approx_compose hΘ hf)) hy fun _ => rfl, fun i => ?_⟩
  refine ⟨fun g => Function.extend e (d i g) 0, fun xl neg_twice_imag_part => ?_⟩
  have opaque_X_property_from_group_data : (fun g => f (extract_from_word (fun g => Function.extend e (d i g) 0) xl neg_twice_imag_part g)) =
      fun g => Sum.elim (d i g) (extract_from_word (fun g => Function.extend e (d i g) 0) xl neg_twice_imag_part g) := by
    funext g a; rcases a with a | p
    · simp [f, extract_from_word, e.injective.extend_apply]
    · rfl
  simp only [opaque_X_property_from_group_data, hd, prop_to_field_indicator_iff (conditional_swap_eq_iff _ xl neg_twice_imag_part)]
  by_cases h : xl = neg_twice_imag_part <;> simp [h]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
