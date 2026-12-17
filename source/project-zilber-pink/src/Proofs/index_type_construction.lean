module
public import Proofs.circuit_complexity_encoding_3
public import Proofs.circuit_complexity_encoding_10
public import Proofs.recursive_index_extensions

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

lemma uniformly_expressible_family.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (bool_vec T → ι ⊕ κ → F) → p_adic_condition}
    {Ψ : I → (bool_vec T → ι → F) → p_adic_condition} (h : uniformly_expressible_family s α Φ) (G : I → (bool_vec T → ι → F) → bool_vec T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = lift_equiv (b = G i x) * Ψ i x) : uniformly_expressible_family (card κ + s) α Ψ :=
  h.height_sum_le_bounded_arithmetic_instances_3.mono le_rfl le_rfl fun i x => by simp only [e]; exact indicator_delta_right (G i x) fun _ => Ψ i x

namespace same_charpoly_under_rep
variable (𝓛 : complex_structure_circuit_complexity_encoding)

abbrev diophantine_approximation_condition_form_preservation_diophantine := (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) × bool_vec (𝓛.l + 1)
abbrev lie_subalgebra_carrier_condition := Fin 𝓛.k₀ ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1)
abbrev index_type_c := Fin (𝓛.H + 1 + 1) × 𝓛.height_pi_product × bool_vec 𝓛.l
abbrev coeffs_in_valuation_ring := Fin (𝓛.H + 1) × 𝓛.centralizing_element ⊕ 𝓛.height_pi_product × Fin 𝓛.b ⊕ Fin 𝓛.triangular_group_structure
abbrev is_product_function := (diophantine_approximation_condition_form_preservation_diophantine 𝓛 ⊕ lie_subalgebra_carrier_condition 𝓛 ⊕ index_type_c 𝓛) ⊕ coeffs_in_valuation_ring 𝓛

variable {𝓛}

def function_from_p (p : pairing_data_structure 𝓛) (g : bool_vec 𝓛.T) : coeffs_in_valuation_ring 𝓛 → F :=
  Sum.elim (fun k => p.color_weight_function k.1 g k.2) (Sum.elim (fun k => p.mem_open_map_mul (g, k.1) k.2)
    fun r => lift_equiv (p.source_lookup (g, .inr (.inl (r, false))) ≠ none))
def extend_with_cons (s : F) (w : bool_vec 𝓛.T → diophantine_approximation_condition_form_preservation_diophantine 𝓛 → F) : 𝓛.pure_shimura_bounds_composite_structure := fun g k => w g (.inl k.1, Fin.cons s k.2)
def reindex_function_index_type_construction (w : bool_vec 𝓛.T → diophantine_approximation_condition_form_preservation_diophantine 𝓛 → F) (a : bool_vec 𝓛.T × Fin 𝓛.semiconj_map) : boolean_formula (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def slice_by_index (u : bool_vec 𝓛.T → index_type_c 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.pure_shimura_bounds_composite_structure := fun g k => u g (e, k)
def combine_functions (p : pairing_data_structure 𝓛) (w : bool_vec 𝓛.T → diophantine_approximation_condition_form_preservation_diophantine 𝓛 → F) (γ : 𝓛.isomorphism_data_affine_map_intertwining) (u : bool_vec 𝓛.T → index_type_c 𝓛 → F) (g : bool_vec 𝓛.T) : is_product_function 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (function_from_p p g)

def case_split_embedding (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.cubic_rational_function_identity) × bool_vec 𝓛.l → is_product_function 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma composite_bound_le_y [V : Val] {c : ℕ} (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (bool_vec 𝓛.T → is_product_function 𝓛 → F) → p_adic_condition, expressible_by_small_shifted_circuit (c * card 𝓛.height_pi_product * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : pairing_data_structure 𝓛, p.base_change_data → ∀ w γ u, Θ (combine_functions p w γ u) = p.consistency_condition_evaluation_encoding s γ (extend_with_cons s w) (slice_by_index u e) := by
  obtain ⟨Θ, hΘ, boolean_component_weight⟩ := hn (bool_vec 𝓛.l)
  refine ⟨fun x => Θ fun g k => x g (case_split_embedding s e k), approx_monotone_increasing (expressible_by_small_shifted_circuit.lift (by let _ : Val := Val.multiplicative_map_preserves_nilpotent; exact approx_compose hΘ fun k => depends_on_single_coord.projection_2 (case_split_embedding s e k)))
    (by simp) fun x => rfl, fun p ok w γ u => ?_⟩
  have hk : (fun (o : bool_vec 𝓛.T × 𝓛.height_pi_product) t => combine_functions p w γ u o.1 (case_split_embedding s e (.inl (o.2, t)))) = p.mem_open_map_mul := rfl
  have hk' (o : bool_vec 𝓛.T × 𝓛.height_pi_product) : (fun t => combine_functions p w γ u o.1 (case_split_embedding s e (.inl (o.2, t)))) = p.mem_open_map_mul o := rfl
  show Θ (fun g k => combine_functions p w γ u g (case_split_embedding s e k)) = _
  rw [boolean_component_weight _ (fun c' => by simp only [hk']; exact pairing_data_structure.fiber_cardinality_bound_evaluation_encoding hb ok c') (fun o => by rw [hk']; exact pairing_data_structure.bounded_by_H_plus_one hb ok o)]
  rw [hk]
  refine prop_to_field_indicator_iff (forall_congr' fun g => ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

lemma polynomial_existence_with_bound [V : Val] : ∃ Θ : (bool_vec 𝓛.T → is_product_function 𝓛 → F) → p_adic_condition, expressible_by_small_shifted_circuit (2 ^ (𝓛.l + 1) * (𝓛.triangular_group_structure + 𝓛.semiconj_map)) Θ ∧
    ∀ (p : pairing_data_structure 𝓛) w γ u, Θ (combine_functions p w γ u) = p.gamma_constraint γ (reindex_function_index_type_construction w) := by
  let P : bool_vec (𝓛.l + 1) × (Fin 𝓛.triangular_group_structure ⊕ Fin 𝓛.semiconj_map) → (is_product_function 𝓛 → F) → Prop := fun j y => j.2.elim
    (fun r => y (.inr (.inr (.inr r))) ≠ 1 → y (.inl (.inr (.inl (.inr (.inr (.inl r), j.1))))) = 0)
    fun a => y (.inl (.inr (.inl (.inr (.inr (.inr a), j.1))))) = y (.inl (.inl (.inr a, j.1)))
  have hP : expressible_by_small_circuit (2 ^ (𝓛.l + 1) * (𝓛.triangular_group_structure + 𝓛.semiconj_map)) fun y => lift_equiv (∀ j, P j y) := by
    refine degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound (s := 1) fun j => ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact measurable_ternary_op (depends_on_single_coord.projection_2 _) (depends_on_single_coord.projection_2 _) (depends_on_single_coord.projection_2 (Sum.inr (Sum.inr (Sum.inr r)))) fun a b _ => a ≠ 1 → b = 0
    · exact measurable_ternary_op (depends_on_single_coord.projection_2 _) (depends_on_single_coord.projection_2 _) (depends_on_single_coord.projection_2 (Sum.inl (Sum.inl (Sum.inr a, j)))) fun a b _ => a = b
  refine ⟨fun x => ∏ g, lift_equiv (∀ j, P j (x g)),
    approx_monotone_increasing (approx_product_shift (reindex_preserves_measure hP fun i => ((0 : bool_vec 𝓛.T), i))) le_rfl fun x => by simp only [add_zero], ?_⟩
  intro p w γ u
  have h1 (q : Prop) : (lift_equiv q : F) ≠ 1 ↔ ¬ q := by by_cases hq : q <;> simp [positive_eq_one, negative_eq_zero, hq]
  dsimp only
  rw [indicator_prod_eq_forall]
  refine prop_to_field_indicator_iff (forall_congr' fun g => ?_)
  simp only [Prod.forall, Sum.forall, P, combine_functions, function_from_p, reindex_function_index_type_construction, Sum.elim_inl, Sum.elim_inr, h1, ne_eq, not_not, forall_and]

def fin_case_split_map (c : Fin (𝓛.H + 1)) : 𝓛.transfer_structure_embedding_tower_proportionality ⊕ Bool × 𝓛.idempotent_projection_properties → is_product_function 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma fin_case_split_evaluation_identity (p : pairing_data_structure 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => combine_functions p w γ u g (fin_case_split_map c i)) =
    min_add_x (p.matrix_map_subtype c (γ, (𝓛.succ_above_equiv c (slice_by_index u c.castSucc)).1, (𝓛.succ_above_equiv c (slice_by_index u c.succ)).1))
      (𝓛.succ_above_equiv c (slice_by_index u c.castSucc)).2 (𝓛.succ_above_equiv c (slice_by_index u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end same_charpoly_under_rep

end
end entropy_decomposition_determinant.circuit_complexity_encoding
