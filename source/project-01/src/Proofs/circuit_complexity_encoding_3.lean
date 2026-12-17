module

public import Proofs.circuit_complexity_encoding_2
public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma uniformly_expressible_family.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (bool_vec T → ι ⊕ κ → F) → weight_data}
    {Ψ : I → (bool_vec T → ι → F) → weight_data} (h : uniformly_expressible_family s α Φ) (G : I → (bool_vec T → ι → F) → bool_vec T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = is_unit_of_is_unit_submodule (b = G i x) * Ψ i x) : uniformly_expressible_family (card κ + s) α Ψ :=
  h.G_sum.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum_ite_eq_right (G i x) fun _ => Ψ i x

namespace approx_convergence
variable (𝓛 : complex_structure_circuit_complexity_encoding)

abbrev index_type_a_index_type_construction := (𝓛.height_pi_product ⊕ Fin 𝓛.hermitian_bilinear_form_pure) × bool_vec (𝓛.l + 1)
abbrev index_type_b_index_type_construction := Fin 𝓛.k₀ ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1)
abbrev index_type_c := Fin (𝓛.H + 1 + 1) × 𝓛.height_pi_product × bool_vec 𝓛.l
abbrev index_type_d := Fin (𝓛.H + 1) × 𝓛.integral_valuation_lift ⊕ 𝓛.height_pi_product × Fin 𝓛.b ⊕ Fin 𝓛.poly_roots_set
abbrev index_type_full_coefficient_valuation_bounds := (index_type_a_index_type_construction 𝓛 ⊕ index_type_b_index_type_construction 𝓛 ⊕ index_type_c 𝓛) ⊕ index_type_d 𝓛

variable {𝓛}

def function_from_p (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) (g : bool_vec 𝓛.T) : index_type_d 𝓛 → F :=
  Sum.elim (fun k => p.color_weight_function k.1 g k.2) (Sum.elim (fun k => p.F_b_relation (g, k.1) k.2)
    fun r => is_unit_of_is_unit_submodule (p.source_lookup (g, .inr (.inl (r, false))) ≠ none))
def extend_with_cons (s : F) (w : bool_vec 𝓛.T → index_type_a_index_type_construction 𝓛 → F) : 𝓛.symmetric_positive_definite_imaginary := fun g k => w g (.inl k.1, Fin.cons s k.2)
def reindex_function_index_type_construction (w : bool_vec 𝓛.T → index_type_a_index_type_construction 𝓛 → F) (a : bool_vec 𝓛.T × Fin 𝓛.hermitian_bilinear_form_pure) : galois_setting (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def slice_by_index (u : bool_vec 𝓛.T → index_type_c 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.symmetric_positive_definite_imaginary := fun g k => u g (e, k)
def combine_functions (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) (w : bool_vec 𝓛.T → index_type_a_index_type_construction 𝓛 → F) (γ : 𝓛.type_g) (u : bool_vec 𝓛.T → index_type_c 𝓛 → F) (g : bool_vec 𝓛.T) : index_type_full_coefficient_valuation_bounds 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (function_from_p p g)

lemma value_bound_lemma (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : bool_vec 𝓛.T × 𝓛.height_pi_product) :
    fin_function_fin_equiv_combinatorics (p.F_b_relation o) = (p.source_lookup (o.1, .inl o.2)).elim 0 Fin.val ∧ fin_function_fin_equiv_combinatorics (p.F_b_relation o) < 𝓛.H + 1 := by
  have h : (p.source_lookup (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.source_lookup (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : fin_function_fin_equiv_combinatorics (p.F_b_relation o) = _ := encode_decode_roundtrip_combinatorics (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma fiber_card_bound_evaluation_encoding {p : elimination_data_witt_vector_valuation_filtration_3 𝓛} (hp : p.density_condition_good_points_density) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | fin_function_fin_equiv_combinatorics (p.F_b_relation o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (value_bound_lemma p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def case_split_embedding (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) × bool_vec 𝓛.l → index_type_full_coefficient_valuation_bounds 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma composite_bound_le_y [V : Val] {c : ℕ} (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (bool_vec 𝓛.T → index_type_full_coefficient_valuation_bounds 𝓛 → F) → weight_data, expressible_by_small_shifted_circuit (c * card 𝓛.height_pi_product * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : elimination_data_witt_vector_valuation_filtration_3 𝓛, p.density_condition_good_points_density → ∀ w γ u, Θ (combine_functions p w γ u) = p.consistency_condition_evaluation_encoding s γ (extend_with_cons s w) (slice_by_index u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (bool_vec 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (case_split_embedding s e i), ?_, fun p hp w γ u => ?_⟩
  · refine frobenius_power_apply.mono (frobenius_power_apply.comp (f := fun x i => x (case_split_embedding s e i)) (expressible_by_small_shifted_circuit.lift h1) fun _ => .G_base_variable _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : bool_vec 𝓛.T × 𝓛.height_pi_product,
        (fun t => combine_functions p w γ u o.1 (case_split_embedding s e (.inl (o.2, t)))) = p.F_b_relation o := fun _ => rfl
    refine (h2 (fun g i => combine_functions p w γ u g (case_split_embedding s e i)) (by simpa only [hk] using fiber_card_bound_evaluation_encoding hp hb)
      fun o => by simpa only [hk] using (value_bound_lemma p hb o).2).trans (prop_to_field_indicator_iff ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma existence_of_simple_computation [V : Val] : ∃ Θ : (bool_vec 𝓛.T → index_type_full_coefficient_valuation_bounds 𝓛 → F) → weight_data, expressible_by_small_shifted_circuit (2 ^ (𝓛.l + 1) * (𝓛.poly_roots_set + 𝓛.hermitian_bilinear_form_pure)) Θ ∧
    ∀ (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) w γ u, Θ (combine_functions p w γ u) = p.gamma_constraint γ (reindex_function_index_type_construction w) := by
  have eval_right_branch : ∀ k : 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1), depends_on_single_coord fun x : index_type_full_coefficient_valuation_bounds 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .G_base_variable _
  have h := measurable_forall fun j : bool_vec (𝓛.l + 1) => measurable_and
    (measurable_forall fun r : Fin 𝓛.poly_roots_set => measurable_ternary_op (depends_on_single_coord.G_base_variable (.inr (.inr (.inr r)))) (eval_right_branch (.inr (.inl r), j))
      (eval_right_branch (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (measurable_forall fun a : Fin 𝓛.hermitian_bilinear_form_pure => measurable_ternary_op (eval_right_branch (.inr (.inr a), j)) (depends_on_single_coord.G_base_variable (.inl (.inl (.inr a, j))))
      (eval_right_branch (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, frobenius_power_apply.mono (frobenius_power_apply.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prod_ite_eq_ite_all]
  refine prop_to_field_indicator_iff (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [combine_functions, function_from_p, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]

def fin_case_split_map (c : Fin (𝓛.H + 1)) : 𝓛.iteration_data ⊕ Bool × 𝓛.simultaneous_diagonalization_data → index_type_full_coefficient_valuation_bounds 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma fin_case_split_evaluation_identity (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => combine_functions p w γ u g (fin_case_split_map c i)) =
    merge_two_families (p.embed_real_vector c (γ, (𝓛.succ_above_equiv c (slice_by_index u c.castSucc)).1, (𝓛.succ_above_equiv c (slice_by_index u c.succ)).1))
      (𝓛.succ_above_equiv c (slice_by_index u c.castSucc)).2 (𝓛.succ_above_equiv c (slice_by_index u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end approx_convergence

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
