module
public import Proofs.mono_property_assignment

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono

def channel_compatible (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => branch_index_selector v b = branch_index_selector v' b
def mask_deterministic {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', channel_compatible ch v v' → d v e = d v' e

structure zeta_measure_structure (St E bool_prod_fin_succ2 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → bool_prod_fin_succ2 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace zeta_measure_structure
variable {St good_element_with_ideal_power E bool_prod_fin_succ2 Y closed_ball_in_X evaluation_construction_data ι : Type} [Fintype E] [Fintype closed_ball_in_X] [Fintype bool_prod_fin_succ2] (S : zeta_measure_structure St E bool_prod_fin_succ2 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : valuation_and_derivative_properties :=
  ∑ d : Fin 4 → E → F, of_submodule (mask_deterministic (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def vanishing_ideal_cone_geometry (Q : bool_prod_fin_succ2 → ℕ → Prop) (st : closed_ball_in_X → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def product_eval [Fintype St] (i : ℕ) (Q : bool_prod_fin_succ2 → ℕ → Prop) (x : closed_ball_in_X → Fin 4 → Y → F) : valuation_and_derivative_properties :=
  ∑ st : closed_ball_in_X → St, of_submodule (S.vanishing_ideal_cone_geometry Q st) * ∏ b, S.term i (st b) (x b)
def global_mask (st : closed_ball_in_X → St) (ch : Option Bool) (p : closed_ball_in_X × E) : F := S.mask (st p.1) ch p.2
def swap_limit (i : ℕ) (v : Fin 4) (st : closed_ball_in_X → St) (x : closed_ball_in_X → Y → F) (d : closed_ball_in_X × E → F) : valuation_and_derivative_properties :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma weight_of_decomposition (st : closed_ball_in_X → St) (ch) : wt (S.global_mask st ch) = ∑ b, wt (S.mask (st b) ch) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rfl

lemma term_product_expansion_state_machine_expansion_3 (i : ℕ) (st : closed_ball_in_X → St) (x : closed_ball_in_X → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → closed_ball_in_X × E → F, of_submodule (mask_deterministic (S.global_mask st) d) * ∏ v, S.swap_limit i v st (x · v) (d v) := by
  let eqv : (closed_ball_in_X → Fin 4 → E → F) ≃ (Fin 4 → closed_ball_in_X × E → F) :=
    { toFun := fun D v p => D p.1 v p.2, invFun := fun d b v e => d v (b, e),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [term]
  rw [← sum_prod_distrib_finite (X := fun _ : closed_ball_in_X => Fin 4 → E → F)
    (fun b d => of_submodule (mask_deterministic (S.mask (st b)) d) * ∏ v, mono i (S.τ v (st b) (x b v) (d v)))]
  refine Fintype.sum_equiv eqv _ _ fun D => ?_
  rw [prod_mul_distrib, indicator_prod_eq_forall, Finset.prod_comm]
  congr 1
  exact prop_to_field_indicator_iff ⟨fun h ch p hm v v' hl => h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl => h ch (b, e) hm v v' hl⟩

def sign_to_pair (enc : St → good_element_with_ideal_power) (dec : good_element_with_ideal_power → St) : zeta_measure_structure good_element_with_ideal_power E bool_prod_fin_succ2 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma encoded_term_evaluation {enc : St → good_element_with_ideal_power} {dec : good_element_with_ideal_power → St} (i : ℕ) (c : good_element_with_ideal_power) (x : Fin 4 → Y → F) :
    (S.sign_to_pair enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term sign_to_pair
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, mono_zero_sign, Fin.prod_univ_four, mul_zero, Finset.sum_const_zero]

lemma encoded_preservation [Fintype St] [Fintype good_element_with_ideal_power] {enc : St → good_element_with_ideal_power} {dec : good_element_with_ideal_power → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : closed_ball_in_X → Fin 4 → Y → F) : (S.sign_to_pair enc dec).product_eval i Q x = S.product_eval i Q x := by
  have hinj : Function.Injective fun st : closed_ball_in_X → St => enc ∘ st := fun a b e =>
    funext fun b' => by simpa [h] using congrArg (fun f => dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst => ?_) fun st => ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra hc
      exact hst ⟨dec ∘ st', funext fun b => not_not.1 fun hb => hc ⟨b, hb⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [encoded_term_evaluation, hb, ↓reduceIte]), mul_zero]
  · simp only [encoded_term_evaluation]
    simp only [vanishing_ideal_cone_geometry, sign_to_pair, Function.comp_apply, h, ↓reduceIte]

def transition_from_sum_type (S : zeta_measure_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y) (v : Fin 4) (y : evaluation_construction_data ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure valuation_compatibility_state_machine_expansion (S : zeta_measure_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, key_structure_pseudorandom_weight_compression V i (unit_graph_submodule fun c => S.mask c ch)
  flag : key_structure_pseudorandom_weight_compression V i (unit_graph_submodule S.flag)
  τ : ∀ v, key_structure_pseudorandom_weight_compression V i (S.transition_from_sum_type v)

lemma existence_of_bounded_sign_map [Fintype evaluation_construction_data] [Fintype Y] (S : zeta_measure_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y) {a R : ℕ} (h1 : card evaluation_construction_data + card bool_prod_fin_succ2 ≤ a)
    (h2 : card evaluation_construction_data + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.compatibility_condition_extension_data_boundedness i φ → S.valuation_compatibility_state_machine_expansion V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → mono_data :=
    Sum.elim (fun ch => { κ := evaluation_construction_data ⊕ E, ψ := unit_graph_submodule fun c => S.mask c ch })
      (Sum.elim (fun _ => { κ := evaluation_construction_data ⊕ bool_prod_fin_succ2, ψ := unit_graph_submodule S.flag }) fun v => { κ := evaluation_construction_data ⊕ Y ⊕ E, ψ := S.transition_from_sum_type v })
  have ha : ∀ m, card (T m).κ ≤ a := by
    rintro (ch | _ | v)
    · show card (evaluation_construction_data ⊕ E) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (evaluation_construction_data ⊕ bool_prod_fin_succ2) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (evaluation_construction_data ⊕ Y ⊕ E) ≤ a
      simp only [Fintype.card_sum]
      omega
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by
    rintro (ch | _ | v) y
    · have h0 : ((T (.inl ch)).ψ y).2 = 0 := eq_indicator_second_component_zero _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · have h0 : ((T (.inr (.inl ()))).ψ y).2 = 0 := eq_indicator_second_component_zero _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · exact hR _ _ _ _
  obtain ⟨φ, hφ, hc⟩ := exists_bounded_assignment (by simp) T ha hR'
  exact ⟨φ, hφ, fun V i hV => ⟨fun ch => hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v => hc V i hV (.inr (.inr v))⟩⟩

section section_disjoint
variable [V : Val] {S : zeta_measure_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → closed_ball_in_X → evaluation_construction_data → F}

lemma of_state_machine_expansion_2 (hS : S.valuation_compatibility_state_machine_expansion V i) (hc : ∀ b k, depends_on_single_coord (cd · b k)) (Q : bool_prod_fin_succ2 → ℕ → Prop) :
    expressible_by_small_circuit (5000 * (card bool_prod_fin_succ2 + 1) * (card closed_ball_in_X + 1)) fun x => of_submodule (S.vanishing_ideal_cone_geometry Q (cd x)) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (extend_satisfying_assignment (s := card bool_prod_fin_succ2 * (4000 * (card closed_ball_in_X + 1))) hS.flag hc
    (universal_quantifier_measure_bound fun k => exists_assignment_detecting_property (a := fun z b => z (.inr (b, k))) (fun b => depends_on_single_coord.block_to_move _) (Q k))) fun x => rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma of_state_machine_expansion_3 (hS : S.valuation_compatibility_state_machine_expansion V i) (hc : ∀ b k, depends_on_single_coord (cd · b k)) (v : Fin 4) {y : (ι → F) → closed_ball_in_X → Y → F}
    (hy : ∀ b k, depends_on_single_coord (y · b k)) {d : (ι → F) → closed_ball_in_X × E → F} (hd : ∀ p, depends_on_single_coord (d · p)) :
    expressible_by_small_circuit (card closed_ball_in_X) fun x => S.swap_limit i v (cd x) (y x) (d x) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (product_measure_bound fun b => hS.τ v _
    (g := fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x => rfl) (by simp)

lemma of_composition_state_machine_expansion (hS : S.valuation_compatibility_state_machine_expansion V i) (hc : ∀ b k, depends_on_single_coord (cd · b k)) {d : (ι → F) → Fin 4 → closed_ball_in_X × E → F}
    (hd : ∀ v p, depends_on_single_coord (d · v p)) : expressible_by_small_circuit (3 * card closed_ball_in_X + 51 * card (closed_ball_in_X × E)) fun x => of_submodule (mask_deterministic (S.global_mask (cd x)) (d x)) := by
  have H : ∀ ch : Option Bool, expressible_by_small_circuit (card (closed_ball_in_X × E) + (card closed_ball_in_X + card (closed_ball_in_X × E) * (4 * (4 * 1)))) fun x =>
      of_submodule (∀ (p : closed_ball_in_X × E) (v v' : Fin 4), S.mask (cd x p.1) ch p.2 = 1 → channel_compatible ch v v' → d x v p = d x v' p) :=
    fun ch => extend_satisfying_assignment (hS.mask ch) hc (universal_quantifier_measure_bound fun p => universal_quantifier_measure_bound fun v => universal_quantifier_measure_bound fun v' =>
      measurable_ternary_op (depends_on_single_coord.block_to_move (Sum.inr p)) ((hd v p).reindex_2 Sum.inl) ((hd v' p).reindex_2 Sum.inl)
        fun a b c => a = 1 → channel_compatible ch v v' → b = c)
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound H) fun x => prop_to_field_indicator_iff ?_) ?_
  · exact ⟨fun h ch p v v' hm hl => h ch p hm v v' hl, fun h ch p hm v v' hl => h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool]
    omega

lemma of_state_machine_expansion_4 [Fintype evaluation_construction_data] (hS : S.valuation_compatibility_state_machine_expansion V i) (Q : bool_prod_fin_succ2 → ℕ → Prop) {y : (ι → F) → closed_ball_in_X → Fin 4 → Y → F}
    (hy : ∀ b v k, depends_on_single_coord (y · b v k)) : expressible_by_small_circuit (card (closed_ball_in_X × evaluation_construction_data) + 5000 * (card bool_prod_fin_succ2 + 2) * (card closed_ball_in_X + 1) + 55 * card (closed_ball_in_X × E))
      fun x => S.product_eval i Q (y x) := by
  have inner := (of_composition_state_machine_expansion hS (cd := fun (z : (ι ⊕ closed_ball_in_X × evaluation_construction_data) ⊕ Fin 4 × closed_ball_in_X × E → F) b k => z (.inl (.inr (b, k))))
    (fun b k => depends_on_single_coord.block_to_move _) (d := fun z v p => z (.inr (v, p))) fun v p => depends_on_single_coord.block_to_move _).mul
    (product_measure_bound fun v => of_state_machine_expansion_3 hS (fun b k => depends_on_single_coord.block_to_move (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k => y (fun j => z (.inl (.inl j))) b v k) (fun b k => (hy b v k).reindex_2 _)
      (d := fun z p => z (.inr (v, p))) fun p => depends_on_single_coord.block_to_move _)
  have top := measurable_sum_elim ((of_state_machine_expansion_2 hS (cd := fun (z : ι ⊕ closed_ball_in_X × evaluation_construction_data → F) b k => z (.inr (b, k))) (fun b k => depends_on_single_coord.block_to_move _) Q).mul
    (measurable_sum_elim inner))
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding top fun x => ?_) ?_
  · simp only [product_eval, term_product_expansion_state_machine_expansion_3]
    refine (Fintype.sum_equiv (Equiv.curry closed_ball_in_X evaluation_construction_data F) _ _ fun u => ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (closed_ball_in_X × E) F) _ _ fun u => rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end section_disjoint
end zeta_measure_structure
end state_machine_mono
end
end entropy_decomposition_determinant.circuit_complexity_encoding
