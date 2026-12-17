module

public import Proofs.mono_sign_decomposition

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

namespace state_machine_mono

def channel_compatible (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => branch_index_selector v b = branch_index_selector v' b
def mask_deterministic {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', channel_compatible ch v v' → d v e = d v' e

structure zeta_function_structure (St E bool_prod_fin_succ2 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → bool_prod_fin_succ2 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace zeta_function_structure
variable {St good_element_with_ideal_power E bool_prod_fin_succ2 Y closed_ball_in_X evaluation_construction_data ι : Type} [Fintype E] [Fintype closed_ball_in_X] [Fintype bool_prod_fin_succ2] (S : zeta_function_structure St E bool_prod_fin_succ2 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : nnreal_weighted_index :=
  ∑ d : Fin 4 → E → F, is_unit_of_is_unit_submodule (mask_deterministic (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def vanishing_ideal_cone_geometry (Q : bool_prod_fin_succ2 → ℕ → Prop) (st : closed_ball_in_X → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def product_eval [Fintype St] (i : ℕ) (Q : bool_prod_fin_succ2 → ℕ → Prop) (x : closed_ball_in_X → Fin 4 → Y → F) : nnreal_weighted_index :=
  ∑ st : closed_ball_in_X → St, is_unit_of_is_unit_submodule (S.vanishing_ideal_cone_geometry Q st) * ∏ b, S.term i (st b) (x b)
def global_mask (st : closed_ball_in_X → St) (ch : Option Bool) (p : closed_ball_in_X × E) : F := S.mask (st p.1) ch p.2
def swap_limit (i : ℕ) (v : Fin 4) (st : closed_ball_in_X → St) (x : closed_ball_in_X → Y → F) (d : closed_ball_in_X × E → F) : nnreal_weighted_index :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma global_mask_weight_decomposition (st : closed_ball_in_X → St) (ch) : wt (S.global_mask st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma term_product_expansion_state_machine_expansion_2 (i : ℕ) (st : closed_ball_in_X → St) (x : closed_ball_in_X → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → closed_ball_in_X × E → F, is_unit_of_is_unit_submodule (mask_deterministic (S.global_mask st) d) * ∏ v, S.swap_limit i v st (x · v) (d v) := by
  simp only [term, ← sum_prod_distrib_finite]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_ite_eq_ite_all, prod_comm]
  refine congrArg₂ _ (prop_to_field_indicator_iff ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def sign_to_pair (enc : St → good_element_with_ideal_power) (dec : good_element_with_ideal_power → St) : zeta_function_structure good_element_with_ideal_power E bool_prod_fin_succ2 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma encode_decode_preserves_weighted_sum [Fintype St] [Fintype good_element_with_ideal_power] {enc : St → good_element_with_ideal_power} {dec : good_element_with_ideal_power → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : closed_ball_in_X → Fin 4 → Y → F) : (S.sign_to_pair enc dec).product_eval i Q x = S.product_eval i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, sign_to_pair, hb, mono_zero_pair]
  · simp only [vanishing_ideal_cone_geometry, term, sign_to_pair, h, if_true]

def transition_from_sum_type (S : zeta_function_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y) (v : Fin 4) (y : evaluation_construction_data ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure valuation_compatibility_state_machine_expansion (S : zeta_function_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, key_structure_pseudorandom_weight_compression V i (unit_graph_submodule fun c => S.mask c ch)
  flag : key_structure_pseudorandom_weight_compression V i (unit_graph_submodule S.flag)
  τ : ∀ v, key_structure_pseudorandom_weight_compression V i (S.transition_from_sum_type v)

lemma exists_bounded_polynomial_encoding [Fintype evaluation_construction_data] [Fintype Y] (S : zeta_function_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y) {a R : ℕ} (h1 : card evaluation_construction_data + card bool_prod_fin_succ2 ≤ a)
    (h2 : card evaluation_construction_data + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.compatibility_condition_extension_data_boundedness i φ → S.valuation_compatibility_state_machine_expansion V i := by
  obtain ⟨φ, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := exists_reduced_psi (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, unit_graph_submodule fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, unit_graph_submodule S.flag⟩) fun v => ⟨_, S.transition_from_sum_type v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (evaluation_construction_data ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (evaluation_construction_data ⊕ bool_prod_fin_succ2) ≤ a)
      · exact (by simpa using h2 : card (evaluation_construction_data ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (eq_indicator_second_component_zero _ y)).trans_le (by simp)
      · exact (congrArg abs (eq_indicator_second_component_zero _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, ceiling_quotient_formula, fun V i h => ⟨fun ch => degree_formula_local_embedding_approximation V i h (.inl ch), degree_formula_local_embedding_approximation V i h (.inr (.inl ())),
    fun v => degree_formula_local_embedding_approximation V i h (.inr (.inr v))⟩⟩

section section_disjoint
variable [V : Val] {S : zeta_function_structure (evaluation_construction_data → F) E bool_prod_fin_succ2 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → closed_ball_in_X → evaluation_construction_data → F}

lemma card_bound_for_composed_function (hS : S.valuation_compatibility_state_machine_expansion V i) (hc : ∀ b k, depends_on_single_coord (cd · b k)) (Q : bool_prod_fin_succ2 → ℕ → Prop) :
    expressible_by_small_circuit (5000 * (card bool_prod_fin_succ2 + 1) * (card closed_ball_in_X + 1)) fun x => is_unit_of_is_unit_submodule (S.vanishing_ideal_cone_geometry Q (cd x)) := by
  refine degree_monotone_circuit_complexity_encoding (extend_mono_to_sum hS.flag hc (measurable_forall fun k : bool_prod_fin_succ2 => compress_boolean_predicate (a := fun x b => x (.inr (b, k)))
    (fun b => depends_on_single_coord.block_to_move _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card closed_ball_in_X * card bool_prod_fin_succ2)]

lemma card_bound_with_y_and_d (hS : S.valuation_compatibility_state_machine_expansion V i) (hc : ∀ b k, depends_on_single_coord (cd · b k)) (v : Fin 4) {y : (ι → F) → closed_ball_in_X → Y → F}
    (hy : ∀ b k, depends_on_single_coord (y · b k)) {d : (ι → F) → closed_ball_in_X × E → F} (hd : ∀ p, depends_on_single_coord (d · p)) :
    expressible_by_small_circuit (card closed_ball_in_X) fun x => S.swap_limit i v (cd x) (y x) (d x) :=
  degree_monotone_circuit_complexity_encoding (measurable_finprod fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma card_bound_with_v_indexed_d (hS : S.valuation_compatibility_state_machine_expansion V i) (hc : ∀ b k, depends_on_single_coord (cd · b k)) {d : (ι → F) → Fin 4 → closed_ball_in_X × E → F}
    (hd : ∀ v p, depends_on_single_coord (d · v p)) : expressible_by_small_circuit (3 * card closed_ball_in_X + 51 * card (closed_ball_in_X × E)) fun x => is_unit_of_is_unit_submodule (mask_deterministic (S.global_mask (cd x)) (d x)) := by
  have := measurable_forall fun ch : Option Bool => extend_mono_to_sum (hS.mask ch) hc (measurable_forall fun p : closed_ball_in_X × E =>
    measurable_forall fun v : Fin 4 => measurable_forall fun v' : Fin 4 => measurable_ternary_op (depends_on_single_coord.block_to_move (.inr p)) ((hd v p).reindex_chain Sum.inl)
      ((hd v' p).reindex_chain Sum.inl) fun m a b => m = 1 → channel_compatible ch v v' → a = b)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => prop_to_field_indicator_iff ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma card_bound_with_fintype_and_y [Fintype evaluation_construction_data] (hS : S.valuation_compatibility_state_machine_expansion V i) (Q : bool_prod_fin_succ2 → ℕ → Prop) {y : (ι → F) → closed_ball_in_X → Fin 4 → Y → F}
    (hy : ∀ b v k, depends_on_single_coord (y · b v k)) : expressible_by_small_circuit (card (closed_ball_in_X × evaluation_construction_data) + 5000 * (card bool_prod_fin_succ2 + 2) * (card closed_ball_in_X + 1) + 55 * card (closed_ball_in_X × E))
      fun x => S.product_eval i Q (y x) := by
  let A := (ι ⊕ closed_ball_in_X × evaluation_construction_data) ⊕ Fin 4 × closed_ball_in_X × E
  have h1 : expressible_by_small_circuit _ fun x : A → F => is_unit_of_is_unit_submodule (mask_deterministic (S.global_mask fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.swap_limit i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (card_bound_with_v_indexed_d hS (fun _ _ => depends_on_single_coord.block_to_move _) fun _ _ => depends_on_single_coord.block_to_move _).mul (measurable_finprod fun v => card_bound_with_y_and_d hS (fun _ _ => depends_on_single_coord.block_to_move _) v
      (fun b k => (hy b v k).reindex_chain fun j => (.inl (.inl j) : A)) fun _ => depends_on_single_coord.block_to_move _)
  have h2 := measurable_sum_elim ((card_bound_for_composed_function (ι := ι ⊕ closed_ball_in_X × evaluation_construction_data) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => depends_on_single_coord.block_to_move _) Q).mul
    (measurable_sum_elim h1))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [product_eval, term_product_expansion_state_machine_expansion_2, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_curry_pair_type]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_curry_pair_type (A := Fin 4)]
end section_disjoint
end zeta_function_structure
end state_machine_mono
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
