module
public import Proofs.lattice_encoding_matching
public import Proofs.circuit_complexity_encoding_9
public import Proofs.cardinality_complexity_bounds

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
variable {𝓛 : complex_structure_circuit_complexity_encoding} {auxiliary_structure_hypotheses_transcendence_flatness_framework structure_main_conditions structure_equiv_lift ι κ : Type}

def option_elim_field_val (z : Option 𝓛.seminorm_structure) : Option 𝓛.hensel_lift_structure → F := z.elim 0 fun n k => k.elim 1 (𝓛.sign_to_pair n)
def quotient_by_omega (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (inv_fun_decode 𝓛.b c)

private lemma option_elim_injective_lattice_matching_encoding {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A => o.elim 0 fun t (k : Option K) => k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k => by simpa using congrFun h (some k))

lemma encoding_injective_on_range : (𝓛.sign_to_pair).Injective := fun _ _ h =>
  Prod.ext (funext fun k => congrFun h (.inl k)) (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma lattice_composite_injective : (option_elim_field_val (𝓛 := 𝓛)).Injective := option_elim_injective_lattice_matching_encoding encoding_injective_on_range

def option_embedding_into_bool_sum_field (ν : auxiliary_structure_hypotheses_transcendence_flatness_framework ≃ monotone_predicate_le 𝓛) : Option auxiliary_structure_hypotheses_transcendence_flatness_framework ↪ (Bool ⊕ 𝓛.hensel_lift_structure → F) where
  toFun o k := k.elim (fun b => cond b (option_elim_field_val (o.map fun o => valid_implies_well_formed (ν o)) none) (option_to_f ν o))
    fun k => option_elim_field_val (o.map fun o => valid_implies_well_formed (ν o)) (some k)
  inj' o o' h := Option.map_injective (encode_injective_lattice_matching_encoding.comp ν.injective) (lattice_composite_injective (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma none_maps_to_zero (ν : auxiliary_structure_hypotheses_transcendence_flatness_framework ≃ monotone_predicate_le 𝓛) : option_embedding_into_bool_sum_field ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [option_embedding_into_bool_sum_field, option_elim_field_val, option_to_f]

lemma option_embedding_exists [Fintype structure_main_conditions] [Fintype structure_equiv_lift] (h : card structure_main_conditions ≤ 2 ^ card structure_equiv_lift) :
    ∃ matrix_to_complex : Option structure_main_conditions ↪ (Option structure_equiv_lift → F), matrix_to_complex none = 0 ∧ ∀ t, matrix_to_complex (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := structure_main_conditions) (β := structure_equiv_lift → F) (by simpa using h)
  exact ⟨⟨_, option_elim_injective_lattice_matching_encoding e.injective⟩, rfl, fun _ => rfl⟩

def combine_encodings {tau_condition : Type} (supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework → tau_condition → F) (matrix_to_complex : Option structure_main_conditions → structure_equiv_lift → F) (z : Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)) :
    tau_condition ⊕ structure_equiv_lift ⊕ Unit → F :=
  Sum.elim (supported_by_K_only (z.bind Sum.getLeft?)) (Sum.elim (matrix_to_complex ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    lift_equiv ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma pair_embedding_injective {tau_condition : Type} (supported_by_K_only : Option auxiliary_structure_hypotheses_transcendence_flatness_framework ↪ (tau_condition → F)) (matrix_to_complex : Option structure_main_conditions ↪ (structure_equiv_lift → F)) :
    (combine_encodings supported_by_K_only matrix_to_complex).Injective := by
  intro z z' h
  have h1 := supported_by_K_only.injective (funext fun k => congrFun h (.inl k))
  have h2 := matrix_to_complex.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [combine_encodings, indep_congr_x]
  cases b <;> cases b' <;> simp_all

def extract_option_from_tag (tg : 𝓛.index_data_spec → 𝓛.bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)) (i : transcendence_setup_transcendence_approximation_main 𝓛) : Option structure_main_conditions :=
  (find_first_satisfying (fun s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma tagging_property_under_cardinality [Fintype structure_main_conditions] {monomial_inverse_map : 𝓛.index_data_spec → 𝓛.AuxiliaryDataStructure → F} {tg : 𝓛.index_data_spec → 𝓛.bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)}
    {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition} {v : (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula (𝓛.l + 1)) → p_adic_condition} (hw : tensor_decomposition_property_circuit_complexity_encoding E monomial_inverse_map tg v)
    (h : #{s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.triangular_group_structure * 2 ^ 𝓛.T) :
    valid_assignment tg (extract_option_from_tag tg) := by
  have key : ∀ i t, extract_option_from_tag tg i = some t ↔ ∃ p : 𝓛.index_data_spec × 𝓛.bounded_by_s_class, tg p.1 p.2 = some (.inr (t, true)) ∧
      rank_in_subset (fun s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p =
        Fintype.equivFin _ i := by
    intro i t
    simp only [extract_option_from_tag, Option.bind_eq_some_iff, pred_index_eq_some_iff]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' => ?_, fun t => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, s, hs⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := tg_injective_lattice_matching_encoding_3 hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (Fintype.equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : (fun s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) (j, s) := by
      simp [hs]
    have hc : #{p : 𝓛.index_data_spec × 𝓛.bounded_by_s_class | ((tg p.1 p.2).bind Sum.getRight?).map Prod.snd = some true} ≤
        card (transcendence_setup_transcendence_approximation_main 𝓛) := by
      refine le_trans (card_le_card fun p => ?_) (h.trans ?_)
      · simp only [mem_filter, mem_univ, true_and]
        rcases tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp
      · simp [transcendence_setup_transcendence_approximation_main, mul_comm]
    exact ⟨(Fintype.equivFin _).symm ⟨_, (enumeration_index_lt_card (S := fun s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class =>
      ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) hS).trans_le (by convert hc)⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype structure_main_conditions] [Fintype structure_equiv_lift] {ν : auxiliary_structure_hypotheses_transcendence_flatness_framework ≃ monotone_predicate_le 𝓛} {matrix_to_complex : Option structure_main_conditions ↪ (Option structure_equiv_lift → F)} {hypothesis_structure_nonzero_weights : (ι → F) → Prop}
  {monomial_inverse_map : (ι → F) → 𝓛.index_data_spec → 𝓛.AuxiliaryDataStructure → F} {tg : (ι → F) → 𝓛.index_data_spec → 𝓛.bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)}
  {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition} {v : (ι → F) → (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula (𝓛.l + 1)) → p_adic_condition} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {lookup_via_enumeration : (ι → F) → transcendence_setup_transcendence_approximation_main 𝓛 → Option structure_main_conditions}

lemma extended_encoding_injective (h : encoding_exists hypothesis_structure_nonzero_weights s a) (c0 : matrix_to_complex none = 0) (rk : 𝓛.index_data_spec × 𝓛.bounded_by_s_class → (Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit → κ)
    (hk : ∀ x, hypothesis_structure_nonzero_weights x → ∀ p k, a x (rk p k) = combine_encodings (option_embedding_into_bool_sum_field ν) matrix_to_complex (tg x p.1 p.2) k)
    (h1 : card (𝓛.index_data_spec × 𝓛.bounded_by_s_class) + card (transcendence_setup_transcendence_approximation_main 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card structure_equiv_lift + σ + 10 ^ 5 ≤ q) :
    encoding_exists hypothesis_structure_nonzero_weights (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (transcendence_setup_transcendence_approximation_main 𝓛)) × Option structure_equiv_lift =>
      matrix_to_complex (extract_option_from_tag (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  refine h.compose_with_function ((bracket_structure.nth_element (n := card (transcendence_setup_transcendence_approximation_main 𝓛)) (h1.trans h2) (fun j => rk j (.inr (.inr ())))
    fun j k => rk j (.inr (.inl k))).le (by simp only [Fintype.card_option]; nb) fun _ => rfl) fun x hx => ?_
  funext p
  have hS : (fun j => a x (rk j (.inr (.inr ()))) = 1) =
      fun s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true := by
    funext j
    rw [hk x hx]
    exact ite_bool_eq_one_iff _
  rw [hS, constraint_eval_eq_find_first]
  simp only [extract_option_from_tag, Equiv.apply_symm_apply, hk x hx]
  cases find_first_satisfying (fun s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;>
    simp [combine_encodings, c0]

variable (hw : ∀ x, hypothesis_structure_nonzero_weights x → tensor_decomposition_property_circuit_complexity_encoding E (monomial_inverse_map x) (tg x) (v x)) (ho : ∀ x, hypothesis_structure_nonzero_weights x → valid_assignment (tg x) (lookup_via_enumeration x))
  (c0 : matrix_to_complex none = 0) (c1 : ∀ t, matrix_to_complex (some t) none = 1) (first_coord_increases : transcendence_setup_transcendence_approximation_main 𝓛 → Option structure_equiv_lift → κ)
  (hr : ∀ x, hypothesis_structure_nonzero_weights x → ∀ i k, a x (first_coord_increases i k) = matrix_to_complex (lookup_via_enumeration x i) k)
include hw ho c0 c1 hr

lemma extend_satisfies_property_with_pair_option (h : encoding_exists hypothesis_structure_nonzero_weights s a) (k₀ : κ)
    (rk : 𝓛.index_data_spec × 𝓛.bounded_by_s_class → (Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit → κ)
    (hk : ∀ x, hypothesis_structure_nonzero_weights x → ∀ p k, a x (rk p k) = combine_encodings (option_embedding_into_bool_sum_field ν) matrix_to_complex (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.index_data_spec × 𝓛.bounded_by_s_class) + card (transcendence_setup_transcendence_approximation_main 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card structure_equiv_lift + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : encoding_exists hypothesis_structure_nonzero_weights (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.index_data_spec × 𝓛.bounded_by_s_class) × Option 𝓛.hensel_lift_structure =>
      option_elim_field_val ((build_matching ν (lookup_via_enumeration x) (monomial_inverse_map x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.key_value_decomposition (D := 𝓛.index_data_spec × 𝓛.bounded_by_s_class ⊕ transcendence_setup_transcendence_approximation_main 𝓛 × Bool) (fun y j k => y (rk j k))
    (fun y d k => d.elim (fun j => Sum.elim (fun c => y (rk j (.inl c))) (fun _ => 0) k)
      fun i => Sum.elim (fun _ => 0) (Sum.elim (fun w => y (first_coord_increases i.1 w)) fun _ => cond i.2 (y (first_coord_increases i.1 none)) 0) k)
    (fun y d k => d.elim (fun j => y (rk j (.inl (k.elim (.inl true) .inr))))
      fun i => y (first_coord_increases i.1 none) * option_elim_field_val (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun j k => depends_on_single_coord.projection_2 _) ?_ ?_ (pair_embedding_injective (option_embedding_into_bool_sum_field ν) matrix_to_complex) (fun x z k => option_elim_field_val (z.bind (decode_node ν (lookup_via_enumeration x))) k)
    (fun x j => tg x j.1 j.2)
    (fun x d => d.elim (fun j => ((tg x j.1 j.2).bind Sum.getLeft?).map .inl)
      fun i => (lookup_via_enumeration x i.1).map fun t => .inr (t, i.2))
    (fun x hx j => funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact depends_on_single_coord.projection_2 _ | exact depends_on_single_coord.const _ | exact (depends_on_single_coord.projection_2 (first_coord_increases i none)).map fun v => cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [depends_on_single_coord.projection_2 _, (depends_on_single_coord.projection_2 _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [combine_encodings, hk x hx, e, c0, option_embedding_into_bool_sum_field, option_elim_field_val, decode_inl_of_element (ho x hx)]
    · rcases e : lookup_via_enumeration x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [combine_encodings, hr x hx, e, c0, option_elim_field_val, none_maps_to_zero]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [combine_encodings, hr x hx, e, c1, none_maps_to_zero, decode_inr_restructure (ho x hx) e, indep_congr_x]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl j, by simp [e]⟩
    · exact ⟨.inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (decode_range_characterization (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    omega

lemma extend_satisfies_property_with_fintype_option (h : encoding_exists hypothesis_structure_nonzero_weights s a) (k₀ : κ) (real_span_lie : 𝓛.index_data_spec × 𝓛.bounded_by_s_class → Option 𝓛.hensel_lift_structure → κ)
    (hs : ∀ x, hypothesis_structure_nonzero_weights x → ∀ p k, a x (real_span_lie p k) = option_elim_field_val ((build_matching ν (lookup_via_enumeration x) (monomial_inverse_map x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.seminorm_structure + card (𝓛.index_data_spec × 𝓛.bounded_by_s_class) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : encoding_exists hypothesis_structure_nonzero_weights (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.seminorm_structure × Option (Fin 𝓛.b) =>
      quotient_by_omega ((build_matching ν (lookup_via_enumeration x) (monomial_inverse_map x) (tg x)).source_lookup p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.key_value_decomposition (Q := 𝓛.seminorm_structure) (D := Option (𝓛.index_data_spec × 𝓛.bounded_by_s_class))
    (fun y n k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (first_coord_increases (n.1, r.1) none)) fun _ => 1) * option_elim_field_val (some n) k)
    (fun y d k => d.elim 0 fun p => y (real_span_lie p k)) (fun y d k => d.elim 0 fun p => y (real_span_lie p none) * quotient_by_omega (some p.1.2.1) k)
    ?_ ?_ ?_ lattice_composite_injective (fun x z k => quotient_by_omega (z.bind (build_matching ν (lookup_via_enumeration x) (monomial_inverse_map x) (tg x)).source_lookup) k)
    (fun x n => if encode_node ν (lookup_via_enumeration x) n = none then none else some n)
    (fun x d => d.bind fun p => (build_matching ν (lookup_via_enumeration x) (monomial_inverse_map x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact depends_on_single_coord.const _ | exact (depends_on_single_coord.projection_2 (first_coord_increases (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [depends_on_single_coord.const _, depends_on_single_coord.projection_2 _]
  · rintro (_ | p) k
    exacts [depends_on_single_coord.const _, (depends_on_single_coord.projection_2 (real_span_lie p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩
    · simp [encode_node]
    · funext k
      rcases e : lookup_via_enumeration x (g, r) with _ | t <;> simp [encode_node, hr x hx, e, c0, c1, option_elim_field_val]
    · simp [encode_node]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [option_elim_field_val, quotient_by_omega]
    · refine ⟨funext (hs x hx p), funext fun k => ?_⟩
      rcases e : (build_matching ν (lookup_via_enumeration x) (monomial_inverse_map x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, option_elim_field_val, quotient_by_omega]
      · simp [hs x hx, e, option_elim_field_val, quotient_by_omega, src_lookup_retrieves_index (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : encode_node ν (lookup_via_enumeration x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := eval_some_implies_tg_some (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (src_spec (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [Fintype.card_option]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : encode_node ν (lookup_via_enumeration x) n = none
      · simp [hn, (inverse_map_none_iff_eval_none (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho first_coord_increases hr in
theorem control (hF : bracket_structure s fun x => tensor_eval_helper (option_embedding_into_bool_sum_field ν) matrix_to_complex (monomial_inverse_map x) (tg x))
    (hc : ∀ x, hypothesis_structure_nonzero_weights x → #{p : 𝓛.index_data_spec × 𝓛.bounded_by_s_class | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.triangular_group_structure * 2 ^ 𝓛.T)
    (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card structure_equiv_lift + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    encoding_exists hypothesis_structure_nonzero_weights (s + N * q ^ 100) fun x (y : bool_vec 𝓛.T × Option _) =>
      y.2.elim 1 ((build_matching ν (extract_option_from_tag (tg x)) (monomial_inverse_map x) (tg x)).property_analytic_covering y.1) := by
  have hs := h1.curry_at_pair
  have hn := h1.image_finset_under_embedding_dense_module_evaluation
  have ho : ∀ x, hypothesis_structure_nonzero_weights x → valid_assignment (tg x) (extract_option_from_tag (tg x)) := fun x hx => tagging_property_under_cardinality (hw x hx) (hc x hx)
  have h0 := hF.on.compose_with_function (hypothesis_structure_nonzero_weights := hypothesis_structure_nonzero_weights) (bracket_structure.bounded_select_finite (Empty.elim : Empty → _) fun _ => (1 : F))
    (g := fun _ (_ : Unit) => 1) fun _ _ => rfl
  have hA := extended_encoding_injective (ν := ν) (N := 3 * N) (q := q) (σ := σ) h0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have hB := extend_satisfies_property_with_pair_option (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) hA (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := extend_satisfies_property_with_fintype_option (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) hB (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y => y.2.elim (.inl (.inl (.inl (.inr ())))) fun k => k.elim
    (fun k => k.2.elim (fun l => .inl (.inl (.inl (.inl ((y.1, k.1), .inl l)))))
      fun z => .inl (.inr (((y.1, k.1), z.1), z.2)))
    fun k => .inr ((y.1, k.1), k.2)).le (h1.graph_inl_surjective (by omega)) fun x _ => ?_
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, eigenvalue_bracket_orthogonality⟩⟩ | ⟨u, bound_composed⟩ <;> try rfl
  · rcases e : (build_matching ν (extract_option_from_tag (tg x)) (monomial_inverse_map x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [pairing_data_structure.property_analytic_covering, option_elim_field_val, e]
  · rcases e : (build_matching ν (extract_option_from_tag (tg x)) (monomial_inverse_map x) (tg x)).source_lookup (g, u) with _ | n <;> simp [pairing_data_structure.property_analytic_covering, quotient_by_omega, e]

end lattice_matching_encoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding
