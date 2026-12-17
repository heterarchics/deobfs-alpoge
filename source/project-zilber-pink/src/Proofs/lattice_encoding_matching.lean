module
public import Proofs.circuit_complexity_encoding_3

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
variable {𝓛 : complex_structure_circuit_complexity_encoding} {auxiliary_structure_hypotheses_transcendence_flatness_framework structure_main_conditions : Type}

abbrev monotone_predicate_le (𝓛 : complex_structure_circuit_complexity_encoding) := bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map)
abbrev transcendence_setup_transcendence_approximation_main (𝓛 : complex_structure_circuit_complexity_encoding) := bool_vec 𝓛.T × Fin 𝓛.triangular_group_structure

structure valid_assignment {index_data_spec bounded_by_s_class I : Type} (tg : index_data_spec → bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)) (lookup_via_enumeration : I → Option structure_main_conditions) : Prop where
  inj : ∀ i i' t, lookup_via_enumeration i = some t → lookup_via_enumeration i' = some t → i = i'
  used : ∀ t, (∃ i, lookup_via_enumeration i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : auxiliary_structure_hypotheses_transcendence_flatness_framework ≃ monotone_predicate_le 𝓛) (lookup_via_enumeration : transcendence_setup_transcendence_approximation_main 𝓛 → Option structure_main_conditions)
def encode_node (n : 𝓛.seminorm_structure) : Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (lookup_via_enumeration (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def decode_node (z : auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool) : Option 𝓛.seminorm_structure :=
  if h : ∃ n, encode_node ν lookup_via_enumeration n = some z then some h.choose else none
def build_matching (monomial_inverse_map : 𝓛.index_data_spec → 𝓛.AuxiliaryDataStructure → F) (tg : 𝓛.index_data_spec → 𝓛.bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)) : pairing_data_structure 𝓛 :=
  ⟨monomial_inverse_map, fun j s => (tg j s).bind (decode_node ν lookup_via_enumeration)⟩
def option_to_f (o : Option auxiliary_structure_hypotheses_transcendence_flatness_framework) : F := lift_equiv (∃ w : bool_vec 𝓛.T × 𝓛.height_pi_product, o = some (ν.symm (w.1, .inl w.2)))
def valid_implies_well_formed (o : monotone_predicate_le 𝓛) : 𝓛.seminorm_structure := (o.1, o.2.map id .inr)

lemma decode_inl_roundtrip (o : auxiliary_structure_hypotheses_transcendence_flatness_framework) : encode_node ν lookup_via_enumeration (valid_implies_well_formed (ν o)) = some (.inl o) := by
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [encode_node, valid_implies_well_formed, ← hx]
lemma encode_injective_lattice_matching_encoding : (valid_implies_well_formed (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [valid_implies_well_formed]

variable {ν lookup_via_enumeration} {monomial_inverse_map : 𝓛.index_data_spec → 𝓛.AuxiliaryDataStructure → F} {tg : 𝓛.index_data_spec → 𝓛.bounded_by_s_class → Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)} (ho : valid_assignment tg lookup_via_enumeration)
include ho

lemma decode_unique {n n' z} (h : encode_node ν lookup_via_enumeration n = some z) (h' : encode_node ν lookup_via_enumeration n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [encode_node] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma encode_decode_inverse_lattice_matching_encoding {z n} : decode_node ν lookup_via_enumeration z = some n ↔ encode_node ν lookup_via_enumeration n = some z := by
  unfold decode_node
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (decode_unique ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma src_spec {j s n} : (build_matching ν lookup_via_enumeration monomial_inverse_map tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ encode_node ν lookup_via_enumeration n = some z := by
  simp only [build_matching, Option.bind_eq_some_iff, encode_decode_inverse_lattice_matching_encoding ho]

lemma decode_inl_of_element (o : auxiliary_structure_hypotheses_transcendence_flatness_framework) : decode_node ν lookup_via_enumeration (.inl o) = some (valid_implies_well_formed (ν o)) := by
  exact (encode_decode_inverse_lattice_matching_encoding ho).2 (decode_inl_roundtrip ν lookup_via_enumeration o)
lemma decode_inr_restructure {i t} (h : lookup_via_enumeration i = some t) (b) :
    decode_node ν lookup_via_enumeration (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (encode_decode_inverse_lattice_matching_encoding ho).2 (by simp [encode_node, h])

variable [Fintype structure_main_conditions] {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition} {v : (auxiliary_structure_hypotheses_transcendence_flatness_framework → boolean_formula (𝓛.l + 1)) → p_adic_condition} (hw : tensor_decomposition_property_circuit_complexity_encoding E monomial_inverse_map tg v)
include hw

omit ho in
lemma tg_injective_lattice_matching_encoding_3 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.index_data_spec × 𝓛.bounded_by_s_class) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma decode_range_characterization (t b) : (∃ i, lookup_via_enumeration i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma eval_some_implies_tg_some {n z} (h : encode_node ν lookup_via_enumeration n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [encode_node] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (decode_range_characterization ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma src_lookup_unique {j s j' s' n} (h : (build_matching ν lookup_via_enumeration monomial_inverse_map tg).src j s = some n)
    (h' : (build_matching ν lookup_via_enumeration monomial_inverse_map tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (src_spec ho).1 h
  obtain ⟨z', hz', hn'⟩ := (src_spec ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact tg_injective_lattice_matching_encoding_3 hw hz hz'

lemma src_lookup_retrieves_index {j s n} (h : (build_matching ν lookup_via_enumeration monomial_inverse_map tg).src j s = some n) :
    (build_matching ν lookup_via_enumeration monomial_inverse_map tg).source_lookup n = some j.2.1 := by
  have he : ∃ s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class, (build_matching ν lookup_via_enumeration monomial_inverse_map tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [pairing_data_structure.source_lookup, dite_eq_left he, (src_lookup_unique ho hw he.choose_spec h).1]

lemma inverse_map_none_iff_eval_none {n} : (build_matching ν lookup_via_enumeration monomial_inverse_map tg).source_lookup n = none ↔ encode_node ν lookup_via_enumeration n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := eval_some_implies_tg_some ho hw hz
    simp [src_lookup_retrieves_index ho hw ((src_spec ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (src_spec ho).1 hs
    simp [h] at hz

lemma inverse_map_some_implies_tg_witness {n c} (h : (build_matching ν lookup_via_enumeration monomial_inverse_map tg).source_lookup n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = encode_node ν lookup_via_enumeration n := by
  have kernel_nonzero : encode_node ν lookup_via_enumeration n ≠ none := fun hn => by simp [(inverse_map_none_iff_eval_none ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 kernel_nonzero
  obtain ⟨j, s, hs⟩ := eval_some_implies_tg_some ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [src_lookup_retrieves_index ho hw ((src_spec ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma weight_sum_bound_lattice_matching_encoding : ∑ p, wt (fun s => option_to_f ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => option_to_f ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.index_data_spec × 𝓛.bounded_by_s_class | option_to_f ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (bool_vec 𝓛.T × 𝓛.height_pi_product)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, option_to_f, indicator_prop_eq_one_iff, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, option_to_f, indicator_prop_eq_one_iff, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := tg_injective_lattice_matching_encoding_3 hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (bool_vec 𝓛.T × 𝓛.height_pi_product)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma fiber_card_bound_lattice_matching_encoding_3 (c) : #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | (build_matching ν lookup_via_enumeration monomial_inverse_map tg).source_lookup (o.1, .inl o.2) = some c} ≤
    ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt fun s => option_to_f ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt (fun s => option_to_f ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (bool_vec 𝓛.T × 𝓛.W_x_T_l) × 𝓛.bounded_by_s_class | option_to_f ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((bool_vec 𝓛.T × 𝓛.W_x_T_l) × 𝓛.bounded_by_s_class)).filter
        fun x => option_to_f ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := inverse_map_some_implies_tg_witness ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [encode_node])⟩
          simp only [option_to_f, indicator_prop_eq_one_iff]
          exact ⟨o, by simp [hs, encode_node]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

lemma inverse_map_property_under_cardinality_and_sum_bounds (h4 : card 𝓛.bounded_by_s_class ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt (fun s => option_to_f ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => option_to_f ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.bounded_by_s_class) :
    (build_matching ν lookup_via_enumeration monomial_inverse_map tg).base_change_data := by
  refine ⟨fun n j s j' s' h h' => src_lookup_unique ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [inverse_map_none_iff_eval_none ho hw, encode_node]
  · simp [inverse_map_none_iff_eval_none ho hw, encode_node]
  · simp [inverse_map_none_iff_eval_none ho hw, encode_node]
  · refine (fiber_card_bound_lattice_matching_encoding_3 ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (weight_sum_bound_lattice_matching_encoding hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

lemma val_evaluation_formula (w : monotone_predicate_le 𝓛 → boolean_formula (𝓛.l + 1)) : (build_matching ν lookup_via_enumeration monomial_inverse_map tg).val E w = v fun o => w (ν o) := by
  have rules_z : ∀ i, (build_matching ν lookup_via_enumeration monomial_inverse_map tg).source_lookup (i.1, .inr (.inl (i.2, false))) = none ↔ lookup_via_enumeration i = none :=
    fun i => by rw [inverse_map_none_iff_eval_none ho hw]; simp [encode_node]
  have fiber_sign_card_bound : ∀ (y : structure_main_conditions → boolean_formula (𝓛.l + 1)) j s, ((build_matching ν lookup_via_enumeration monomial_inverse_map tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (lookup_via_enumeration (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [build_matching, hz]
    · rw [show (build_matching ν lookup_via_enumeration monomial_inverse_map tg).src j s = some (valid_implies_well_formed (ν o)) by simp [build_matching, hz, decode_inl_of_element ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [valid_implies_well_formed, hx]
    · obtain ⟨i, hi⟩ := (decode_range_characterization ho hw t b).2 ⟨j, s, hz⟩
      rw [show (build_matching ν lookup_via_enumeration monomial_inverse_map tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [build_matching, hz, decode_inr_restructure ho hi]]
      simp [hi]
  rw [hw.2.2, pairing_data_structure.val]
  symm
  refine sum_bijection_preservation (fun y i => (lookup_via_enumeration i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(rules_z i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (fiber_sign_card_bound y j s) k
  · funext t
    by_cases ht : ∃ i, lookup_via_enumeration i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((decode_range_characterization ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, lookup_via_enumeration i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (decode_range_characterization ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : lookup_via_enumeration i with _ | t
      · exact (hy' i ((rules_z i).2 hi)).symm
      · have h : ∃ i, lookup_via_enumeration i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end lattice_matching_encoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding
