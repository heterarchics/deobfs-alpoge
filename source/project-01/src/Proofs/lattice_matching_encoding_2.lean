module

public import Proofs.circuit_complexity_encoding_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.nil_list

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {delta_integrality_condition mu_bound_def : Type}

abbrev closure_under_ops_analytic_closure_operations (𝓛 : complex_structure_circuit_complexity_encoding) := bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.hermitian_bilinear_form_pure)
abbrev transcendence_setup_transcendence_approximation_main (𝓛 : complex_structure_circuit_complexity_encoding) := bool_vec 𝓛.T × Fin 𝓛.poly_roots_set

structure valid_assignment {source_index_type quasi_norm_structure I : Type} (tg : source_index_type → quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)) (decode_dyadic_level : I → Option mu_bound_def) : Prop where
  inj : ∀ i i' t, decode_dyadic_level i = some t → decode_dyadic_level i' = some t → i = i'
  used : ∀ t, (∃ i, decode_dyadic_level i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : delta_integrality_condition ≃ closure_under_ops_analytic_closure_operations 𝓛) (decode_dyadic_level : transcendence_setup_transcendence_approximation_main 𝓛 → Option mu_bound_def)
def encode_node (n : 𝓛.dimension_parameters) : Option (delta_integrality_condition ⊕ mu_bound_def × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (decode_dyadic_level (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def decode_node (z : delta_integrality_condition ⊕ mu_bound_def × Bool) : Option 𝓛.dimension_parameters :=
  if h : ∃ n, encode_node ν decode_dyadic_level n = some z then some h.choose else none
def build_matching (val_le_sup : 𝓛.source_index_type → 𝓛.primrec_family_exists → F) (tg : 𝓛.source_index_type → 𝓛.quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)) : elimination_data_witt_vector_valuation_filtration_3 𝓛 :=
  ⟨val_le_sup, fun j s => (tg j s).bind (decode_node ν decode_dyadic_level)⟩
def option_to_f (o : Option delta_integrality_condition) : F := is_unit_of_is_unit_submodule (∃ w : bool_vec 𝓛.T × 𝓛.height_pi_product, o = some (ν.symm (w.1, .inl w.2)))
def phi_satisfies_property (o : closure_under_ops_analytic_closure_operations 𝓛) : 𝓛.dimension_parameters := (o.1, o.2.map id .inr)

lemma encode_wrap_roundtrip (o : delta_integrality_condition) : encode_node ν decode_dyadic_level (phi_satisfies_property (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [encode_node, phi_satisfies_property]
lemma pair_construction_is_injective : (phi_satisfies_property (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [phi_satisfies_property]

variable {ν decode_dyadic_level} {val_le_sup : 𝓛.source_index_type → 𝓛.primrec_family_exists → F} {tg : 𝓛.source_index_type → 𝓛.quasi_norm_structure → Option (delta_integrality_condition ⊕ mu_bound_def × Bool)} (ho : valid_assignment tg decode_dyadic_level)
include ho

lemma encode_node_injective {n n' z} (h : encode_node ν decode_dyadic_level n = some z) (h' : encode_node ν decode_dyadic_level n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : encode_node ν decode_dyadic_level n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [encode_node, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : decode_dyadic_level (g, r) with _ | t <;> rcases e' : decode_dyadic_level (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma decode_encode_galois {z n} : decode_node ν decode_dyadic_level z = some n ↔ encode_node ν decode_dyadic_level n = some z := by
  unfold decode_node
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (encode_node_injective ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma src_spec {j s n} : (build_matching ν decode_dyadic_level val_le_sup tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ encode_node ν decode_dyadic_level n = some z := by
  simp only [build_matching, Option.bind_eq_some_iff, decode_encode_galois ho]

lemma decode_inl_x (o : delta_integrality_condition) : decode_node ν decode_dyadic_level (.inl o) = some (phi_satisfies_property (ν o)) := (decode_encode_galois ho).2 (encode_wrap_roundtrip ..)
lemma decode_inr_x {i t} (h : decode_dyadic_level i = some t) (b) :
    decode_node ν decode_dyadic_level (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (decode_encode_galois ho).2 (by simp [encode_node, h])

variable [Fintype mu_bound_def] {E : (𝓛.sequence_growth_condition → F) → weight_data} {v : (delta_integrality_condition → galois_setting (𝓛.l + 1)) → weight_data} (hw : consistency_condition_circuit_complexity_encoding E val_le_sup tg v)
include hw

omit ho in
lemma tg_injective_lattice_matching_encoding_2 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma used_iff_tagged (t b) : (∃ i, decode_dyadic_level i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma lookup_some_implies_tg_some {n z} (h : encode_node ν decode_dyadic_level n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (used_iff_tagged ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [encode_node] at h
    exact ⟨_, h.1⟩

lemma src_some_implies_lookup_some {j s n} (h : (build_matching ν decode_dyadic_level val_le_sup tg).src j s = some n) :
    (build_matching ν decode_dyadic_level val_le_sup tg).source_lookup n = some j.2.1 := by
  have e : ∃ p : 𝓛.source_index_type × 𝓛.quasi_norm_structure, (build_matching ν decode_dyadic_level val_le_sup tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (src_spec ho).1 h
  obtain ⟨z', a', b'⟩ := (src_spec ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [elimination_data_witt_vector_valuation_filtration_3.source_lookup, dite_eq_left e, (tg_injective_lattice_matching_encoding_2 hw a a').1]

lemma lookup_none_iff_src_none {n} : (build_matching ν decode_dyadic_level val_le_sup tg).source_lookup n = none ↔ encode_node ν decode_dyadic_level n = none := by
  rcases e : encode_node ν decode_dyadic_level n with _ | z
  · simp [elimination_data_witt_vector_valuation_filtration_3.source_lookup, src_spec ho, e]
  · obtain ⟨j, s, h⟩ := lookup_some_implies_tg_some ho hw e
    simp [src_some_implies_lookup_some ho hw ((src_spec ho).2 ⟨z, h, e⟩)]

lemma lookup_some_implies_tg_match {n c} (h : (build_matching ν decode_dyadic_level val_le_sup tg).source_lookup n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = encode_node ν decode_dyadic_level n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (lookup_none_iff_src_none (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := lookup_some_implies_tg_some ho hw e
  exact ⟨j, s, Option.some.inj ((src_some_implies_lookup_some ho hw ((src_spec ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma sum_weight_bound_lattice_matching_encoding : ∑ p, wt (fun s => option_to_f ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => option_to_f ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.source_index_type × 𝓛.quasi_norm_structure | option_to_f ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.source_index_type)]
  have k : ∀ p : 𝓛.source_index_type × 𝓛.quasi_norm_structure, ∃ w : Option (bool_vec 𝓛.T × 𝓛.height_pi_product), option_to_f ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : option_to_f ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (tg_injective_lattice_matching_encoding_2 hw b b').1 (tg_injective_lattice_matching_encoding_2 hw b b').2

lemma fiber_card_bound_lattice_matching_encoding_2 (c) : #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | (build_matching ν decode_dyadic_level val_le_sup tg).source_lookup (o.1, .inl o.2) = some c} ≤
    ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt fun s => option_to_f ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt (fun s => option_to_f ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (bool_vec 𝓛.T × 𝓛.W_x_T_l) × 𝓛.quasi_norm_structure | option_to_f ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := bool_vec 𝓛.T × 𝓛.W_x_T_l)]
  rw [e, ← card_image_of_injective _ (f := fun o : bool_vec 𝓛.T × 𝓛.height_pi_product =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (delta_integrality_condition ⊕ mu_bound_def × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := lookup_some_implies_tg_match ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact bool_to_field_eq_one_iff_circuit_complexity_encoding_3.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma main_bound_under_hypotheses_lattice_matching_encoding (h4 : card 𝓛.quasi_norm_structure ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : bool_vec 𝓛.T × 𝓛.W_x_T_l, wt (fun s => option_to_f ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => option_to_f ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.quasi_norm_structure) :
    (build_matching ν decode_dyadic_level val_le_sup tg).density_condition_good_points_density := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (src_spec ho).1 h
    obtain ⟨z', a', b'⟩ := (src_spec ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact tg_injective_lattice_matching_encoding_2 hw a a'
  · simp [lookup_none_iff_src_none ho hw, encode_node]
  · simp [lookup_none_iff_src_none ho hw, encode_node]
  · simp [lookup_none_iff_src_none ho hw, encode_node]
  · refine (fiber_card_bound_lattice_matching_encoding_2 ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := sum_weight_bound_lattice_matching_encoding (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma val_evaluation (w : closure_under_ops_analytic_closure_operations 𝓛 → galois_setting (𝓛.l + 1)) : (build_matching ν decode_dyadic_level val_le_sup tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, decode_dyadic_level i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (used_iff_tagged ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (used_iff_tagged ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : transcendence_setup_transcendence_approximation_main 𝓛, (build_matching ν decode_dyadic_level val_le_sup tg).source_lookup (i.1, .inr (.inl (i.2, false))) = none ↔ decode_dyadic_level i = none :=
    fun i => by simp [lookup_none_iff_src_none ho hw, encode_node]
  rw [hw.2.2, elimination_data_witt_vector_valuation_filtration_3.val]
  simp only [un, cn]
  refine (sum_bijection_preservation (fun y i => (decode_dyadic_level i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [build_matching]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, decode_inl_x ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (used_iff_tagged ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, decode_inr_x ho hi]
      simp [hi]
  · by_cases q : ∃ i, decode_dyadic_level i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, decode_dyadic_level i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : decode_dyadic_level i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, decode_dyadic_level i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end lattice_matching_encoding
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
