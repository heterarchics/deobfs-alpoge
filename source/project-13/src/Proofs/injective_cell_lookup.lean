module

public import Proofs.circuit_complexity_encoding_2

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma bipolar_value_characterization {J N T V : Type} (nm : J → Option N) (restrict_to_left_component : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {first_coord_increases : J → F} {tg : J → T} {twisted_sum_map : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → first_coord_increases i = ite_one_zero (restrict_to_left_component i))
    (divisibility_property_for_object : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (restrict_to_left_component i ↔ restrict_to_left_component k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (restrict_to_left_component k ↔ ¬ restrict_to_left_component i))
    (complex_sign_to_zmod2 : ∀ i n, nm i = some n → ¬ restrict_to_left_component i → twisted_sum_map i = val n) :
    pair_collision_property ac first_coord_increases tg twisted_sum_map ↔ ∀ i n, nm i = some n → restrict_to_left_component i → twisted_sum_map i = val n := by
  have T_r_determine_point : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [divisibility_property_for_object i n hi, divisibility_property_for_object k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, transition_matrix_e7_padic_matrix_and_dense_action, e, r, v, -⟩ := h i (act i n hi)
    have hj := T_r_determine_point i j n hi transition_matrix_e7_padic_matrix_and_dense_action e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (complex_sign_to_zmod2 j n hj fun det_valuation => r (prop_to_field_indicator_iff (iff_of_true li det_valuation)))
  · intro h i independent_x
    have all : ∀ k n, nm k = some n → twisted_sum_map k = val n := fun k n hk => by
      by_cases valuation_extension_property_via_adjoin : restrict_to_left_component k
      exacts [h k n hk valuation_extension_property_via_adjoin, complex_sign_to_zmod2 k n hk valuation_extension_property_via_adjoin]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 independent_x)
    obtain ⟨j, hj, det_valuation⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [divisibility_property_for_object i n hi, divisibility_property_for_object j n hj], ?_, by rw [all i n hi, all j n hj], fun k ack_monotone_add e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : restrict_to_left_component i <;> simp [det_valuation, li]
    · have hk := T_r_determine_point i k n hi ack_monotone_add e
      by_cases valuation_extension_property_via_adjoin : restrict_to_left_component k ↔ restrict_to_left_component i
      · exact .inl (huniq k i n hk hi valuation_extension_property_via_adjoin)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma apply_at_support {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) ν v (ν j) = v j := by
  simp only [indicator_weighted_sum_circuit_complexity_encoding, true_and, hν.eq_iff, sum_ite_eq_right]

lemma complex_structure_circuit_complexity_encoding.lattice_map_injective_circuit_complexity_encoding_2 (𝓛 : complex_structure_circuit_complexity_encoding) : 𝓛.sign_to_pair.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace elimination_data_witt_vector_valuation_filtration_3
variable {𝓛 : complex_structure_circuit_complexity_encoding} {p : elimination_data_witt_vector_valuation_filtration_3 𝓛}

lemma cell_lookup_iff_source (hp : p.valid_encoding_structure_conditional_midpoint_protocol) {n : 𝓛.is_norm_on_R2} {c : Fin (𝓛.H + 1)} :
    p.source_lookup n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold source_lookup
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.source_index_type × 𝓛.subexponential_growth, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma cell_lookup_via_offset (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : bool_vec 𝓛.T × 𝓛.height_pi_product) (c : Fin (𝓛.H + 1)) :
    fin_function_fin_equiv_combinatorics (p.def_reindex_slice o) = c ↔ p.source_lookup (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [def_reindex_slice, hd, Option.elim_some, encode_decode_roundtrip_combinatorics (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure valuation_data_entropy_decomposition_determinant_3 (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) : Prop where
  inj : (𝓛.ψ p.def_reindex_slice).Injective
  cell : ∀ o g q, 𝓛.ψ p.def_reindex_slice o = (g, .inl q) → p.source_lookup (o.1, .inl o.2) = some q.1

lemma construct_injective_cell_structure (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : 𝓛.good_key_property) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.valuation_data_entropy_decomposition_determinant_3 := by
  obtain ⟨h1, h2⟩ := hψ p.def_reindex_slice (fun c => by simpa only [cell_lookup_via_offset hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(cell_lookup_via_offset hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (cell_lookup_via_offset hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : bool_vec 𝓛.T} {n : 𝓛.is_norm_on_R2}

lemma left_case_lookup_equals_source {s : 𝓛.W_x_T_l × 𝓛.subexponential_growth} : p.encode_node c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma right_inl_lookup_characterization (hψ : p.valuation_data_entropy_decomposition_determinant_3) {q : Fin 𝓛.π} : p.encode_node c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.def_reindex_slice o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [encode_node, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma right_inr_inl_lookup_characterization (hψ : p.valuation_data_entropy_decomposition_determinant_3) {r : Fin 𝓛.quadratic_fourier_condition} : p.encode_node c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.def_reindex_slice o = (g, .inr r) ∧ p.source_lookup (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [encode_node, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma right_inr_inr_inr_lookup_characterization {u : Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.semiconj_map} : p.encode_node c g (.inr (.inr (.inr u))) = some n ↔
    p.source_lookup (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [encode_node, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def inverse_index_map (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) (n : 𝓛.is_norm_on_R2) : bool_vec 𝓛.T × 𝓛.pair_of_type :=
  n.2.elim (fun q => ((𝓛.ψ p.def_reindex_slice (n.1, q)).1, .inr ((𝓛.ψ p.def_reindex_slice (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma inverse_index_never_left : ¬ (p.inverse_index_map n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [inverse_index_map]

lemma right_branch_lookup_iff_inverse (hψ : p.valuation_data_entropy_decomposition_determinant_3) {i : bool_vec 𝓛.T × 𝓛.pair_of_type} (hi : ¬ i.2.isLeft) :
    p.encode_node c i.1 i.2 = some n ↔ i = p.inverse_index_map n ∧ p.source_lookup n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (right_inl_lookup_characterization hψ).1 h
      exact ⟨by simp [inverse_index_map, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (right_inr_inl_lookup_characterization hψ).1 h
      exact ⟨by simp [inverse_index_map, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := right_inr_inr_inr_lookup_characterization.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.def_reindex_slice (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [inverse_index_map, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (right_inl_lookup_characterization hψ).2 ⟨_, ho, rfl⟩
      · exact (right_inr_inl_lookup_characterization hψ).2 ⟨_, ho, hc, rfl⟩
    · exact right_inr_inr_inr_lookup_characterization.2 ⟨hc, rfl⟩

lemma right_branch_lookup_uniqueness (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (i k : bool_vec 𝓛.T × 𝓛.pair_of_type) (hi : p.encode_node c i.1 i.2 = some n)
    (hk : p.encode_node c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((right_branch_lookup_iff_inverse hψ li).1 hi).1.trans ((right_branch_lookup_iff_inverse hψ (mt e.2 li)).1 hk).1.symm

lemma exists_complementary_side_lookup (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (i : bool_vec 𝓛.T × 𝓛.pair_of_type) (hi : p.encode_node c i.1 i.2 = some n) :
    ∃ k : bool_vec 𝓛.T × 𝓛.pair_of_type, p.encode_node c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.inverse_index_map n, (right_branch_lookup_iff_inverse hψ inverse_index_never_left).2 ⟨rfl, (cell_lookup_iff_source hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false inverse_index_never_left (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (cell_lookup_iff_source hp).1 ((right_branch_lookup_iff_inverse hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end elimination_data_witt_vector_valuation_filtration_3

end
end entropy_decomposition_determinant.circuit_complexity_encoding
