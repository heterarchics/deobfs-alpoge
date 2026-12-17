module
public import Proofs.circuit_complexity_encoding_3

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

lemma bipartite_coloring_equivalence {J N T V : Type} (nm : J → Option N) (restrict_to_left_component : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {first_coord_increases : J → F} {tg : J → T} {embed_fin_d_to_V : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → first_coord_increases i = of_submodule (restrict_to_left_component i))
    (divisibility_property_for_object : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (restrict_to_left_component i ↔ restrict_to_left_component k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (restrict_to_left_component k ↔ ¬ restrict_to_left_component i))
    (complex_sign_to_zmod2 : ∀ i n, nm i = some n → ¬ restrict_to_left_component i → embed_fin_d_to_V i = val n) :
    pair_collision_property ac first_coord_increases tg embed_fin_d_to_V ↔ ∀ i n, nm i = some n → restrict_to_left_component i → embed_fin_d_to_V i = val n := by
  have h_tg_injective : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [divisibility_property_for_object i n hi, divisibility_property_for_object k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, boolean_component_weight, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (h_tg_injective i j n m hi hm).1 ht
    rw [boolean_component_weight, complex_sign_to_zmod2 j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, positive_eq_one hl, positive_eq_one hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have boolean_component_weight : ∀ k, nm k = some n → embed_fin_d_to_V k = val n := fun k hk => by
      by_cases hl : restrict_to_left_component k
      · exact h k n hk hl
      · exact complex_sign_to_zmod2 k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (h_tg_injective i j n n hn hj).2 rfl, ?_, by rw [boolean_component_weight i hn, boolean_component_weight j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : restrict_to_left_component i
      · rw [positive_eq_one hl, negative_eq_zero (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [negative_eq_zero hl, positive_eq_one (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (h_tg_injective i k n m hn hm).1 ht
      by_cases e : restrict_to_left_component k ↔ restrict_to_left_component i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma eval_at_index_of_support {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    quotient_shifted_product (fun _ => 1) ν v (ν j) = v j := by
  simp [quotient_shifted_product, hν.eq_iff, indicator_delta_right]

lemma complex_structure_circuit_complexity_encoding.lattice_map_injective_circuit_complexity_encoding_3 (𝓛 : complex_structure_circuit_complexity_encoding) : 𝓛.sign_to_pair.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} {p : pairing_data_structure 𝓛}

lemma source_lookup_characterization (hp : p.valid_encoding_structure_conditional_midpoint_protocol) {n : 𝓛.is_norm_on_R2} {c : Fin (𝓛.H + 1)} :
    p.source_lookup n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold source_lookup
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.source_index_type × 𝓛.subexponential_growth, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma projection_index_characterization (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : bool_vec 𝓛.T × 𝓛.height_pi_product) (c : Fin (𝓛.H + 1)) :
    fin_function_fin_equiv_combinatorics (p.def_reindex_slice o) = c ↔ p.source_lookup (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [def_reindex_slice, hd, Option.elim]
  rw [binary_inverse_left (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

structure valuation_data_entropy_decomposition_determinant_3 (p : pairing_data_structure 𝓛) : Prop where
  inj : (𝓛.ψ p.def_reindex_slice).Injective
  cell : ∀ o g q, 𝓛.ψ p.def_reindex_slice o = (g, .inl q) → p.source_lookup (o.1, .inl o.2) = some q.1

lemma index_shift_operator (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : 𝓛.good_key_property) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.valuation_data_entropy_decomposition_determinant_3 := by
  have h := hψ p.def_reindex_slice (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [projection_index_characterization hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      rw [(projection_index_characterization hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (projection_index_characterization hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : bool_vec 𝓛.T} {n : 𝓛.is_norm_on_R2}

lemma left_case_lookup_equals_source {s : 𝓛.W_x_T_l × 𝓛.subexponential_growth} : p.encode_node c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma psi_lookup_inl_characterization (hψ : p.valuation_data_entropy_decomposition_determinant_3) {q : Fin 𝓛.π} : p.encode_node c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.def_reindex_slice o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [encode_node, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma psi_lookup_inr_inl_characterization (hψ : p.valuation_data_entropy_decomposition_determinant_3) {r : Fin 𝓛.quadratic_fourier_condition} : p.encode_node c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.def_reindex_slice o = (g, .inr r) ∧ p.source_lookup (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [encode_node, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

lemma right_inr_inr_inr_lookup_characterization {u : Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.rescale_modulus} : p.encode_node c g (.inr (.inr (.inr u))) = some n ↔
    p.source_lookup (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [encode_node, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def inverse_index_map (p : pairing_data_structure 𝓛) (n : 𝓛.is_norm_on_R2) : bool_vec 𝓛.T × 𝓛.pair_of_type :=
  n.2.elim (fun q => ((𝓛.ψ p.def_reindex_slice (n.1, q)).1, .inr ((𝓛.ψ p.def_reindex_slice (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma inverse_index_never_left : ¬ (p.inverse_index_map n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [inverse_index_map]

lemma psi_lookup_right_component (hψ : p.valuation_data_entropy_decomposition_determinant_3) {i : bool_vec 𝓛.T × 𝓛.pair_of_type} (hi : ¬ i.2.isLeft) :
    p.encode_node c i.1 i.2 = some n ↔ i = p.inverse_index_map n ∧ p.source_lookup n = some c := by
  constructor
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [psi_lookup_inl_characterization hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [inverse_index_map, ho], hψ.cell o g (c, q) ho⟩
    · rw [psi_lookup_inr_inl_characterization hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [inverse_index_map, ho], hc⟩
    · rw [right_inr_inr_inr_lookup_characterization]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.def_reindex_slice (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [inverse_index_map, Sum.elim_inl, hk, Sum.map_inl]
        exact (psi_lookup_inl_characterization hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [inverse_index_map, Sum.elim_inl, hk, Sum.map_inr]
        exact (psi_lookup_inr_inl_characterization hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact right_inr_inr_inr_lookup_characterization.2 ⟨hc, rfl⟩

lemma psi_lookup_uniqueness (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (i k : bool_vec 𝓛.T × 𝓛.pair_of_type) (hi : p.encode_node c i.1 i.2 = some n)
    (hk : p.encode_node c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((psi_lookup_right_component hψ h).1 hi).1, ((psi_lookup_right_component hψ ((not_congr e).1 h)).1 hk).1]

lemma psi_lookup_complement_exists (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (i : bool_vec 𝓛.T × 𝓛.pair_of_type) (hi : p.encode_node c i.1 i.2 = some n) :
    ∃ k : bool_vec 𝓛.T × 𝓛.pair_of_type, p.encode_node c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (source_lookup_characterization hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.inverse_index_map n, (psi_lookup_right_component hψ inverse_index_never_left).2 ⟨rfl, hc⟩, by simp [inverse_index_never_left]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (source_lookup_characterization hp).1 ((psi_lookup_right_component hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end pairing_data_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding
