module
public import Proofs.circuit_complexity_encoding_3
public import Proofs.circuit_complexity_encoding_10
public import Proofs.injective_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section

lemma weight_zero_when_point_not_in_image {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    exists_structure_with_range_property (fun _ => 1) ν v p = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [negative_eq_zero fun hj => h ⟨j, hj.2⟩, zero_mul]

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)
abbrev is_constructible_curve := 𝓛.height_pi_product ⊕ Fin 𝓛.triangular_group_structure × Bool ⊕ Fin 𝓛.semiconj_map
abbrev parametrized_smooth_fiber_existence := (Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × Option 𝓛.hensel_lift_structure) ⊕ 𝓛.is_constructible_curve × Option (Fin 𝓛.b)
abbrev strong_valuation_condition := Option (Fin 𝓛.b) ⊕ 𝓛.hensel_lift_structure
abbrev weierstrass_curve_lattice_embedding := (𝓛.height_pi_product ⊕ Fin 𝓛.cubic_rational_function_identity) × 𝓛.strong_valuation_condition

def extend_rw_to (rw : 𝓛.parametrized_smooth_fiber_existence → F) (ad : bool_vec 𝓛.T) (u : 𝓛.is_constructible_curve) : 𝓛.strong_valuation_condition → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.sign_to_pair (ad, u))
def extend_rw_with_c_and_s (c : Fin (𝓛.H + 1)) (rw : 𝓛.parametrized_smooth_fiber_existence → F) (s : 𝓛.W_x_T_l × 𝓛.bounded_by_s_class) : 𝓛.strong_valuation_condition → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (inv_fun_decode 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def combine_extensions_to (c : Fin (𝓛.H + 1)) (rw : 𝓛.parametrized_smooth_fiber_existence → F) (ad : bool_vec 𝓛.T) (ar : 𝓛.weierstrass_curve_lattice_embedding → F) : 𝓛.integral_matrix → 𝓛.strong_valuation_condition → F :=
  Sum.elim (𝓛.extend_rw_with_c_and_s c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.extend_rw_to rw ad (.inr u)))
def group_action_on_matroid (c : Fin (𝓛.H + 1)) (d : 𝓛.strong_valuation_condition → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = inv_fun_decode 𝓛.b c
def perm_preserves_agreement_sets (c : Fin (𝓛.H + 1)) (d : 𝓛.strong_valuation_condition → F) (n : Option 𝓛.seminorm_structure) : Prop :=
  (𝓛.group_action_on_matroid c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.sign_to_pair m k
def recursive_step_recursive_index_decomposition (c : Fin (𝓛.H + 1)) (rw : 𝓛.parametrized_smooth_fiber_existence → F) (d : 𝓛.integral_matrix → 𝓛.strong_valuation_condition → F) (y : 𝓛.centralizing_element → F) : 𝓛.centralizing_element → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (lift_equiv (𝓛.group_action_on_matroid c (d k.1))) (lift_equiv k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end complex_structure_circuit_complexity_encoding

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : pairing_data_structure 𝓛)

def tensor_product_sum (g : bool_vec 𝓛.T) (k : 𝓛.weierstrass_curve_lattice_embedding) : F :=
  exists_structure_with_range_property (fun _ => 1) (𝓛.ψ p.mem_open_map_mul) (fun o => 𝓛.extend_rw_to (p.property_analytic_covering o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma fixed_point_iff_characterization {c : Fin (𝓛.H + 1)} {g : bool_vec 𝓛.T} {d : 𝓛.integral_matrix → 𝓛.strong_valuation_condition → F}
    (h : ∀ i, 𝓛.perm_preserves_agreement_sets c (d i) (p.encode_node c g i)) (y : 𝓛.centralizing_element → F) :
    (∀ k, y k = 𝓛.recursive_step_recursive_index_decomposition c (p.property_analytic_covering g) d y k) ↔ ∀ k, y k = p.color_weight_function c g k := by
  have key : ∀ y : 𝓛.centralizing_element → F, (∀ i, y (.inr (i, .inl true)) = p.color_weight_function c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.recursive_step_recursive_index_decomposition c (p.property_analytic_covering g) d y k = p.color_weight_function c g k := by
    intro y hy k
    rcases k with k | ⟨i, a | t⟩
    · rfl
    · have e := hy i
      simp only [pairing_data_structure.color_weight_function, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      cases a
      · simp only [complex_structure_circuit_complexity_encoding.recursive_step_recursive_index_decomposition, pairing_data_structure.color_weight_function, Sum.elim_inr, Sum.elim_inl, Bool.cond_false, e, prop_to_field_indicator_mul]
        exact prop_to_field_indicator_iff (by simp [and_comm])
      · simp only [complex_structure_circuit_complexity_encoding.recursive_step_recursive_index_decomposition, pairing_data_structure.color_weight_function, Sum.elim_inr, Sum.elim_inl, Bool.cond_true]
        exact prop_to_field_indicator_iff (by simpa using (h i).1)
    · have e := hy i
      simp only [pairing_data_structure.color_weight_function, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      simp only [complex_structure_circuit_complexity_encoding.recursive_step_recursive_index_decomposition, pairing_data_structure.color_weight_function, Sum.elim_inr, e]
      rcases hi : p.encode_node c g i with _ | m
      · simp [negative_eq_zero]
      · simp [positive_eq_one, (h i).2 m hi]
  constructor
  · intro hy
    have hy' : ∀ i, y (.inr (i, .inl true)) = p.color_weight_function c g (.inr (i, .inl true)) := fun i => by
      rw [hy]
      simp only [complex_structure_circuit_complexity_encoding.recursive_step_recursive_index_decomposition, pairing_data_structure.color_weight_function, Sum.elim_inr, Sum.elim_inl, Bool.cond_true, true_or, and_true]
      exact prop_to_field_indicator_iff (h i).1
    exact fun k => (hy k).trans (key y hy' k)
  · intro hy k
    rw [key y (fun i => hy _) k, hy]

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma decode_encode_roundtrip_evaluation_encoding (c : Fin (𝓛.H + 1)) : approx_norm (inv_fun_decode 𝓛.b c) = c :=
  binary_inverse_left (c.2.trans_le hb)

lemma membership_iff_some_c (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) (u : 𝓛.is_constructible_curve) :
    𝓛.group_action_on_matroid c (𝓛.extend_rw_to (p.property_analytic_covering g) g u) ↔ p.source_lookup (g, u) = some c := by
  unfold complex_structure_circuit_complexity_encoding.group_action_on_matroid complex_structure_circuit_complexity_encoding.extend_rw_to
  rcases e : p.source_lookup (g, u) with _ | c'
  · simp [pairing_data_structure.property_analytic_covering, e]
  · simp only [pairing_data_structure.property_analytic_covering, e, Sum.elim_inr, Sum.elim_inl, Option.elim, true_and, Option.some.injEq]
    constructor
    · intro h
      have := congrArg approx_norm h
      rw [decode_encode_roundtrip_evaluation_encoding hb, decode_encode_roundtrip_evaluation_encoding hb] at this
      exact Fin.ext this
    · rintro rfl
      rfl

variable {p} (ok : p.base_change_data)
include ok

omit hb in
lemma inl_inl_decomposition (g : bool_vec 𝓛.T) (q : 𝓛.height_pi_product) (t : Fin 𝓛.b) : p.property_analytic_covering g (.inr (.inl q, some t)) = p.mem_open_map_mul (g, q) t := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 g q)
  simp [pairing_data_structure.property_analytic_covering, pairing_data_structure.mem_open_map_mul, hc]

lemma fiber_cardinality_bound_evaluation_encoding (c : Fin (𝓛.H + 1)) : #{o | approx_norm (p.mem_open_map_mul o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [projection_index_characterization ok hb] using ok.2.2.2.2 c
lemma bounded_by_H_plus_one (o : bool_vec 𝓛.T × 𝓛.height_pi_product) : approx_norm (p.mem_open_map_mul o) < 𝓛.H + 1 := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 o.1 o.2)
  rw [(projection_index_characterization ok hb o c).2 hc]
  exact c.2

variable (hψ : 𝓛.main_inductive_structure_p_adic_valuation_galois_2)
include hψ

lemma conditional_choice_satisfies_predicate (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) (a : 𝓛.height_pi_product ⊕ Fin 𝓛.cubic_rational_function_identity) {S : bool_vec 𝓛.T × 𝓛.height_pi_product → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.mem_open_map_mul o = (g, a) ∧ p.source_lookup (o.1, .inl o.2) = some c) :
    𝓛.perm_preserves_agreement_sets c (fun k => p.tensor_product_sum g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (psi_property_construction ok hψ hb).inj
  have hrec : ∀ o, 𝓛.ψ p.mem_open_map_mul o = (g, a) →
      (fun k => p.tensor_product_sum g (a, k)) = 𝓛.extend_rw_to (p.property_analytic_covering o.1) o.1 (.inl o.2) := fun o ho => by
    funext k
    simp only [pairing_data_structure.tensor_product_sum, ← ho, eval_at_index_of_support inj]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := (hS _).1 hex.choose_spec
    rw [hrec _ h1]
    refine ⟨by simpa using (membership_iff_some_c p hb c _ _).2 h2, ?_⟩
    rintro m ⟨⟩ k
    rfl
  · refine ⟨⟨fun hA => ?_, fun h => absurd rfl h⟩, fun m h => nomatch h⟩
    by_cases is_match_at : ∃ o, 𝓛.ψ p.mem_open_map_mul o = (g, a)
    · obtain ⟨o, ho⟩ := is_match_at
      rw [hrec o ho, membership_iff_some_c p hb] at hA
      exact (hex ⟨o, (hS o).2 ⟨ho, hA⟩⟩).elim
    · have := hA.1
      simp only [pairing_data_structure.tensor_product_sum, weight_zero_when_point_not_in_image _ is_match_at] at this
      exact (zero_ne_one this).elim

lemma construction_from_composition (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) (i : 𝓛.integral_matrix) :
    𝓛.perm_preserves_agreement_sets c (𝓛.combine_extensions_to c (p.property_analytic_covering g) g (p.tensor_product_sum g) i) (p.encode_node c g i) := by
  rcases i with s | q | r | u
  · rcases hs : p.src (g, c, s.1) s.2 with _ | n
    · simp [complex_structure_circuit_complexity_encoding.perm_preserves_agreement_sets, complex_structure_circuit_complexity_encoding.group_action_on_matroid, complex_structure_circuit_complexity_encoding.combine_extensions_to, complex_structure_circuit_complexity_encoding.extend_rw_with_c_and_s, pairing_data_structure.property_analytic_covering, pairing_data_structure.encode_node, hs]
    · simp [complex_structure_circuit_complexity_encoding.perm_preserves_agreement_sets, complex_structure_circuit_complexity_encoding.group_action_on_matroid, complex_structure_circuit_complexity_encoding.combine_extensions_to, complex_structure_circuit_complexity_encoding.extend_rw_with_c_and_s, pairing_data_structure.property_analytic_covering, pairing_data_structure.encode_node, hs]
  · exact conditional_choice_satisfies_predicate hb ok hψ c g (.inl (c, q)) (S := fun o => 𝓛.ψ p.mem_open_map_mul o = (g, .inl (c, q)))
      fun o => ⟨fun h => ⟨h, (psi_property_construction ok hψ hb).cell o g (c, q) h⟩, And.left⟩
  · exact conditional_choice_satisfies_predicate hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [complex_structure_circuit_complexity_encoding.perm_preserves_agreement_sets, complex_structure_circuit_complexity_encoding.combine_extensions_to, pairing_data_structure.encode_node, Sum.elim_inr]
    split_ifs with h
    · refine ⟨by simpa using (membership_iff_some_c p hb c g (.inr u)).2 h, ?_⟩
      rintro m ⟨⟩ k
      rfl
    · exact ⟨by simpa using h ∘ (membership_iff_some_c p hb c g (.inr u)).1, fun m h => nomatch h⟩
end pairing_data_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding
