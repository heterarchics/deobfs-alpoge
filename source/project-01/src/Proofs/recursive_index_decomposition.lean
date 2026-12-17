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
noncomputable section

lemma fiber_sum_at_injective_point {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) ν v p = v j := by
  subst h
  simp only [indicator_weighted_sum_circuit_complexity_encoding, true_and, hν.eq_iff]
  exact sum_ite_eq_right j v
lemma fiber_sum_at_miss_point {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [indicator_of_false fun e => h ⟨j, e.2⟩, zero_mul]

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)
abbrev is_constructible_curve := 𝓛.height_pi_product ⊕ Fin 𝓛.poly_roots_set × Bool ⊕ Fin 𝓛.hermitian_bilinear_form_pure
abbrev index_type_recursive_index_decomposition_3 := (Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × Option 𝓛.coproduct_type) ⊕ 𝓛.is_constructible_curve × Option (Fin 𝓛.b)
abbrev grid_or_option_type := Option (Fin 𝓛.b) ⊕ 𝓛.coproduct_type
abbrev weierstrass_curve_lattice_embedding := (𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) × 𝓛.grid_or_option_type

def extend_rw_to (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (ad : bool_vec 𝓛.T) (u : 𝓛.is_constructible_curve) : 𝓛.grid_or_option_type → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.arith_term_encode (ad, u))
def extend_rw_with_c_and_s (c : Fin (𝓛.H + 1)) (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (s : 𝓛.W_x_T_l × 𝓛.quasi_norm_structure) : 𝓛.grid_or_option_type → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (inv_fun_decode 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def combine_extensions_to (c : Fin (𝓛.H + 1)) (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (ad : bool_vec 𝓛.T) (ar : 𝓛.weierstrass_curve_lattice_embedding → F) : 𝓛.bounded_valuation_growth → 𝓛.grid_or_option_type → F :=
  Sum.elim (𝓛.extend_rw_with_c_and_s c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.extend_rw_to rw ad (.inr u)))
def group_action_on_matroid (c : Fin (𝓛.H + 1)) (d : 𝓛.grid_or_option_type → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = inv_fun_decode 𝓛.b c
def perm_preserves_agreement_sets (c : Fin (𝓛.H + 1)) (d : 𝓛.grid_or_option_type → F) (n : Option 𝓛.dimension_parameters) : Prop :=
  (𝓛.group_action_on_matroid c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.arith_term_encode m k
def recursive_step_recursive_index_decomposition (c : Fin (𝓛.H + 1)) (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (d : 𝓛.bounded_valuation_growth → 𝓛.grid_or_option_type → F) (y : 𝓛.integral_valuation_lift → F) : 𝓛.integral_valuation_lift → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (is_unit_of_is_unit_submodule (𝓛.group_action_on_matroid c (d k.1))) (is_unit_of_is_unit_submodule k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end complex_structure_circuit_complexity_encoding

namespace elimination_data_witt_vector_valuation_filtration_3
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : elimination_data_witt_vector_valuation_filtration_3 𝓛)

def tensor_product_sum (g : bool_vec 𝓛.T) (k : 𝓛.weierstrass_curve_lattice_embedding) : F :=
  indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ p.F_b_relation) (fun o => 𝓛.extend_rw_to (p.combined_evaluation_function o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma fixed_point_equivalence {c : Fin (𝓛.H + 1)} {g : bool_vec 𝓛.T} {d : 𝓛.bounded_valuation_growth → 𝓛.grid_or_option_type → F}
    (h : ∀ i, 𝓛.perm_preserves_agreement_sets c (d i) (p.encode_node c g i)) (y : 𝓛.integral_valuation_lift → F) :
    (∀ k, y k = 𝓛.recursive_step_recursive_index_decomposition c (p.combined_evaluation_function g) d y k) ↔ ∀ k, y k = p.color_weight_function c g k := by
  have act : ∀ i, (is_unit_of_is_unit_submodule (𝓛.group_action_on_matroid c (d i)) : F) = p.color_weight_function c g (.inr (i, .inl true)) := fun i =>
    prop_to_field_indicator_iff (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.color_weight_function c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.recursive_step_recursive_index_decomposition c (p.combined_evaluation_function g) d y k = p.color_weight_function c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [complex_structure_circuit_complexity_encoding.recursive_step_recursive_index_decomposition, e, color_weight_function, prop_to_field_indicator_mul, and_comm]
    · exact act i
    · simp only [complex_structure_circuit_complexity_encoding.recursive_step_recursive_index_decomposition, e, color_weight_function, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.encode_node c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma decode_inverse_of_encode (c : Fin (𝓛.H + 1)) : fin_function_fin_equiv_combinatorics (inv_fun_decode 𝓛.b c) = c := encode_decode_roundtrip_combinatorics (c.2.trans_le hb)

lemma encode_iff_lookup_some (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) (u : 𝓛.is_constructible_curve) :
    𝓛.group_action_on_matroid c (𝓛.extend_rw_to (p.combined_evaluation_function g) g u) ↔ p.source_lookup (g, u) = some c := by
  simp only [complex_structure_circuit_complexity_encoding.group_action_on_matroid, complex_structure_circuit_complexity_encoding.extend_rw_to, combined_evaluation_function, Sum.elim_inl, Sum.elim_inr]
  rcases p.source_lookup (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← decode_inverse_of_encode hb c, ← decode_inverse_of_encode hb c']; exact congrArg fin_function_fin_equiv_combinatorics e

variable {p} (ok : p.density_condition_good_points_density)
include ok

omit hb in
lemma encode_inr_inl_eq_pair (g : bool_vec 𝓛.T) (q : 𝓛.height_pi_product) (t : Fin 𝓛.b) : p.combined_evaluation_function g (.inr (.inl q, some t)) = p.F_b_relation (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [combined_evaluation_function, F_b_relation, e]

lemma value_bound_lemma (o : bool_vec 𝓛.T × 𝓛.height_pi_product) (c : Fin (𝓛.H + 1)) : fin_function_fin_equiv_combinatorics (p.F_b_relation o) = c ↔ p.source_lookup (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [F_b_relation, e, decode_inverse_of_encode hb, Fin.ext_iff]
lemma fiber_card_bound_evaluation_encoding (c : Fin (𝓛.H + 1)) : #{o | fin_function_fin_equiv_combinatorics (p.F_b_relation o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [value_bound_lemma hb ok] using ok.2.2.2.2 c
lemma decode_bounded_by_H (o : bool_vec 𝓛.T × 𝓛.height_pi_product) : fin_function_fin_equiv_combinatorics (p.F_b_relation o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(value_bound_lemma hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.good_key_property)
include hψ

lemma witness_exists_for_encoding (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) (a : 𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) {S : bool_vec 𝓛.T × 𝓛.height_pi_product → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.F_b_relation o = (g, a) ∧ p.source_lookup (o.1, .inl o.2) = some c) :
    𝓛.perm_preserves_agreement_sets c (fun k => p.tensor_product_sum g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.F_b_relation (fiber_card_bound_evaluation_encoding hb ok) (decode_bounded_by_H hb ok)).1
  have is_match_at : ∀ o, 𝓛.ψ p.F_b_relation o = (g, a) → (fun k => p.tensor_product_sum g (a, k)) = 𝓛.extend_rw_to (p.combined_evaluation_function o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => fiber_sum_at_injective_point inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [is_match_at _ e]
    refine ⟨by simpa using (p.encode_iff_lookup_some hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.F_b_relation o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [is_match_at o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.encode_iff_lookup_some hb ..).1 a'⟩⟩ h
    · exact absurd ((fiber_sum_at_miss_point _ h').symm.trans a'.1) zero_ne_one

lemma encoding_surjectivity_witness (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) (i : 𝓛.bounded_valuation_growth) :
    𝓛.perm_preserves_agreement_sets c (𝓛.combine_extensions_to c (p.combined_evaluation_function g) g (p.tensor_product_sum g) i) (p.encode_node c g i) := by
  rcases i with s | q | r | u
  · simp only [complex_structure_circuit_complexity_encoding.perm_preserves_agreement_sets, complex_structure_circuit_complexity_encoding.group_action_on_matroid, complex_structure_circuit_complexity_encoding.combine_extensions_to, complex_structure_circuit_complexity_encoding.extend_rw_with_c_and_s, combined_evaluation_function, encode_node, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [complex_structure_circuit_complexity_encoding.combine_extensions_to, encode_node, Sum.elim_inr, Sum.elim_inl]
    exact witness_exists_for_encoding hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (value_bound_lemma hb ok o c).1
      ((hψ p.F_b_relation (fiber_card_bound_evaluation_encoding hb ok) (decode_bounded_by_H hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [complex_structure_circuit_complexity_encoding.combine_extensions_to, encode_node, Sum.elim_inr, Sum.elim_inl]
    exact witness_exists_for_encoding hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [complex_structure_circuit_complexity_encoding.perm_preserves_agreement_sets, complex_structure_circuit_complexity_encoding.combine_extensions_to, encode_node, Sum.elim_inr, p.encode_iff_lookup_some hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end elimination_data_witt_vector_valuation_filtration_3

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
