module

public import Proofs.lattice_matching_encoding_2
public import Proofs.encoding_existence
public import Proofs.complexity_cardinality_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.valuation_trivial

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {option_bool_fin_pair_type option_bool_fin_sum_type diagram_energy_bounds ι κ : Type}

def option_elim_field_val (z : Option 𝓛.is_norm_on_R2) : Option 𝓛.coproduct_type → F := z.elim 0 fun n k => k.elim 1 (𝓛.sign_to_pair n)
def fin_option_elim_field_val (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (inv_fun_decode 𝓛.b c)

lemma encode_nat_injective : (𝓛.sign_to_pair).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma injective_lattice_matching_encoding : (option_elim_field_val (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (encode_nat_injective (funext fun k => congrFun h (some k)))

def option_embedding_into_bool_sum_field (ν : option_bool_fin_pair_type ≃ stabilized_up_to_n 𝓛) : Option option_bool_fin_pair_type ↪ (Bool ⊕ 𝓛.coproduct_type → F) where
  toFun o k := k.elim (fun b => cond b (option_elim_field_val (o.map fun o => phi_satisfies_property (ν o)) none) (option_to_f ν o))
    fun k => option_elim_field_val (o.map fun o => phi_satisfies_property (ν o)) (some k)
  inj' o o' h := Option.map_injective (pair_construction_is_injective.comp ν.injective) (injective_lattice_matching_encoding (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma option_embedding_evaluates_to_zero_at_none (ν : option_bool_fin_pair_type ≃ stabilized_up_to_n 𝓛) : option_embedding_into_bool_sum_field ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [indicator_of_false (by simp), rfl, rfl]

lemma exists_option_injection [Fintype option_bool_fin_sum_type] [Fintype diagram_energy_bounds] (h : card option_bool_fin_sum_type ≤ 2 ^ card diagram_energy_bounds) :
    ∃ option_indexed_sequence : Option option_bool_fin_sum_type ↪ (Option diagram_energy_bounds → F), option_indexed_sequence none = 0 ∧ ∀ t, option_indexed_sequence (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (option_bool_fin_sum_type ↪ (diagram_energy_bounds → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def combine_encodings {theta_shifted_by_characteristic : Type} (supported_by_K_only : Option option_bool_fin_pair_type → theta_shifted_by_characteristic → F) (option_indexed_sequence : Option option_bool_fin_sum_type → diagram_energy_bounds → F) (z : Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) :
    theta_shifted_by_characteristic ⊕ diagram_energy_bounds ⊕ Unit → F :=
  Sum.elim (supported_by_K_only (z.bind Sum.getLeft?)) (Sum.elim (option_indexed_sequence ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    ite_one_zero ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma combine_encodings_injective {theta_shifted_by_characteristic : Type} (supported_by_K_only : Option option_bool_fin_pair_type ↪ (theta_shifted_by_characteristic → F)) (option_indexed_sequence : Option option_bool_fin_sum_type ↪ (diagram_energy_bounds → F)) :
    (combine_encodings supported_by_K_only option_indexed_sequence).Injective := fun z z' h => by
  have h1 := supported_by_K_only.injective (funext fun k => congrFun h (.inl k))
  have h2 := option_indexed_sequence.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [combine_encodings, Sum.elim_inr, eq_one_iff_prop, bool_to_field_eq_one_iff_circuit_complexity_encoding_3] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def extract_option_from_tag (tg : 𝓛.source_index_type → 𝓛.subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)) (i : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛) : Option option_bool_fin_sum_type :=
  (find_first_satisfying (fun s : 𝓛.source_index_type × 𝓛.subexponential_growth => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma extract_option_satisfies_property [Fintype option_bool_fin_sum_type] {val_le_sup : 𝓛.source_index_type → 𝓛.AuxiliaryDataStructure → F} {tg : 𝓛.source_index_type → 𝓛.subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)}
    {E : (𝓛.index_type_third_coproduct → F) → nnreal_weighted_index} {v : (option_bool_fin_pair_type → boolean_formula (𝓛.l + 1)) → nnreal_weighted_index} (hw : consistency_condition_circuit_complexity_encoding E val_le_sup tg v)
    (h : #{s : 𝓛.source_index_type × 𝓛.subexponential_growth | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.option_eval_logheight * 2 ^ 𝓛.T) :
    valid_assignment tg (extract_option_from_tag tg) := by
  let S := fun s : 𝓛.source_index_type × 𝓛.subexponential_growth => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, extract_option_from_tag tg i = some t ↔
      ∃ s : 𝓛.source_index_type × 𝓛.subexponential_growth, tg s.1 s.2 = some (.inr (t, true)) ∧ rank_in_subset S s = Fintype.equivFin _ i := fun i t => by
    simp only [extract_option_from_tag, Option.bind_eq_some_iff (f := fun s : 𝓛.source_index_type × 𝓛.subexponential_growth => Option.map _ _), pred_index_eq_some_iff]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (tg_injective_lattice_matching_encoding_2 hw b b').1 (tg_injective_lattice_matching_encoding_2 hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : rank_in_subset S (j, s) < card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛) := by
      refine (rank_lt_card (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype option_bool_fin_sum_type] [Fintype diagram_energy_bounds] {ν : option_bool_fin_pair_type ≃ stabilized_up_to_n 𝓛} {option_indexed_sequence : Option option_bool_fin_sum_type ↪ (Option diagram_energy_bounds → F)} {quadruple_with_auxiliary_type : (ι → F) → Prop}
  {val_le_sup : (ι → F) → 𝓛.source_index_type → 𝓛.AuxiliaryDataStructure → F} {tg : (ι → F) → 𝓛.source_index_type → 𝓛.subexponential_growth → Option (option_bool_fin_pair_type ⊕ option_bool_fin_sum_type × Bool)}
  {E : (𝓛.index_type_third_coproduct → F) → nnreal_weighted_index} {v : (ι → F) → (option_bool_fin_pair_type → boolean_formula (𝓛.l + 1)) → nnreal_weighted_index} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {decode_dyadic_level : (ι → F) → nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛 → Option option_bool_fin_sum_type}

lemma extend_to_larger_domain (h : encoding_exists quadruple_with_auxiliary_type s a) (c0 : option_indexed_sequence none = 0) (rk : 𝓛.source_index_type × 𝓛.subexponential_growth → (Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit → κ)
    (hk : ∀ x, quadruple_with_auxiliary_type x → ∀ p k, a x (rk p k) = combine_encodings (option_embedding_into_bool_sum_field ν) option_indexed_sequence (tg x p.1 p.2) k)
    (h1 : card (𝓛.source_index_type × 𝓛.subexponential_growth) + card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card diagram_energy_bounds + σ + 10 ^ 5 ≤ q) :
    encoding_exists quadruple_with_auxiliary_type (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛)) × Option diagram_energy_bounds =>
      option_indexed_sequence (extract_option_from_tag (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.encoding_compose (transcendental_extension_class_valuation_derivation_degree.nth_element (J := 𝓛.source_index_type × 𝓛.subexponential_growth) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option diagram_energy_bounds) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, combine_encodings, Sum.elim_inr, Sum.elim_inl, ite_bool_eq_one_iff, constraint_eval_eq_find_first, extract_option_from_tag, Equiv.apply_symm_apply]
    cases find_first_satisfying (J := 𝓛.source_index_type × 𝓛.subexponential_growth) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, quadruple_with_auxiliary_type x → consistency_condition_circuit_complexity_encoding E (val_le_sup x) (tg x) (v x)) (ho : ∀ x, quadruple_with_auxiliary_type x → valid_assignment (tg x) (decode_dyadic_level x))
  (c0 : option_indexed_sequence none = 0) (c1 : ∀ t, option_indexed_sequence (some t) none = 1) (first_coord_increases : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛 → Option diagram_energy_bounds → κ)
  (hr : ∀ x, quadruple_with_auxiliary_type x → ∀ i k, a x (first_coord_increases i k) = option_indexed_sequence (decode_dyadic_level x i) k)
include hw ho c0 c1 hr

lemma extend_to_larger_domain_with_sigma (h : encoding_exists quadruple_with_auxiliary_type s a) (k₀ : κ)
    (rk : 𝓛.source_index_type × 𝓛.subexponential_growth → (Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit → κ)
    (hk : ∀ x, quadruple_with_auxiliary_type x → ∀ p k, a x (rk p k) = combine_encodings (option_embedding_into_bool_sum_field ν) option_indexed_sequence (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.source_index_type × 𝓛.subexponential_growth) + card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card diagram_energy_bounds + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : encoding_exists quadruple_with_auxiliary_type (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.source_index_type × 𝓛.subexponential_growth) × Option 𝓛.coproduct_type =>
      option_elim_field_val ((build_matching ν (decode_dyadic_level x) (val_le_sup x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.encoding_key_value (D := 𝓛.source_index_type × 𝓛.subexponential_growth ⊕ nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (first_coord_increases i.1 k)) fun _ => y (first_coord_increases i.1 none) * ite_one_zero (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (first_coord_increases i.1 none) * option_elim_field_val (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .block_to_move _) ?_ ?_ (combine_encodings_injective (option_embedding_into_bool_sum_field ν) option_indexed_sequence) (fun x z => option_elim_field_val (z.bind (decode_node ν (decode_dyadic_level x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (decode_dyadic_level x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.block_to_move _, .const _, .const _, .const _, .block_to_move _, (depends_on_single_coord.block_to_move _).map (· * _)]
  · rintro (p | i) k
    exacts [.block_to_move _, (depends_on_single_coord.block_to_move _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, combine_encodings]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (option_embedding_evaluates_to_zero_at_none ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, decode_inl_x (ho x hx)]; cases k <;> rfl
    · rcases e : decode_dyadic_level x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, option_elim_field_val]⟩
        rintro (k | k | k) <;> simp [c0, option_embedding_evaluates_to_zero_at_none]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, option_embedding_evaluates_to_zero_at_none]
        · rw [Option.map_some, Option.bind_some, decode_inr_x (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (used_iff_tagged (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma extend_to_larger_domain_with_fin (h : encoding_exists quadruple_with_auxiliary_type s a) (k₀ : κ) (int_to_zmod_reduction : 𝓛.source_index_type × 𝓛.subexponential_growth → Option 𝓛.coproduct_type → κ)
    (hs : ∀ x, quadruple_with_auxiliary_type x → ∀ p k, a x (int_to_zmod_reduction p k) = option_elim_field_val ((build_matching ν (decode_dyadic_level x) (val_le_sup x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.is_norm_on_R2 + card (𝓛.source_index_type × 𝓛.subexponential_growth) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : encoding_exists quadruple_with_auxiliary_type (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.is_norm_on_R2 × Option (Fin 𝓛.b) =>
      fin_option_elim_field_val ((build_matching ν (decode_dyadic_level x) (val_le_sup x) (tg x)).source_lookup p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.encoding_key_value (D := Option (𝓛.source_index_type × 𝓛.subexponential_growth)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.is_norm_on_R2) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (first_coord_increases (n.1, r.1) none)) fun _ => 1) *
      option_elim_field_val (some n) k)
    (fun y d => d.elim 0 fun p k => y (int_to_zmod_reduction p k)) (fun y d => d.elim 0 fun p k => y (int_to_zmod_reduction p none) * fin_option_elim_field_val (some p.1.2.1) k)
    ?_ ?_ ?_ injective_lattice_matching_encoding (fun x z => fin_option_elim_field_val (z.bind (build_matching ν (decode_dyadic_level x) (val_le_sup x) (tg x)).source_lookup))
    (fun x n => (encode_node ν (decode_dyadic_level x) n).map fun _ => n)
    (fun x d => d.bind fun p => (build_matching ν (decode_dyadic_level x) (val_le_sup x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (depends_on_single_coord.block_to_move _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .block_to_move _]
  · rintro (_ | p) k
    exacts [.const _, (depends_on_single_coord.block_to_move _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [encode_node, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases decode_dyadic_level x (g, r.1) <;> simp [c0, c1, option_elim_field_val]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (build_matching ν (decode_dyadic_level x) (val_le_sup x) (tg x)).src p.1 p.2 with _ | n
    · simp [option_elim_field_val, fin_option_elim_field_val]
    · simp [option_elim_field_val, src_some_implies_lookup_some (ho x hx) (hw x hx) e]
  · rcases e : encode_node ν (decode_dyadic_level x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := lookup_some_implies_tg_some (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (src_spec (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : encode_node ν (decode_dyadic_level x) p.1 with _ | z
    · rw [(lookup_none_iff_src_none (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho first_coord_increases hr in
theorem control (hF : transcendental_extension_class_valuation_derivation_degree s fun x => eval_weighted_pair (option_embedding_into_bool_sum_field ν) option_indexed_sequence (val_le_sup x) (tg x))
    (hc : ∀ x, quadruple_with_auxiliary_type x → #{p : 𝓛.source_index_type × 𝓛.subexponential_growth | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.option_eval_logheight * 2 ^ 𝓛.T)
    (h1 : integer_matrix_height_bounds 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card diagram_energy_bounds + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    encoding_exists quadruple_with_auxiliary_type (s + N * q ^ 100) fun x (y : bool_vec 𝓛.T × Option _) =>
      y.2.elim 1 ((build_matching ν (extract_option_from_tag (tg x)) (val_le_sup x) (tg x)).combined_evaluation_function y.1) := by
  have ho := fun x hx => extract_option_satisfies_property (hw x hx) (hc x hx)
  have n1 := h1.curry_at_pair
  have shift_two := h1.identity_basis
  have g_at_base := (hF.on (quadruple_with_auxiliary_type := quadruple_with_auxiliary_type)).encoding_compose (g := fun _ (_ : Unit) => 1) (transcendental_extension_class_valuation_derivation_degree.bounded_select_finite Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := extend_to_larger_domain (tg := tg) (ν := ν) (N := 3 * N) (q := q) g_at_base c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := extend_to_larger_domain_with_sigma (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have eta2_over_eta3_cubed := extend_to_larger_domain_with_fin (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (eta2_over_eta3_cubed.proj fun y : bool_vec 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.card_sum_le_nq_pow_100 (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [pairing_data_structure.combined_evaluation_function, option_elim_field_val, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases pairing_data_structure.src _ _ _ <;> rfl
  · simp only [pairing_data_structure.combined_evaluation_function, fin_option_elim_field_val, Option.elim_some, Sum.elim_inr]
    cases pairing_data_structure.source_lookup _ _ <;> rfl

end lattice_matching_encoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding
