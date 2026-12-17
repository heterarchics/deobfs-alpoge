module

public import Proofs.permutation_index_pullback
public import Proofs.extension_agreement

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma toLex_lt_iff {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma perm_value_at_last {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : valuation_compatible_data f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((toLex_lt_iff ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, toLex_lt_iff] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev grid_or_option_type (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev place_type_measure_minkowski_constructions (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev bounded_by_m (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev extended_index_type_sieve_bilinear_intersection_axioms (G B β : ℕ) := bounded_by_m G B ×ₗ Fin (β + 1)

def slice_function (r : Fin L) (v : grid_or_option_type L h Kv → F) : ℕ := fin_function_fin_equiv_combinatorics fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → grid_or_option_type L h Kv → F} {Y : I' → grid_or_option_type L h Kv → F} {src : I' → I}

lemma property_equiv_via_surjection (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) : compatible_complex_real_algebra_structure Y ↔ compatible_complex_real_algebra_structure X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma monotone_valued_index_transfer [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      slice_function r (Y p) ≤ slice_function r (Y q) ∧ (slice_function r (Y p) = slice_function r (Y q) → src p < src q))
    (c : auxiliary_data_transcendence_bounded_freeness (r.1 + 1 ≤ ·.1.1) X) : auxiliary_data_transcendence_bounded_freeness (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 sum_type_cardinality_bound a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ⟨t, j⟩ ht
  obtain ⟨box_power, box_scalar_multiple⟩ := h2 p q l1 a1 a2
  obtain ⟨card_le_two_pow_threshold, complex_expression_le_bound⟩ := h2 q u sum_type_cardinality_bound a2 a3
  have e : slice_function r (Y p) = slice_function r (Y u) := congrArg fin_function_fin_equiv_combinatorics (funext fun b => a_le_t_minus_invR_times_J_with_Q (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (encode_injective_combinatorics (box_power.antisymm (e ▸ card_le_two_pow_threshold))) j
  have := c _ _ _ (box_scalar_multiple (by omega)) (complex_expression_le_bound (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => a_le_t_minus_invR_times_J_with_Q t (Nat.le_of_succ_le o)) _ ht
end

lemma B_plus_one_le_two_pow_h_plus_B_plus_one : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv → F) (g : Fin (G + 1)) (y : place_type_measure_minkowski_constructions (2 ^ h + B) β × grid_or_option_type L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => inv_fun_decode h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma ext_preserves_property_permutation_extension (g : Fin (G + 1)) (y : place_type_measure_minkowski_constructions (2 ^ h + B) β × grid_or_option_type L h Kv) : depends_on_single_coord (ext · g y) :=
  depends_on_single_coord.depends_on_single_coord_if (fun _ => .G_base_variable _) fun _ => .const _

lemma ext_small_index_eq (x : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE B_plus_one_le_two_pow_h_plus_B_plus_one b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma ext_large_index_eq (x : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => inv_fun_decode h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure spec_structure_permutation_extension (r : Fin L) (x : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv → F) (σ : Fin (G + 1) → Equiv.Perm (place_type_measure_minkowski_constructions (2 ^ h + B) β))
    (a : bounded_by_m G (2 ^ h + B) → Fin (β + 1) → grid_or_option_type L h Kv → F) (ρ : Equiv.Perm (bounded_by_m G (2 ^ h + B))) : Prop where
  hσ : ∀ g, valuation_compatible_data (fun p => slice_function r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : valuation_compatible_data (fun u => slice_function r (a u (.last β))) ρ

namespace spec_structure_permutation_extension
variable {r : Fin L} {x : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (place_type_measure_minkowski_constructions (2 ^ h + B) β)}
  {a : bounded_by_m G (2 ^ h + B) → Fin (β + 1) → grid_or_option_type L h Kv → F} {ρ : Equiv.Perm (bounded_by_m G (2 ^ h + B))}
  (P : spec_structure_permutation_extension r x σ a ρ)
include P

lemma sum_map_inl_x {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE B_plus_one_le_two_pow_h_plus_B_plus_one c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((ext_large_index_eq _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma valuation_const_on_active {u i} (o : a u i (.inr none) = 1) : slice_function r (a u i) = slice_function r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.sum_map_inl_x o
  have lt : slice_function r (a (toLex (g, b)) i) < 2 ^ h := encode_lt_two_pow _
  rw [P.ha, P.ha]
  refine perm_value_at_last (P.hσ g) b i ⟨slice_function r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((toLex_lt_iff ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg fin_function_fin_equiv_combinatorics (funext fun t => (ext_large_index_eq _ _ _ _ _ (by simp; omega)).trans ?_)).trans (encode_decode_roundtrip_combinatorics lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : extended_index_type_sieve_bilinear_intersection_axioms G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : slice_function r (a (ρ p.1) p.2) < slice_function r (a (ρ q.1) q.2) ∨
      slice_function r (a (ρ p.1) p.2) = slice_function r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.valuation_const_on_active a1, P.valuation_const_on_active a2, toLex_lt_iff]
  rcases (toLex_lt_iff p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma evaluated_atom : ∃ src : bounded_by_m G (2 ^ h + B) → Fin (β + 1) → extended_index_type_sieve_bilinear_intersection_axioms G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → slice_function r (a u i) = slice_function r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! pointwise_subset_of_family_eq pointwise_sum_lift k using fun g b i => P.sum_map_inl_x (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, pointwise_subset_of_family_eq u.1 u.2 i), pointwise_sum_lift u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => ext_small_index_eq ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [toLex_lt_iff, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((toLex_lt_iff ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, toLex_lt_iff] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma mvpoly_eq_sum_monomials_from_support (p : extended_index_type_sieve_bilinear_intersection_axioms G B β) : ∃ u : extended_index_type_sieve_bilinear_intersection_axioms G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE B_plus_one_le_two_pow_h_plus_B_plus_one p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => ext_small_index_eq ..))).symm⟩

theorem spec : (compatible_complex_real_algebra_structure (fun p : extended_index_type_sieve_bilinear_intersection_axioms G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ compatible_complex_real_algebra_structure x.curry) ∧
    (auxiliary_data_transcendence_bounded_freeness (r.1 + 1 ≤ ·.1.1) x.curry → auxiliary_data_transcendence_bounded_freeness (r.1 ≤ ·.1.1) fun p : extended_index_type_sieve_bilinear_intersection_axioms G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.evaluated_atom
  refine ⟨property_equiv_via_surjection (fun p => s1 _ _) P.mvpoly_eq_sum_monomials_from_support, monotone_valued_index_transfer r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end spec_structure_permutation_extension

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.permutation_extension
