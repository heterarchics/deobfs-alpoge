module

public import Proofs.permutation_reindex_bound
public import Proofs.consistency_transitivity

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma lex_order_pair_iff {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  exact Prod.Lex.toLex_lt_toLex

private lemma lex_surjective {α : Type} (u : Lex α) : ∃ s, u = toLex s := ⟨_, (toLex_ofLex u).symm⟩

lemma perm_value_last_coord {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : good_tuple_structure_polynomial_representation_and_determinant_solvers f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra kernel_nonzero
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) ((lex_order_pair_iff _ _ _ _).2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e => kernel_nonzero (e ▸ rfl)⟩))).resolve_right (kernel_nonzero ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := lex_surjective (σ.symm (toLex (c, j)))
    rw [Equiv.symm_apply_eq, eq_comm] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [lex_order_pair_iff] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hσ using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e =>
    congrArg Prod.snd (toLex.injective ((hσ j).symm.trans (e ▸ hσ j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev strong_valuation_condition (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev transcendental_witness (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev shift_le_out (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev separating_model_data (G B β : ℕ) := shift_le_out G B ×ₗ Fin (β + 1)

def slice_function (r : Fin L) (v : strong_valuation_condition L h Kv → F) : ℕ := approx_norm fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → strong_valuation_condition L h Kv → F} {Y : I' → strong_valuation_condition L h Kv → F} {src : I' → I}

lemma equiv_property_transfer (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    compatible_complex_real_algebra_structure Y ↔ compatible_complex_real_algebra_structure X := by
  constructor
  · intro c p q hp hq ht
    obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at hp hq ht ⊢
    exact c p' q' hp hq ht
  · intro c p q hp hq ht
    have e := h1 p hp
    have e' := h1 q hq
    simp only [e, e'] at hp hq ht ⊢
    exact c _ _ hp hq ht

lemma monotone_rank_transfer [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      slice_function r (Y p) ≤ slice_function r (Y q) ∧ (slice_function r (Y p) = slice_function r (Y q) → src p < src q))
    (c : weight_split_data (r.1 + 1 ≤ ·.1.1) X) : weight_split_data (r.1 ≤ ·.1.1) Y := by
  intro p q u of_symm_c rational_units_to_U_map hp hq hu e ⟨t, b⟩ ht
  have slice_function_eq : slice_function r (Y p) = slice_function r (Y u) := congrArg approx_norm (funext fun b => e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q of_symm_c hp hq
  obtain ⟨d2, s2⟩ := h2 q u rational_units_to_U_map hq hu
  have dpq : slice_function r (Y p) = slice_function r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (encoding_injective_combinatorics dpq) b
  · have a1 := s1 dpq
    have a2 := s2 (by omega)
    simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ a1 a2 hp hq hu (fun t ht => e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma bound_B_plus_one_le_pow : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : separating_model_data G B β × strong_valuation_condition L h Kv → F) (g : Fin (G + 1)) (y : transcendental_witness (2 ^ h + B) β × strong_valuation_condition L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => inv_fun_decode h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma ext_well_defined (g : Fin (G + 1)) (y : transcendental_witness (2 ^ h + B) β × strong_valuation_condition L h Kv) : depends_on_single_coord (ext · g y) := by
  unfold ext; exact depends_on_single_coord.if_else_measurable (fun _ => depends_on_single_coord.projection_2 _) fun _ => depends_on_single_coord.const _

lemma ext_cast_le_unfold (x : separating_model_data G B β × strong_valuation_condition L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE bound_B_plus_one_le_pow b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma ext_high_index_unfold (x : separating_model_data G B β × strong_valuation_condition L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => inv_fun_decode h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma ext_curry_rank_formula (r : Fin L) (x : separating_model_data G B β × strong_valuation_condition L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    slice_function r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  unfold slice_function
  simp only [Function.curry, ext_high_index_unfold x g b j _ o, Sum.elim_inl]
  exact binary_inverse_left hb

structure frobenius_structure (r : Fin L) (x : separating_model_data G B β × strong_valuation_condition L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (transcendental_witness (2 ^ h + B) β))
    (a : shift_le_out G (2 ^ h + B) → Fin (β + 1) → strong_valuation_condition L h Kv → F) (ρ : Equiv.Perm (shift_le_out G (2 ^ h + B))) :
    Prop where
  hσ : ∀ g, good_tuple_structure_polynomial_representation_and_determinant_solvers (fun p => slice_function r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : good_tuple_structure_polynomial_representation_and_determinant_solvers (fun u => slice_function r (a u (.last β))) ρ

namespace frobenius_structure
variable {r : Fin L} {x : separating_model_data G B β × strong_valuation_condition L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (transcendental_witness (2 ^ h + B) β)}
  {a : shift_le_out G (2 ^ h + B) → Fin (β + 1) → strong_valuation_condition L h Kv → F} {ρ : Equiv.Perm (shift_le_out G (2 ^ h + B))}
  (P : frobenius_structure r x σ a ρ)
include P

lemma exists_witness_bounded_search_witness {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE bound_B_plus_one_le_pow c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ : ∃ q, σ g (toLex (b, i)) = toLex q := ⟨_, (toLex_ofLex _).symm⟩
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs⟩
  · simp [Function.curry, hs, ext_high_index_unfold x g b' j _ (show B < b'.1 by omega)] at o

lemma eval_eq_last_when_unit {u i} (o : a u i (.inr none) = 1) : slice_function r (a u i) = slice_function r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := lex_surjective u
  obtain ⟨c, j, hc⟩ := P.exists_witness_bounded_search_witness o
  have hd : slice_function r (a (toLex (g, b)) i) < 2 ^ h := encoding_bounded_by_power _
  rw [P.ha, P.ha]
  rw [P.ha] at hd
  refine perm_value_last_coord (P.hσ g) b i ⟨B + 1 + slice_function r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' => ?_) fun j' => ?_
  · have := c.2
    refine lt_of_eq_of_lt hc ((lex_order_pair_iff _ _ _ _).2 (.inl ?_))
    simp only [Fin.lt_iff_val_lt_val, Fin.coe_castLE]
    omega
  · refine (ext_curry_rank_formula r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma order {p q : separating_model_data G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : slice_function r (a (ρ p.1) p.2) < slice_function r (a (ρ q.1) q.2) ∨
      slice_function r (a (ρ p.1) p.2) = slice_function r (a (ρ q.1) q.2) ∧
        toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := lex_surjective p
  obtain ⟨⟨v, j⟩, rfl⟩ := lex_surjective q
  rw [P.eval_eq_last_when_unit a1, P.eval_eq_last_when_unit a2]
  rcases (lex_order_pair_iff u v i j).1 l with l | ⟨rfl, m⟩
  · rcases P.hρ u v l with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, (lex_order_pair_iff _ _ _ _).2 (.inl h')⟩
  · exact .inr ⟨rfl, (lex_order_pair_iff _ _ _ _).2 (.inr ⟨rfl, m⟩)⟩

lemma evaluated_atom : ∃ src : shift_le_out G (2 ^ h + B) → Fin (β + 1) → separating_model_data G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → slice_function r (a u i) = slice_function r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.exists_witness_bounded_search_witness o
  refine ⟨fun u i => toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o => ?_, fun u i v j ou matrix_compatibility_under_map hd l => ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := lex_surjective u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, ext_cast_le_unfold]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := lex_surjective u
  obtain ⟨⟨g', b'⟩, rfl⟩ := lex_surjective v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [lex_order_pair_iff, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hσ g (toLex (b, i)) (toLex (b', j))
      ((lex_order_pair_iff _ _ _ _).2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    rw [P.ha, P.ha, hcj _ _ _ ou, hcj _ _ _ matrix_compatibility_under_map] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ matrix_compatibility_under_map] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases (lex_order_pair_iff _ _ _ _).1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

lemma surj_onto_image (p : separating_model_data G B β) : ∃ u : separating_model_data G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨⟨q, i⟩, rfl⟩ := lex_surjective p
  obtain ⟨⟨g, b⟩, rfl⟩ := lex_surjective q
  obtain ⟨⟨b', i'⟩, e⟩ := lex_surjective ((σ g).symm (toLex (Fin.castLE bound_B_plus_one_le_pow b, i)))
  rw [Equiv.symm_apply_eq, eq_comm] at e
  refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t => ?_⟩
  show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
  simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, ext_cast_le_unfold]

theorem spec : (compatible_complex_real_algebra_structure (fun p : separating_model_data G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ compatible_complex_real_algebra_structure x.curry) ∧
    (weight_split_data (r.1 + 1 ≤ ·.1.1) x.curry →
      weight_split_data (r.1 ≤ ·.1.1) fun p : separating_model_data G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.evaluated_atom
  refine ⟨equiv_property_transfer (fun p o => h1 _ _ o) P.surj_onto_image,
    monotone_rank_transfer r (fun p o => h1 _ _ o) fun p q l one_le_I_one one_le_two_pow_nat => ?_⟩
  rcases P.order l one_le_I_one one_le_two_pow_nat with d | ⟨d, d'⟩
  · exact ⟨d.le, fun e => absurd e d.ne⟩
  · exact ⟨d.le, fun _ => h2 _ _ _ _ one_le_I_one one_le_two_pow_nat d d'⟩
end frobenius_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
