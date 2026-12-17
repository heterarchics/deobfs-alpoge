module

public import Proofs.lex_interpolation_encoding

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
variable [Val]

lemma linear_combination_witness (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F}, (∀ i, depends_on_single_coord (a · i)) →
    (∀ i, depends_on_single_coord (b · i)) → (∀ i, depends_on_single_coord (c · i)) → depends_on_single_coord ci →
    expressible_by_small_circuit (6 * n + 1) fun x => ite_one_zero (fin_function_fin_equiv_combinatorics (c x) = fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => measurable_congr_circuit_complexity_encoding (measurable_ternary_op hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [encode_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, depends_on_single_coord fun x : ι ⊕ Bool → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
    refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and
      (measurable_ternary_op (v false) ((ha 0).multi_poly_index_map Sum.inl) ((hb 0).multi_poly_index_map Sum.inl) fun e p q => e = p + q) (measurable_and
      (measurable_ternary_op (v false) (v true) ((ha 0).multi_poly_index_map Sum.inl) fun e c i => e = 0 → c = i) (measurable_and
      (measurable_ternary_op (v false) (v true) (hi.multi_poly_index_map Sum.inl) fun e c q => e = 1 → c = q)
      (measurable_ternary_op (v false) ((hc 0).multi_poly_index_map Sum.inl) (hi.multi_poly_index_map Sum.inl) fun e c q => c = e + q))))
      (ih (fun i => (ha i.succ).multi_poly_index_map Sum.inl) (fun i => (hb i.succ).multi_poly_index_map Sum.inl)
        (fun i => (hc i.succ).multi_poly_index_map Sum.inl) (v true)))
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0)) fun x u => ?_)
      (by simp; omega)
    have e : ∀ c : Fin (n + 1) → F, fin_function_fin_equiv_combinatorics c = (c 0).val + 2 * fin_function_fin_equiv_combinatorics fun i => c i.succ := fun c => by
      simp only [encode_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool, cond]
    generalize (fin_function_fin_equiv_combinatorics fun i => a x i.succ) = A, (fin_function_fin_equiv_combinatorics fun i => b x i.succ) = B, (fin_function_fin_equiv_combinatorics fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y, u true = z
    have k : ∀ p q r i y z : F, y = p + q ∧ (y = 0 → z = p) ∧ (y = 1 → z = i) ∧ r = y + i ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r.val + 2 * z.val = p.val + q.val + i.val := by decide
    have degree_formula_local_embedding_approximation : ∀ p q i : F, (if p = q then p else i).val = (p.val + q.val + i.val) / 2 := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    have := ZMod.val_lt r
    rw [h.2, degree_formula_local_embedding_approximation]; omega

def norm_ratio_bound_special {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ := #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma full_count_equals_card {J : Type} [Fintype J] (S : J → Prop) : norm_ratio_bound_special S (card J) = #{j | S j} := by simp [norm_ratio_bound_special]
lemma indexed_counting_witness {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, depends_on_single_coord (act · j)) (hr : ∀ t k, depends_on_single_coord (r · t k)) :
    expressible_by_small_circuit ((card J + 1) * (6 * w + 1)) fun x =>
      ite_one_zero (∀ t, fin_function_fin_equiv_combinatorics (r x t) = norm_ratio_bound_special (act x · = 1) t) := by
  let e := Fintype.equivFin J
  have z : ∀ i : Fin w, depends_on_single_coord fun _ : ι → F => (0 : Fin w → F) i := fun _ => depends_on_single_coord.const _
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_and (linear_combination_witness w z z (hr 0) (depends_on_single_coord.const 0)) (measurable_forall fun t : Fin (card J) =>
    linear_combination_witness w (hr t.castSucc) z (hr t.succ) (ha (e.symm t)))) (by simp [add_mul, add_comm])) fun x => prop_to_field_indicator_iff ?_
  have k : ∀ t : Fin (card J), norm_ratio_bound_special (act x · = 1) (t + 1) =
      norm_ratio_bound_special (act x · = 1) t + (act x (e.symm t)).val := fun t => by
    have : (act x (e.symm t)).val = ∑ j, if j = e.symm t then (if act x j = 1 then 1 else 0) else 0 := by
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (act x (e.symm t)) with c | c <;> simp [c, ZMod.val_one]
    simp only [this, norm_ratio_bound_special, card_filter, ← sum_add_distrib, Equiv.eq_symm_apply, Fin.ext_iff]
    exact sum_congr rfl fun j _ => by grind
  have z0 : fin_function_fin_equiv_combinatorics (0 : Fin w → F) = 0 := by simp [encode_eq_sum]
  simp only [z0, ZMod.val_zero, add_zero]
  refine ⟨fun h => ⟨by simp [h, norm_ratio_bound_special], fun t => by rw [h, h]; exact k t⟩, fun h t => ?_⟩
  induction t using Fin.induction with
  | zero => simp [h.1, norm_ratio_bound_special]
  | succ t ih => rw [h.2, ih]; exact (k t).symm

theorem action_value_output_checker_exists_circuit_complexity_encoding_2 : action_value_output_checking_prop := fun ι J Kv _ _ σ n act val out left_kernel_of_one_minus_eps ha fatou_component ho => by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun x => by simp
  let e := Fintype.equivFin J
  let B := Fin (card J + 1) × Fin (σ + 1) ⊕ Fin n
  have w : ∀ t, depends_on_single_coord fun x : ι ⊕ B → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  have hlt : ∀ m ≤ card J + n, fin_function_fin_equiv_combinatorics (inv_fun_decode (σ + 1) m) = m := fun m hm => encode_decode_roundtrip_combinatorics (by rw [pow_succ]; omega)
  have hc : ∀ (p : J → Prop) t, norm_ratio_bound_special p t ≤ card J + n := fun p t => (card_le_univ _).trans (by omega)
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and (indexed_counting_witness (fun j => (ha j).multi_poly_index_map Sum.inl) fun t k => w (.inl (t, k)))
    (measurable_forall fun i : Fin n => circuit_complexity_encoding.h_sum_indicator_eq.lexicographic_order_comparison (σ + 1) (fun k => depends_on_single_coord.const (inv_fun_decode (σ + 1) i k))
      (fun k => w (.inl (.last _, k))) (depends_on_single_coord.const 0) (w (.inr i)))) (measurable_and
    (measurable_forall fun i : Fin n × Kv => measurable_ternary_op (w (.inr i.1)) ((ho i.1 i.2).multi_poly_index_map Sum.inl) (depends_on_single_coord.const 0)
      fun a b _ => a ≠ 1 → b = 0)
    (tag_value_consistency_secondary _ (J ⊕ Fin n) (Bool × Fin (σ + 1)) Kv σ
      (fun x j k => j.elim (fun j => cond k.1 (x (.inr (.inl ((e j).castSucc, k.2))))
        (if act (fun i => x (.inl i)) j = 1 then 0 else inv_fun_decode (σ + 1) (e j + 1) k.2))
        fun i : Fin n => cond k.1 (inv_fun_decode (σ + 1) i k.2) 0)
      (fun x j => j.elim (val fun i => x (.inl i)) (out fun i => x (.inl i))) (by simpa using left_kernel_of_one_minus_eps) ?_ ?_)))
    (fun x => Sum.elim (fun p => inv_fun_decode (σ + 1) (norm_ratio_bound_special (act x · = 1) p.1) p.2)
      fun i => ite_one_zero (i < norm_ratio_bound_special (act x · = 1) (card J))) fun x b => ?_) ?_
  · rintro (j | j) ⟨_ | _, k⟩
    exacts [((ha j).multi_poly_index_map Sum.inl).map fun c => if c = 1 then 0 else _, w _, depends_on_single_coord.const _, depends_on_single_coord.const _]
  · rintro (j | j) k
    exacts [(fatou_component j k).multi_poly_index_map Sum.inl, (ho j k).multi_poly_index_map Sum.inl]
  swap
  · simp only [B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    generalize card J = m, card Kv = k
    have a1 : (m + n) * (k + σ + 1) * 1 ≤ (m + n) * (k + σ + 1) * (σ + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 : (m + n) * (2 * (σ + 1) + k + 1) * (σ + 1) ^ 2 ≤ (m + n) * (3 * (k + σ + 1)) * (σ + 1) ^ 2 := by
      gcongr; omega
    nlinarith [Nat.zero_le (m * k), Nat.zero_le (n * k), Nat.zero_le (m * σ), Nat.le_mul_of_pos_left σ hn]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (⟨t, k⟩ | i)
    · exact congrFun (encode_injective_combinatorics ((h.1 t).trans (hlt _ (hc _ _)).symm)) k
    · have := h.2 i
      rw [h.1, hlt _ (by omega)] at this
      exact eq_one_iff_prop.2 this
  · rintro rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun t => hlt (norm_ratio_bound_special (act x · = 1) t) (hc _ _), fun i => ?_⟩
    rw [hlt _ (hc _ _), hlt _ (by omega), ← eq_one_iff_prop]; rfl
  rintro rfl
  have fatou_component : ∀ a ≤ card J + n, ∀ b ≤ card J + n, (∀ k, inv_fun_decode (σ + 1) a k = inv_fun_decode (σ + 1) b k) → a = b :=
    fun a h b h' H => by rw [← hlt a h, funext H, hlt b h']
  have h0 : ∀ j, ¬ ∀ k, inv_fun_decode (σ + 1) (e j + 1) k = 0 := fun j H => by
    have := hlt (e j + 1) (by omega)
    rw [funext H] at this; simp [encode_eq_sum] at this
  have hr : ∀ j, norm_ratio_bound_special (act x · = 1) (e j) = rank_in_subset (act x · = 1) j := fun j => rfl
  have hr' : ∀ j, rank_in_subset (act x · = 1) j ≤ card J + n := fun j => hr j ▸ hc _ _
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Bool × _), Prod.forall,
    Bool.forall_bool, cond, Fin.val_castSucc, hr, ne_eq, eq_one_iff_prop.1 rfl]
  refine ⟨fun h i => ?_, fun h => ⟨fun i k hi => ?_, ?_⟩⟩
  · by_cases hi : i < norm_ratio_bound_special (act x · = 1) (card J)
    · obtain ⟨j, h1, h2⟩ := rank_surjective (S := (act x · = 1)) (hi.trans_eq (full_count_equals_card _))
      rw [← h2, nth_at_rank (S := (act x · = 1)) h1]
      exact ((h.2.1 j).2 i (by simp [h1, h2])).symm
    · rw [nth_out_of_range ((full_count_equals_card _).ge.trans (not_lt.1 hi))]; exact funext fun k => h.1 i k hi
  · rw [h, nth_out_of_range ((full_count_equals_card _).ge.trans (not_lt.1 hi))]; rfl
  have k : ∀ j (i : Fin n), (∀ k, (if act x j = 1 then 0 else inv_fun_decode (σ + 1) (e j + 1) k) = 0) →
      (∀ k, inv_fun_decode (σ + 1) (rank_in_subset (act x · = 1) j) k = inv_fun_decode (σ + 1) i k) → val x j = out x i := fun j i a b => by
    by_cases hj : act x j = 1
    · rw [h, ← fatou_component _ (hr' _) _ (by omega) b, nth_at_rank (S := (act x · = 1)) hj]
    · exact absurd (by simpa [hj] using a) (h0 j)
  refine ⟨fun j => ⟨fun j' H => congrArg (val x) (?_ : j = j'), fun i H => k j i H.1 H.2⟩, fun i =>
    ⟨fun j H => (k j i (fun k => (H.1 k).symm) fun k => (H.2 k).symm).symm,
      fun i' H => congrArg _ (Fin.ext (fatou_component _ (by omega) _ (by omega) H.2))⟩⟩
  by_cases a : act x j = 1 <;> by_cases a' : act x j' = 1 <;> simp only [a, a', if_true, if_false] at H
  · exact rank_injective_circuit_complexity_encoding (S := (act x · = 1)) a a' (fatou_component _ (hr' _) _ (hr' _) H.2)
  · exact absurd (fun k => (H.1 k).symm) (h0 _)
  · exact absurd H.1 (h0 _)
  · exact e.injective (Fin.ext (by have := fatou_component _ (by omega) _ (by omega) H.1; omega))

lemma sum_reindexing_lemma {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → main_structure_valuation_derivation_bounds_2) :
    ∑ u : J → V, ite_one_zero ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) * G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose s hs using h
  refine (Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j)) (fun a b e => funext fun i => by
    simpa [hs] using congrFun e (s i)) _ _ (fun u hu => ?_) fun a => ?_).symm
  · by_contra kernel_nonzero
    have := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul kernel_nonzero)
    refine hu ⟨fun a => u (s a), funext fun j => ?_⟩
    dsimp only
    rcases e : nm j with i | a
    exacts [(this.2 j i e).symm, this.1 _ _ (by rw [hs, e])]
  · rw [prop_to_field_indicator_iff (iff_true_intro ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩)]; simp

private lemma decomposition_lemma {ι : Type} {s : ℕ} {Φ : (ι → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_circuit_val s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A) (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : main_structure_valuation_derivation_bounds_2) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (.inl t), fun c => (rel c).elim id fun k => k.1.elim, h1, h2,
    fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | k
  exacts [rfl, k.1.elim]

private lemma decomposition_with_surjection {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → main_structure_valuation_derivation_bounds_2} (h : expressible_by_small_circuit_val s Φ) (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A) (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : main_structure_valuation_derivation_bounds_2) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := decomposition_lemma h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let d := Function.invFun f
  have hd : ∀ c, d (f c) = c := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun j => j.2.elim (.inr (Function.invFun e j.1)) fun t =>
    (d j.1).elim (.inr (.inr ())) fun c => (arg c t).map id .inl,
    fun c v => if c ∈ Set.range f then (d c).elim (if v 0 = 0 then 1 else 0) (rel · v) else 1, by simpa,
    fun a => ⟨(e a, none), congrArg _ (Function.leftInverse_invFun e.injective a)⟩, fun x => ?_⟩
  rw [h3, sum_split_sum_type_circuit_complexity_encoding_2]
  refine sum_congr rfl fun a _ => ?_
  refine (sum_ite_eq_right (0 : Unit → F) fun _ => _).symm.trans (sum_congr rfl fun u _ => ?_)
  rw [← Fintype.prod_of_injective f f.injective _ _ (fun c hc => by simp only [hc, ite_false, SignType.coe_one])
    fun c => rfl, Fintype.prod_option]
  simp only [Set.mem_range_self, ite_true, hd, Option.elim, Sum.elim_inr, funext_iff, Unique.forall_iff]
  refine congrArg₂ _ (by by_cases q : u () = 0 <;> simp [q])
    (prod_congr rfl fun c _ => congrArg _ (congrArg _ (funext fun t => ?_)))
  cases arg c t <;> rfl

theorem sum_checking_with_auxiliary_type_exists : hahn_series_coefficient_bounds := fun P _ T s σ hσ hK => by
  let S := Fin (s + 1) × Option (Fin 3)
  let D := Fin T ⊕ Fin (s + 1) × (Fin 3 → F) × SignType ⊕ (S ⊕ P) × Fin (σ + T)
  have cS : card S = (s + 1) * 4 := by simp [S]
  have matrix_divisibility_implies_subspace_preservation : card SignType = 3 := rfl
  obtain ⟨Θ, h1, h2⟩ := tagged_sum_checking_main ((D ⊕ P) ⊕ S) (S ⊕ P) (Fin (σ + T)) Unit (σ + 2) T (fun i => .inl (.inl (.inl i)))
    (fun x j k => x (.inl (.inl (.inr (.inr (j, k)))))) (fun x j _ => x (j.elim .inr fun p => .inl (.inr p)))
    (by rw [Fintype.card_sum, cS, pow_add]; omega) (fun _ _ => depends_on_single_coord.block_to_move _) fun _ _ => depends_on_single_coord.block_to_move _
  refine ⟨D, inferInstance, _, ?_, main_complexity_class_axioms_result.mono (sum_over_auxiliary_low_complexity (product_complexity_additive h1 (main_complexity_class_axioms_result.loc (measurable_finprod fun c : Fin (s + 1) =>
    measurable_finprod fun v : (Fin 3 → F) × SignType => relation_conditional_low_complexity (.block_to_move (.inl (.inl (.inr (.inl (c, v))))))
      (Sum.elim (fun t => .inr (c, some t)) fun _ => .inr (c, none))
      (.inl fun y => if y = v.1 then v.2 else 1))))) ?_, fun Φ h => ?_⟩
  · simp [D, cS, matrix_divisibility_implies_subspace_preservation]
    nlinarith [Nat.zero_le (s * σ), Nat.zero_le (s * T), Nat.zero_le (card P * σ), Nat.zero_le (card P * T),
      Nat.mul_le_mul_left (s + 1) hK]
  · simp only [Fintype.card_sum, cS, matrix_divisibility_implies_subspace_preservation, Fintype.card_fin, Fintype.card_unit, Fintype.card_fun, ZMod.card,
      Fintype.card_prod]
    have a1 : ((s + 1) * 4 + card P) * (σ + T + 1 + 1) * (σ + 2 + T + 1) ^ 2 ≤
      (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by gcongr ?_ * ?_ * ?_ ^ 2 <;> omega
    have a2 : (s + card P + 1) * 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (card P)]
  have hT : 0 < 2 ^ T := by positivity
  obtain ⟨A, _, nm, rel, large_exponent_constant, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := decomposition_with_surjection (S := bool_vec T × Fin (s + 1)) h (by simp; nlinarith)
  clear h
  obtain ⟨cd⟩ : Nonempty ((bool_vec T × P) ⊕ A ↪ bool_vec (σ + T)) := Function.Embedding.nonempty_of_card_le (by
    simp [pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ T) (by omega : s + card P + 1 ≤ 2 ^ σ)])
  refine ⟨fun g => Sum.elim g (Sum.elim (fun p => ite_one_zero (rel (g, p.1) p.2.1 = p.2.2)) fun p =>
    cd (p.1.elim (fun j => nm ((g, j.1), j.2)) fun q => .inl (g, q)) p.2), fun x => ?_⟩
  rw [unit_shift_lemma, ← sum_reindexing_lemma nm degree_formula_local_embedding_approximation _ fun u => ∏ c, ((rel c fun t => u (c, t) : SignType) : main_structure_valuation_derivation_bounds_2)]
  refine Fintype.sum_equiv ⟨fun u j => u j.1.1 (j.1.2, j.2), fun u g j => u ((g, j.1), j.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun u => ?_
  rw [h2 _ fun _ _ => rfl, Fintype.prod_prod_type]
  refine congrArg₂ _ (prop_to_field_indicator_iff ?_) (prod_congr rfl fun g _ => prod_congr rfl fun c _ => by
    simp [Fintype.prod_prod_type, eq_one_iff_prop.1 rfl, circuit_element.ev, apply_ite (SignType.cast : SignType → main_structure_valuation_derivation_bounds_2)])
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Unit), forall_const, Equiv.coe_fn_mk]
  simp only [cd.injective.eq_iff, S, Prod.forall, Sum.inl.injEq, Prod.mk.injEq]
  grind
theorem support_restriction_preserves_condition : support_restriction_prop := main_complexity_theorem_circuit_complexity_encoding_3
theorem tag_value_consistency_decidable_in_bounded_steps : tag_value_consistency_prop := tag_value_consistency_secondary
theorem action_value_output_checker_exists_circuit_complexity_encoding_3 : action_value_output_checking_prop := action_value_output_checker_exists_circuit_complexity_encoding_2
theorem sum_checking_with_auxiliary_exists : hahn_series_coefficient_bounds := sum_checking_with_auxiliary_type_exists
theorem frobenius_power_apply : complexity_class_axioms_circuit_complexity_encoding_2 := main_complexity_class_axioms_result

end
end entropy_decomposition_determinant.circuit_complexity_encoding
