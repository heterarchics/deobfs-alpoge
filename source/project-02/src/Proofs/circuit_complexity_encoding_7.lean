module

public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {ι : Type} {s b T : ℕ}

def complexity_bound_formula_circuit_complexity_encoding (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma exists_bound_pair (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma encoding_bound_lemma [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (left_kernel_of_one_minus_eps : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, depends_on_single_coord (a · j k)) (ho : ∀ j k, depends_on_single_coord (o · j k)) :
    expressible_by_small_circuit (complexity_bound_formula_circuit_complexity_encoding s b) fun x => is_unit_of_is_unit_submodule (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := exists_bound_pair J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, expressible_by_small_circuit (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      is_unit_of_is_unit_submodule (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine degree_monotone_circuit_complexity_encoding (encode_function_composition_constraint (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => depends_on_single_coord.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (measurable_forall one).mono ?_ fun x => prop_to_field_indicator_iff ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, complexity_bound_formula_circuit_complexity_encoding]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.Val_valid_encoding_pair (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  map_6 : ∀ t, W.compatibility_condition_extension_data_boundedness (V.var t) dec
  decode_encode_roundtrip_list_encoding_and_primrec_closure : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def eval_elim_helper (nm : V.full_partition_conditions → N → F) (f : @circuit_element V) (v : @height_bound_number_field V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def encode_via_invFun [Nonempty V.full_partition_conditions] (nm : V.full_partition_conditions → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def decode_with_fallback (dec : (K → F) → SignType × ℤ) (f : @circuit_element V) (v : @height_bound_number_field V → F) (o : K → F) : nnreal_weighted_index :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma eval_compose_decode_eq_eval [Nonempty V.full_partition_conditions] (h : W.Val_valid_encoding_pair V dec enc) {nm : V.full_partition_conditions → N → F} (hn : nm.Injective)
    (f : @circuit_element V) (v : @height_bound_number_field V → F) : decode_with_fallback dec f v (encode_via_invFun nm enc (eval_elim_helper nm f v)) = @circuit_element.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [decode_with_fallback, encode_via_invFun, eval_elim_helper, circuit_element.ev, Sum.elim_inr, Sum.elim_inl, h.decode_encode_roundtrip_list_encoding_and_primrec_closure]
    rw [Function.leftInverse_invFun hn c.1]

lemma encode_surjective_onto [Nonempty ι] (nm : V.full_partition_conditions → N → F) (f : @circuit_element V) (arg : @height_bound_number_field V → ι) (k) :
    depends_on_single_coord fun x : ι → F => eval_elim_helper nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact depends_on_single_coord.const _
  · rcases k with k | k
    exacts [depends_on_single_coord.const _, (depends_on_single_coord.block_to_move _).map (c.2.2 k)]

lemma encode_compose_with_arg (h : W.Val_valid_encoding_pair V dec enc) (f : @circuit_element V) (arg : @height_bound_number_field V → ι) (o : K → ι) :
    @expressible_by_small_circuit W ι 10 fun x => decode_with_fallback dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (expressible_by_small_circuit.val (depends_on_single_coord.block_to_move (arg (.inl 0))) (depends_on_single_coord.block_to_move (arg (.inl 1))) (depends_on_single_coord.block_to_move (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [decode_with_fallback, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact support_restriction_preserves_condition _ 1 _ _ ((depends_on_single_coord.block_to_move (arg (.inl 0))).map c.2.1) (expressible_by_small_circuit.local_factor_poly (h.map_6 c.1) fun k => depends_on_single_coord.block_to_move (o k))

lemma product_encoding_bound [Fintype K] [Fintype N] [Nonempty V.full_partition_conditions] (h : W.Val_valid_encoding_pair V dec enc) {nm : V.full_partition_conditions → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @height_bound_number_field V → ι) (rel : C → @circuit_element V) :
    @expressible_by_small_circuit W ι (s * (b + 12) + complexity_bound_formula_circuit_complexity_encoding s b) fun x => ∏ c, @circuit_element.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have encoding_key_value := @encoding_bound_lemma (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => eval_elim_helper nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (encode_via_invFun nm enc)
    (fun c => encode_surjective_onto (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => depends_on_single_coord.block_to_move _
  have read := measurable_finprod fun c => encode_compose_with_arg (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (measurable_sum_elim (encoding_key_value.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + complexity_bound_formula_circuit_complexity_encoding s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => encode_via_invFun nm enc (eval_elim_helper nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have forall_u_prop : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        encode_via_invFun nm enc (eval_elim_helper nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [forall_u_prop]
    rw [sum_ite_eq_right code fun u => ∏ c, decode_with_fallback dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => eval_compose_decode_eq_eval h hn _ _

lemma lift_property_scaled_bound [Fintype K] [Fintype N] [Nonempty V.full_partition_conditions] (h : W.Val_valid_encoding_pair V dec enc) {nm : V.full_partition_conditions → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (bool_vec T → ι → F) → nnreal_weighted_index}
    (H : @expressible_by_small_shifted_circuit V _ _ s Θ) : @expressible_by_small_shifted_circuit W _ _ (s * (b + 13) + complexity_bound_formula_circuit_complexity_encoding s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine complexity_monotone_extension (sum_over_auxiliary_low_complexity (product_shift_low_complexity (product_encoding_bound h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma pairwise_disjoint_renamings [Nonempty V.full_partition_conditions] (h : card V.full_partition_conditions * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.full_partition_conditions → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.full_partition_conditions := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.full_partition_conditions ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.full_partition_conditions) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem uniformly_expressible_family.main_complexity_lift [Fintype K] (h : W.Val_valid_encoding_pair V dec enc) (h1 : card V.full_partition_conditions * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (bool_vec T → ι → F) → nnreal_weighted_index} (H : @uniformly_expressible_family V _ _ _ s α Φ) :
    @uniformly_expressible_family W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + complexity_bound_formula_circuit_complexity_encoding s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [complexity_bound_formula_circuit_complexity_encoding]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.full_partition_conditions with hE | _
  · refine complexity_monotone_extension (expressible_by_small_shifted_circuit.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (complexity_bound_formula_circuit_complexity_encoding s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := pairwise_disjoint_renamings h1
    exact complexity_monotone_extension (lift_property_scaled_bound h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def encode_sign_int_pair (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (inv_fun_decode b (p.2 + D).toNat))

lemma decode_encode_roundtrip_circuit_complexity_encoding {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if encode_sign_int_pair b D p 0 = 0 then 0 else if encode_sign_int_pair b D p 1 = 0 then 1 else -1 : SignType),
      (fin_function_fin_equiv_combinatorics (fun k : Fin b => encode_sign_int_pair b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : encode_sign_int_pair b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [encode_sign_int_pair]
  · simp only [encode_sign_int_pair, Fin.cons_succ]
    rw [encode_decode_roundtrip_combinatorics (by simp only at hh; omega)]
    simp only at hh; omega

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
