import Mathlib

set_option autoImplicit false
namespace arithmetical_definability.list_encoding_and_primrec_closure
open Encodable

def decode_list_nat (j : ℕ) : List ℕ := (decode (α := List ℕ) j).getD []
theorem decode_encode_roundtrip_list_encoding_and_primrec_closure (l : List ℕ) : decode_list_nat (encode l) = l := by rw [decode_list_nat, encodek, Option.getD_some]
theorem decode_list_nat_primrec : Primrec decode_list_nat := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
theorem denumerable_of_nat_list_int_primrec : Primrec (Denumerable.ofNat (List ℤ)) := Primrec.ofNat _
def top (b n : ℕ) : ℕ := (fun x => (b.pair x).succ)^[n] 0
theorem top_is_primrec : Primrec₂ top :=
  Primrec.nat_iterate Primrec.snd (Primrec.const 0) (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
theorem pair_strict_mono {x y b c : ℕ} (h : x < b) (h' : y ≤ c) : x.pair y < b.pair c :=
  h'.eq_or_lt.elim (fun e => e ▸ Nat.pair_lt_pair_left _ h) fun l => (Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ l)
theorem encode_list_le_top (b : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < b) → encode l ≤ top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [encode_list_cons, List.length_cons, top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (pair_strict_mono (h x List.mem_cons_self) (encode_list_le_top b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem primrec_rel_encoded_list_membership {m : ℕ → ℕ → Prop} {g : ℕ → ℕ} (hm : PrimrecRel m) (hg : Primrec g) :
    PrimrecRel fun k j => encode (decode_list_nat j) = j ∧ (decode_list_nat j).length = g k ∧ ∀ x ∈ decode_list_nat j, m k x :=
  (Primrec.eq.comp (Primrec.encode.comp (decode_list_nat_primrec.comp Primrec.snd)) Primrec.snd).and
    ((Primrec.eq.comp (Primrec.list_length.comp (decode_list_nat_primrec.comp Primrec.snd)) (hg.comp Primrec.fst)).and
      ((PrimrecRel.forall_mem_list (R := fun x k => m k x) (hm.comp Primrec.snd Primrec.fst)).comp (decode_list_nat_primrec.comp Primrec.snd) Primrec.fst))
theorem finite_set_enumerable {T : Type} (c : T → ℕ) (n j : ℕ) :
    (encode (decode_list_nat j) = j ∧ (decode_list_nat j).length = n ∧ ∀ x ∈ decode_list_nat j, ∃ i, c i = x) ↔ ∃ w : Fin n → T, encode (List.ofFn (c ∘ w)) = j := by
  constructor
  · rintro ⟨e, rfl, h⟩
    choose f hf using fun i : Fin (decode_list_nat j).length => h _ (List.get_mem _ i)
    exact ⟨f, by rw [show c ∘ f = (decode_list_nat j).get from funext hf, List.ofFn_get, e]⟩
  · rintro ⟨w, rfl⟩
    rw [decode_encode_roundtrip_list_encoding_and_primrec_closure]
    exact ⟨rfl, List.length_ofFn, fun x h => let ⟨i, e⟩ := List.mem_ofFn.1 h; ⟨w i, e⟩⟩
theorem decode_encode_ofFn_getD {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : (decode_list_nat (encode (List.ofFn f))).getD i 0 = f i := by
  simp [decode_encode_roundtrip_list_encoding_and_primrec_closure]
theorem primrec_rel_pred_or_zero {m : ℕ → ℕ → Prop} (hm : PrimrecRel m) : PrimrecRel fun k j => j = 0 ∨ m k j.pred :=
  (Primrec.eq.comp Primrec.snd (Primrec.const 0)).or (hm.comp Primrec.fst (Primrec.pred.comp Primrec.snd))
theorem primrec_rel_conj_unpair {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') : PrimrecRel fun k j : ℕ => m k j.unpair.1 ∧ m' k j.unpair.2 :=
  (hm.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).and (hm'.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
theorem primrec_rel_case_split {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') :
    PrimrecRel fun k j : ℕ => j % 2 = 0 ∧ m k (j / 2) ∨ j % 2 = 1 ∧ m' k (j / 2) :=
  have a : Primrec fun p : ℕ × ℕ => p.2 % 2 := Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
  have b : Primrec fun p : ℕ × ℕ => p.2 / 2 := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  ((Primrec.eq.comp a (Primrec.const 0)).and (hm.comp Primrec.fst b)).or ((Primrec.eq.comp a (Primrec.const 1)).and (hm'.comp Primrec.fst b))
theorem primrec_encode_int_list_default {g g' : ℕ → ℕ} (h : Primrec g) (h' : Primrec g') : Primrec fun k => encode ((Denumerable.ofNat (List ℤ) (g k)).getD (g' k) 0) :=
  Primrec.encode.comp ((Primrec.list_getD 0).comp (denumerable_of_nat_list_int_primrec.comp h) h')
end arithmetical_definability.list_encoding_and_primrec_closure
