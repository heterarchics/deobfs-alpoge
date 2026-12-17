module
public import Proofs.sparse_poly_ops

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

namespace poly_primrec_encoding

open MvPolynomial

def all_sublists_of_given_length {β : Type} (L : List β) (k : ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]]
    (fun _ acc => L.flatMap fun a => acc.map (List.cons a)) k

theorem sublist_membership {β : Type} (L : List β) :
    ∀ l : List β, (∀ x ∈ l, x ∈ L) → l ∈ all_sublists_of_given_length L l.length
  | [], _ => by simp [all_sublists_of_given_length]
  | a :: l, h => by
    change a :: l ∈ L.flatMap fun b => (all_sublists_of_given_length L l.length).map (List.cons b)
    exact List.mem_flatMap.2 ⟨a, h a (by simp), List.mem_map.2
      ⟨l, sublist_membership L l (fun x hx => h x (by simp [hx])), rfl⟩⟩

theorem sublists_primrec {β : Type} [Primcodable β] :
    Primrec₂ (all_sublists_of_given_length : List β → ℕ → List (List β)) :=
  Primrec.nat_rec' (f := fun p : List β × ℕ => p.2) (g := fun _ => ([[]] : List (List β)))
    (h := fun p q => p.1.flatMap fun a => q.2.map (List.cons a)) Primrec.snd (Primrec.const _)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

def integer_range_denumeration (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map (Denumerable.ofNat ℤ)

theorem bounded_int_list_is_primrec : Primrec integer_range_denumeration :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂

theorem encode_bounded_int_bound {s : ℕ} {a : ℤ} (h : |a| ≤ s) : Encodable.encode a < 2 * s + 1 := by
  have he : ∀ b : ℤ, Encodable.encode b = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat b) :=
    fun _ => rfl
  rw [he]
  rcases a with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    have : (n : ℤ) ≤ s := by simpa using h
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    have h2 : |Int.negSucc n| = (n : ℤ) + 1 := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    have : (n : ℤ) + 1 ≤ s := h2 ▸ h
    omega

theorem bounded_int_in_list {s : ℕ} {a : ℤ} (h : |a| ≤ s) : a ∈ integer_range_denumeration s :=
  List.mem_map.2
    ⟨Encodable.encode a, List.mem_range.2 (encode_bounded_int_bound h), Denumerable.ofNat_encode a⟩

def degree_bound_exponent_tuples (n s : ℕ) : List (List ℕ) := all_sublists_of_given_length (List.range (s + 1)) n

def degree_coeff_pairs (n s : ℕ) : List (List ℕ × ℤ) :=
  (degree_bound_exponent_tuples n s).flatMap fun e => (integer_range_denumeration s).map fun a => (e, a)

def polynomial_encoding_list (n s : ℕ) : List sparse_poly_ops :=
  (List.range ((degree_bound_exponent_tuples n s).length + 1)).flatMap (all_sublists_of_given_length (degree_coeff_pairs n s))

def indexed_polynomial_list (s : ℕ) : List (ℕ × List sparse_poly_ops) :=
  (List.range (s + 1)).flatMap fun n =>
    ((List.range (s + 1)).flatMap (all_sublists_of_given_length (polynomial_encoding_list n s))).map fun l => (n, l)

theorem degree_bound_exponent_tuples_primrec : Primrec₂ degree_bound_exponent_tuples :=
  sublists_primrec.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst

theorem degree_coeff_pairs_primrec : Primrec₂ degree_coeff_pairs :=
  Primrec.list_flatMap degree_bound_exponent_tuples_primrec
    (Primrec.list_map (bounded_int_list_is_primrec.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem polynomial_encoding_list_primrec : Primrec₂ polynomial_encoding_list :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp degree_bound_exponent_tuples_primrec)))
    (sublists_primrec.comp (degree_coeff_pairs_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem indexed_polynomial_list_primrec : Primrec indexed_polynomial_list :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (sublists_primrec.comp
          (polynomial_encoding_list_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

def mv_poly_to_encoding {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : sparse_poly_ops :=
  p.support.toList.map fun d : Fin n →₀ ℕ => (List.ofFn (d : Fin n → ℕ), p.coeff d)

theorem mv_poly_encoding_roundtrip {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    (mv_poly_to_encoding p).mv_to_poly_equiv n = p := by
  have log_height_bound_2 : ∀ d : Fin n →₀ ℕ, C (p.coeff d) * ∏ i : Fin n, X i ^ (List.ofFn d).getD i 0 =
      monomial d (p.coeff d) := by
    intro d
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  unfold sparse_poly_ops.mv_to_poly_equiv mv_poly_to_encoding
  rw [List.map_map]
  simp only [Function.comp_def, log_height_bound_2]
  rw [Finset.sum_map_toList, support_sum_monomial_coeff]

theorem bounded_poly_encoding_in_list {n s : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (h : ∀ d ∈ p.support, (∀ i, d i ≤ s) ∧ |p.coeff d| ≤ s) : mv_poly_to_encoding p ∈ polynomial_encoding_list n s := by
  classical
  have exp_nilpotent_intertiner : ∀ d ∈ p.support, List.ofFn (d : Fin n → ℕ) ∈ degree_bound_exponent_tuples n s := by
    intro d hd
    have := sublist_membership (List.range (s + 1)) (List.ofFn (d : Fin n → ℕ)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (Nat.lt_succ_of_le ((h d hd).1 i)))
    simpa [degree_bound_exponent_tuples] using this
  have hcard : p.support.card ≤ (degree_bound_exponent_tuples n s).length := by
    calc p.support.card = (p.support.image fun d : Fin n →₀ ℕ => List.ofFn (d : Fin n → ℕ)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            DFunLike.coe_injective (List.ofFn_injective hab)).symm
      _ ≤ (degree_bound_exponent_tuples n s).toFinset.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (exp_nilpotent_intertiner d hd)
      _ ≤ _ := List.toFinset_card_le _
  refine List.mem_flatMap.2 ⟨(mv_poly_to_encoding p).length, ?_, sublist_membership _ _ ?_⟩
  · simpa [mv_poly_to_encoding, Nat.lt_succ_iff] using hcard
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hd' := Finset.mem_toList.1 hd
    exact List.mem_flatMap.2 ⟨_, exp_nilpotent_intertiner d hd', List.mem_map.2 ⟨_, bounded_int_in_list (h d hd').2, rfl⟩⟩

theorem poly_list_in_indexed_list {s n : ℕ} {l : List sparse_poly_ops} (hn : n ≤ s) (hl : l.length ≤ s)
    (h : ∀ c ∈ l, c ∈ polynomial_encoding_list n s) : (n, l) ∈ indexed_polynomial_list s :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (Nat.lt_succ_of_le hn), List.mem_map.2
    ⟨l, List.mem_flatMap.2 ⟨l.length, List.mem_range.2 (Nat.lt_succ_of_le hl),
      sublist_membership _ l h⟩, rfl⟩⟩

end poly_primrec_encoding

end bounded_height_framework_2.gaussian_theta_transformations
