import Proofs.clear_denominators_polynomials

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

namespace denominator_clearing_and_aeval

open MvPolynomial V.extended_scheme_height_properties

theorem eval_as_aeval_transcendental_element_existence {R : Type} [CommRing R] (x : ℕ → R) (p : signed_nat_list) :
    p.val x = aeval x (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [signed_nat_list.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem nth_element_with_default {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) :
    indicator_one T x l = if h : l < T.length then x T[l] else 0 := by
  unfold indicator_one
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

def nat_list_to_poly_list (T : List ℕ) : List signed_nat_list := T.map fun j => [(false, [j])]

theorem nat_list_to_poly_list_primrec : Primrec nat_list_to_poly_list :=
  Primrec.list_map .id (Primrec.list_cons.comp (Primrec.pair (Primrec.const false)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))) (Primrec.const [])).to₂

theorem eval_poly_list_matches_nth (T : List ℕ) (l : ℕ) : ((nat_list_to_poly_list T).getD l []).val (X : ℕ → MvPolynomial ℕ ℤ) = indicator_one T (X : ℕ → MvPolynomial ℕ ℤ) l := by
  rw [nth_element_with_default]
  split_ifs with h
  · simp [nat_list_to_poly_list, List.getD_eq_getElem?_getD, h, signed_nat_list.val]
  · simp [nat_list_to_poly_list, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), signed_nat_list.val]

theorem computable_aeval_composition (orbit_separation : computable_polynomial_axioms) {α : Type} [Primcodable α] {T : α → List ℕ} (hT : Computable T) :
    computable_function_closure_2 fun b : α × signed_nat_list => aeval (fun l => indicator_one (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) :=
  orbit_separation.subst (p := fun b : α × signed_nat_list => b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) (q := fun p => indicator_one (T p.1.1) (X : ℕ → MvPolynomial ℕ ℤ) p.2)
    ⟨Prod.snd, Computable.snd, fun _ => rfl⟩
    ⟨fun p => (nat_list_to_poly_list (T p.1.1)).getD p.2 [], (Primrec.list_getD []).to_comp.comp
      (nat_list_to_poly_list_primrec.to_comp.comp (hT.comp (Computable.fst.comp .fst))) Computable.snd,
      fun _ => eval_poly_list_matches_nth _ _⟩

theorem aeval_substitution_composition_denominator_clearing_and_aeval {R : Type} [CommRing R] (T : List ℕ) (D : signed_nat_list) (x : ℕ → R) :
    aeval x (aeval (fun l => indicator_one T (X : ℕ → MvPolynomial ℕ ℤ) l) (D.val (X : ℕ → MvPolynomial ℕ ℤ))) = D.val (indicator_one T x) := by
  rw [eval_as_aeval_transcendental_element_existence (indicator_one T x), aeval_eq_bind₁, aeval_bind₁]
  congr 1
  congr 1
  funext l
  rw [nth_element_with_default, nth_element_with_default]
  split_ifs <;> simp

theorem nonvanishing_iff_no_valuation_subring_existence (E : List signed_nat_list) :
    (∀ z : ℕ → ℂ, ∃ c ∈ E, c.val z ≠ 0) ↔ ∀ x, ¬ satisfiable_by_interleave E x := by
  constructor
  · rintro h x ⟨y, hy⟩
    obtain ⟨c, hc, kernel_nonzero⟩ := h (matrix_patch x y)
    exact kernel_nonzero (hy c hc)
  · intro h z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine h (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩
    have : matrix_patch (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := funext fun i => by
      unfold matrix_patch
      split_ifs with hi
      · dsimp only
        rw [show 2 * (i / 2) = i by have := Nat.div_add_mod i 2; omega]
      · dsimp only
        rw [show 2 * (i / 2) + 1 = i by have := Nat.div_add_mod i 2; omega]
    rw [this]
    exact hz c hc

end denominator_clearing_and_aeval

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
