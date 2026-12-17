import Proofs.countable_compactness_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace shift_sequence_poly_valuation
open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

theorem shift_sequence_zero {R : Type} (a : R) (x : ℕ → R) : cons_nat a x 0 = a := rfl
theorem shift_sequence_succ {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : cons_nat a x (k + 1) = x k := rfl

theorem poly_val_cons {R : Type} [CommRing R] (y : ℕ → R) (m : Bool × List ℕ) (p : signed_nat_list) :
    signed_nat_list.val y (m :: p) = (if m.1 then -1 else 1) * (m.2.map y).prod + signed_nat_list.val y p := by
  simp only [signed_nat_list.val, List.map_cons, List.sum_cons]

theorem ring_hom_preserves_interleave_val {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R) (p : signed_nat_list) :
    f (signed_nat_list.val y p) = signed_nat_list.val (f ∘ y) p := by
  induction p with
  | nil => simp [signed_nat_list.val]
  | cons m p ih =>
    rw [poly_val_cons, poly_val_cons, map_add, ih, map_mul, map_list_prod, List.map_map]
    congr 2
    split_ifs <;> simp

theorem poly_val_degree_bound (p : signed_nat_list) (y : ℕ → Polynomial ℂ) (hy : ∀ i, (y i).natDegree ≤ 1) (B : ℕ)
    (hB : ∀ m ∈ p, m.2.length ≤ B) : (signed_nat_list.val y p).natDegree ≤ B := by
  induction p with
  | nil => simp [signed_nat_list.val]
  | cons m p ih =>
    rw [poly_val_cons]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')))
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : ((if m.1 then -1 else 1 : Polynomial ℂ)).natDegree = 0 := by split_ifs <;> simp
    rw [h1, zero_add]
    refine (Polynomial.natDegree_list_prod_le _).trans ?_
    have := List.sum_le_length_nsmul ((m.2.map y).map Polynomial.natDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      exact hy i)
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    exact this.trans (hB m List.mem_cons_self)

theorem zero_set_finite_bounded (S : encoding_axioms) (p : signed_nat_list) (x : ℕ → ℂ) (h : ∃ t, p.val (cons_nat t x) ≠ 0) :
    {t | p.val (cons_nat t x) = 0}.Finite ∧ {t | p.val (cons_nat t x) = 0}.ncard ≤ encode p := by
  let P : Polynomial ℂ := signed_nat_list.val (cons_nat Polynomial.X fun k => Polynomial.C (x k)) p
  have heval : ∀ t, P.eval t = signed_nat_list.val (cons_nat t x) p := by
    intro t
    have := ring_hom_preserves_interleave_val (Polynomial.evalRingHom t) (cons_nat Polynomial.X fun k => Polynomial.C (x k)) p
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    funext i
    cases i <;> simp [shift_sequence_zero, shift_sequence_succ]
  have hP : P ≠ 0 := by
    rintro hP
    obtain ⟨t, ht⟩ := h
    exact ht (by rw [← heval, hP, Polynomial.eval_zero])
  have total_coeff_degree : P.natDegree ≤ encode p := poly_val_degree_bound p _ (fun i => by
      cases i
      · exact Polynomial.natDegree_X_le
      · simp [shift_sequence_succ]) _ fun m hm => ((S.code p).2 m hm).1
  have hsub : {t | signed_nat_list.val (cons_nat t x) p = 0} ⊆ ↑P.roots.toFinset := fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht
    simp [Polynomial.mem_roots hP, heval, ht]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans total_coeff_degree)

theorem independent_of_tail (S : encoding_axioms) {E : List signed_nat_list} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    satisfiable_by_interleave E x ↔ satisfiable_by_interleave E x' :=
  ⟨S.of_target E x x' h, S.of_target E x' x fun i hi => (h i hi).symm⟩

theorem bounded_complexity_transcendence_main_implications.mono' {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (hb : b ≤ b') : bounded_complexity_transcendence_main_implications b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

theorem bounded_complexity_transcendence_main_implications.congr' {V : Type} {b : ℕ} {R S : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (e : ∀ y, S y ↔ R y) :
    bounded_complexity_transcendence_main_implications b S :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE, fun y => (e y).trans (hR y)⟩

def test_poly_diff : signed_nat_list := [(false, [0]), (true, [1])]

theorem test_poly_diff_eval {R : Type} [CommRing R] (f : ℕ → R) : signed_nat_list.val f test_poly_diff = f 0 - f 1 := by
  simp [signed_nat_list.val, test_poly_diff]
  ring

theorem coordinate_equality_measurable_set (S : encoding_axioms) {G : ℕ → ℕ} (dominates_level : computable_complexity_class G) {U : Type} (i j : U) :
    bounded_complexity_transcendence_main_implications (G (2 * encode test_poly_diff)) fun z : U → ℂ => z i = z j := by
  let psi_beta : ℕ → Option U := fun n => if n = 0 then some i else if n = 1 then some j else none
  refine bounded_complexity_transcendence_main_implications.congr' (dominates_level.zero U (signed_nat_list.val (fun n => (psi_beta n).elim 0 (MvPolynomial.X : U → MvPolynomial U ℤ)) test_poly_diff)
    (2 * encode test_poly_diff) (S.mv_poly_size U test_poly_diff psi_beta)) fun z => ?_
  rw [test_poly_diff_eval]
  simp [psi_beta, sub_eq_zero]

end shift_sequence_poly_valuation
end bounded_height_framework.algebraic_independence_bounding
