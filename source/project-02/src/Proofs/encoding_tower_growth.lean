import Proofs.countable_compactness_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace encoding_tower_growth
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

theorem encode_cons_formula {β : Type} [Encodable β] (a : β) (l : List β) :
    encode (a :: l) = Nat.pair (encode a) (encode l) + 1 := encode_list_cons a l

theorem ratio_map {β : Type} [Encodable β] (l : List β) :
    l.length ≤ encode l ∧ ∀ a ∈ l, encode a < encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encode_cons_formula]
    have h1 := Nat.right_le_pair (encode a) (encode l)
    refine ⟨by simp only [List.length_cons]; omega, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · have := Nat.left_le_pair (encode b) (encode l); omega
    · have := ih.2 b hb; omega

theorem sign_to_pair (c : signed_nat_list) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c := by
  refine ⟨(ratio_map c).1, fun m hm => ?_⟩
  have h1 := (ratio_map c).2 m hm
  have h2 : encode m.2 ≤ encode m := by
    obtain ⟨s, l⟩ := m
    rw [encode_prod_val]; exact Nat.right_le_pair _ _
  refine ⟨by have := (ratio_map m.2).1; omega, fun i hi => ?_⟩
  have := (ratio_map m.2).2 i hi
  rw [encode_nat] at this
  omega

def F (b n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ s => (s + b + 1) * (s + b + 1) + 1) n

theorem tower_growth_succ (b n : ℕ) : F b (n + 1) = (F b n + b + 1) * (F b n + b + 1) + 1 := rfl

theorem tower_growth_monotone (b : ℕ) : Monotone (F b) :=
  monotone_nat_of_le_succ fun n => by
    rw [tower_growth_succ]
    have := Nat.le_mul_self (F b n + b + 1)
    omega

theorem tower_diagonal_computable : Computable fun b => F b b := by
  have S : Computable fun p : ℕ × ℕ × ℕ => p.2.2 + p.1 + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      Computable.fst) (Computable.const 1)
  have := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => 0)
    (h := fun b (p : ℕ × ℕ) => (p.2 + b + 1) * (p.2 + b + 1) + 1) Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp S S) (Computable.const 1)).to₂
  exact this.of_eq fun _ => rfl

theorem encode_list_bound_encoding_tower_growth {β : Type} [Encodable β] (b : ℕ) (l : List β) (h : ∀ a ∈ l, encode a ≤ b) :
    encode l ≤ F b l.length := by
  induction l with
  | nil => simp [F]
  | cons a l ih =>
    rw [encode_cons_formula, List.length_cons, tower_growth_succ]
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h a List.mem_cons_self
    have h3 := Nat.pair_lt_max_add_one_sq (encode a) (encode l)
    have h4 : max (encode a) (encode l) + 1 ≤ F b l.length + b + 1 := by
      have : max (encode a) (encode l) ≤ F b l.length + b := max_le (by omega) (by omega)
      omega
    have h5 := Nat.mul_le_mul h4 h4
    rw [sq] at h3
    omega

theorem val_congr_on_support {R : Type} [CommRing R] (c : signed_nat_list) (x x' : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, x i = x' i) :
    c.val x = c.val x' := by
  unfold signed_nat_list.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

def mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem mv_poly_coeff_sum_over_superset {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem total_degree_subadditive {V : Type} (p q : MvPolynomial V ℤ) : mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (p + q) ≤ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding p + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding q := by
  classical
  rw [mv_poly_coeff_sum_over_superset _ support_add, mv_poly_coeff_sum_over_superset p Finset.subset_union_left, mv_poly_coeff_sum_over_superset q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  exact Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem mv_poly_monomial_coeff_sum_le {V : Type} (d : V →₀ ℕ) (k : ℤ) : mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (monomial d k) ≤ k.natAbs := by
  classical
  rw [mv_poly_coeff_sum_over_superset _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem prod_of_vars_or_zero {V : Type} (L : List (MvPolynomial V ℤ)) (h : ∀ p ∈ L, p = 0 ∨ ∃ t, p = X t) :
    L.prod = 0 ∨ ∃ d, L.prod = monomial d 1 := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp⟩
  | cons p L ih =>
    rw [List.prod_cons]
    rcases h p List.mem_cons_self with rfl | ⟨t, rfl⟩
    · simp
    · rcases ih fun q hq => h q (List.mem_cons_of_mem _ hq) with h0 | ⟨d, hd⟩
      · simp [h0]
      · exact Or.inr ⟨Finsupp.single t 1 + d, by rw [hd, X, monomial_mul_monomial, one_mul]⟩

theorem signed_prod_degree_bounds {V : Type} (s : Bool) (L : List (MvPolynomial V ℤ)) (h : ∀ p ∈ L, p = 0 ∨ ∃ t, p = X t) :
    ((if s then -1 else 1) * L.prod).totalDegree ≤ L.length ∧ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding ((if s then -1 else 1) * L.prod) ≤ 1 := by
  have hs : ((if s then -1 else 1) : MvPolynomial V ℤ).totalDegree = 0 := by
    cases s <;> simp
  refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
  · rw [hs, zero_add]
    refine (totalDegree_list_prod L).trans ?_
    have := List.sum_le_length_nsmul (L.map totalDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      rcases h p hp with rfl | ⟨t, rfl⟩
      · simp
      · simp [totalDegree_X])
    simpa using this
  · rcases prod_of_vars_or_zero L h with h0 | ⟨d, hd⟩
    · simp [h0, mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding]
    · rw [hd]
      cases s
      · simpa using mv_poly_monomial_coeff_sum_le d 1
      · have : (-1 : MvPolynomial V ℤ) * monomial d 1 = monomial d (-1) := by
          rw [neg_one_mul, map_neg]
        simpa [this] using mv_poly_monomial_coeff_sum_le d (-1)

theorem circuit_poly_degree_bound {V : Type} (c : signed_nat_list) (y : ℕ → MvPolynomial V ℤ) (hy : ∀ i, y i = 0 ∨ ∃ t, y i = X t)
    (B : ℕ) (hB : ∀ m ∈ c, m.2.length ≤ B) : (c.val y).totalDegree ≤ B ∧ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (c.val y) ≤ c.length := by
  induction c with
  | nil => simp [signed_nat_list.val, mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding]
  | cons m c ih =>
    have ih := ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')
    have complex_sign_to_zmod2 : signed_nat_list.val y (m :: c) = (if m.1 then -1 else 1) * (m.2.map y).prod + signed_nat_list.val y c := by
      simp only [signed_nat_list.val, List.map_cons, List.sum_cons]
    rw [complex_sign_to_zmod2]
    obtain ⟨t1, t2⟩ := signed_prod_degree_bounds m.1 (m.2.map y) (by
      simp only [List.mem_map]
      rintro _ ⟨i, _, rfl⟩
      exact hy i)
    have hm := hB m List.mem_cons_self
    rw [List.length_map] at t1
    refine ⟨(totalDegree_add _ _).trans (max_le (t1.trans hm) ih.1), (total_degree_subadditive _ _).trans ?_⟩
    simp only [List.length_cons]
    omega

end encoding_tower_growth

open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable encoding_tower_growth in
theorem main_result_height_properties : implication_height_properties := fun _ => by
  refine ⟨fun E => ⟨(ratio_map E).1, fun c hc => ((ratio_map E).2 c hc).le⟩, sign_to_pair, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun b => F b b, admissible_growth.computable_nat_implies tower_diagonal_computable, fun β _ l b hl ha => ?_⟩
    exact (encode_list_bound_encoding_tower_growth b l ha).trans (tower_growth_monotone b hl)
  · intro α β _ _ f hf
    let g : ℕ → ℕ := fun n => encode ((decode (α := α) n).map f)
    have hg : Computable g :=
      Computable.encode.comp (Computable.option_map Computable.decode (hf.comp Computable.snd).to₂)
    refine ⟨fun b => ∑ i ∈ Finset.range (b + 1), g i, admissible_growth.computable_nat_implies (partial_sum_computable hg), fun a b h => ?_⟩
    have : encode (f a) < g (encode a) := by simp [g, encodek, encode_some]
    exact this.le.trans (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h)))
  · intro E x x' h hs
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, fun c hc => ?_⟩
    rw [← hy c hc]
    refine val_congr_on_support c _ _ fun m hm i hi => ?_
    have hi' : i < encode E := (((sign_to_pair c).2 m hm).2 i hi).trans ((ratio_map E).2 c hc)
    unfold matrix_patch
    split_ifs
    · exact (h _ (lt_of_le_of_lt (Nat.div_le_self i 2) hi')).symm
    · rfl
  · intro V c v
    obtain ⟨h1, h2⟩ := circuit_poly_degree_bound c (fun i => (v i).elim 0 X) (fun i => by cases v i <;> simp) (encode c)
      fun m hm => ((sign_to_pair c).2 m hm).1
    have h3 := (sign_to_pair c).1
    change _ + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding _ ≤ _
    omega

end bounded_height_framework.algebraic_independence_bounding
