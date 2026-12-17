module

public import Proofs.integral_covering_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties.poly_valuation_coefficient_bounds

open MvPolynomial Encodable bounded_height_framework.V.algebraic_independence_bounding

section Values

variable {R : Type} [CommRing R]

lemma val_empty_list_zero (x : ℕ → R) : signed_nat_list.val x [] = 0 := by simp [signed_nat_list.val]

lemma val_cons_decomposition_poly_valuation_coefficient_bounds (x : ℕ → R) (m : Bool × List ℕ) (p : signed_nat_list) :
    signed_nat_list.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + signed_nat_list.val x p := by
  simp [signed_nat_list.val]

lemma val_append (x : ℕ → R) (p q : signed_nat_list) :
    signed_nat_list.val x (p ++ q) = signed_nat_list.val x p + signed_nat_list.val x q := by
  simp [signed_nat_list.val]

lemma poly_val_map_ring_hom {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : ℕ → R) (p : signed_nat_list) : f (signed_nat_list.val x p) = signed_nat_list.val (fun i => f (x i)) p := by
  induction p with
  | nil => simp [val_empty_list_zero]
  | cons m p ih =>
    rw [val_cons_decomposition_poly_valuation_coefficient_bounds, val_cons_decomposition_poly_valuation_coefficient_bounds, map_add, map_mul, ih, map_list_prod, List.map_map]
    split_ifs <;> simp [Function.comp_def]

lemma poly_val_congr {x x' : ℕ → R} {p : signed_nat_list} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = x' i) :
    signed_nat_list.val x p = signed_nat_list.val x' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [val_cons_decomposition_poly_valuation_coefficient_bounds, val_cons_decomposition_poly_valuation_coefficient_bounds, List.map_congr_left (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma poly_val_eq_aeval (x : ℕ → R) (p : signed_nat_list) :
    signed_nat_list.val x p = aeval x (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  rw [poly_val_map_ring_hom]
  simp

lemma f_is_additive (hL : eval_ring_homomorphism_properties) (p q : signed_nat_list) :
    signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p.sub_2 q) = signed_nat_list.val X p - signed_nat_list.val X q ∧
    signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = signed_nat_list.val X p * signed_nat_list.val X q ∧
    (∀ l, signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p.expand_by_count l) = pderiv l (signed_nat_list.val X p)) ∧
    (p.is_valid_partition = true ↔ signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0) :=
  ⟨(hL p q).2.1, (hL p q).2.2.1, (hL p q).2.2.2.1, (hL p q).2.2.2.2.1⟩

lemma poly_val_sub (hL : eval_ring_homomorphism_properties) (x : ℕ → R) (p q : signed_nat_list) :
    signed_nat_list.val x (p.sub_2 q) = signed_nat_list.val x p - signed_nat_list.val x q := by
  rw [poly_val_eq_aeval, (f_is_additive hL p q).1, map_sub, ← poly_val_eq_aeval, ← poly_val_eq_aeval]

lemma valuation_preserves_multiplication_algebraic_independence_derivations_2 (hL : eval_ring_homomorphism_properties) (x : ℕ → R) (p q : signed_nat_list) :
    signed_nat_list.val x (p.mul q) = signed_nat_list.val x p * signed_nat_list.val x q := by
  rw [poly_val_eq_aeval, (f_is_additive hL p q).2.1, map_mul, ← poly_val_eq_aeval, ← poly_val_eq_aeval]

lemma val_X_pderiv (hL : eval_ring_homomorphism_properties) (x : ℕ → R) (p : signed_nat_list) (l : ℕ) :
    signed_nat_list.val x (p.expand_by_count l) = aeval x (pderiv l (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p)) := by
  rw [poly_val_eq_aeval, (f_is_additive hL p p).2.2.1]

lemma poly_val_zero_of_is_zero (hL : eval_ring_homomorphism_properties) (x : ℕ → R) {p : signed_nat_list}
    (h : p.is_valid_partition = true) : signed_nat_list.val x p = 0 := by
  rw [poly_val_eq_aeval, (f_is_additive hL p p).2.2.2.1 h, map_zero]

lemma poly_val_nonzero_of_not_is_zero (hL : eval_ring_homomorphism_properties) {p : signed_nat_list} (h : p.is_valid_partition = false) :
    signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p ≠ 0 := fun h0 => by
  rw [← (f_is_additive hL p p).2.2.2] at h0
  simp [h0] at h

lemma poly_val_dot_product (hL : eval_ring_homomorphism_properties) (x : ℕ → R) : ∀ p q : List signed_nat_list,
    signed_nat_list.val x (signed_nat_list.mul_polynomials_signed_list_polynomial_verification p q) =
      ∑ l ∈ Finset.range p.length, signed_nat_list.val x (p.getD l []) * signed_nat_list.val x (q.getD l [])
  | [], q => by simp [signed_nat_list.mul_polynomials_signed_list_polynomial_verification, val_empty_list_zero]
  | a :: p, [] => by simp [signed_nat_list.mul_polynomials_signed_list_polynomial_verification, val_empty_list_zero]
  | a :: p, b :: q => by
    rw [show signed_nat_list.mul_polynomials_signed_list_polynomial_verification (a :: p) (b :: q) = a.mul b ++ signed_nat_list.mul_polynomials_signed_list_polynomial_verification p q by simp [signed_nat_list.mul_polynomials_signed_list_polynomial_verification],
      val_append, valuation_preserves_multiplication_algebraic_independence_derivations_2 hL, poly_val_dot_product hL x p q, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma list_get_d_mem_or_default {α : Type} (l : List α) (d : α) (k : ℕ) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rcases lt_or_ge k l.length with h | h
  · exact Or.inl (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

lemma poly_val_dot_product_zero (hL : eval_ring_homomorphism_properties) (x : ℕ → R) (p q : List signed_nat_list)
    (hq : ∀ b ∈ q, signed_nat_list.val x b = 0) : signed_nat_list.val x (signed_nat_list.mul_polynomials_signed_list_polynomial_verification p q) = 0 := by
  rw [poly_val_dot_product hL]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases list_get_d_mem_or_default q [] l with h | h
  · rw [hq _ h, mul_zero]
  · rw [h, val_empty_list_zero, mul_zero]

lemma poly_val_prod_foldr (hL : eval_ring_homomorphism_properties) (x : ℕ → R) (l : List problem_type) :
    signed_nat_list.val x (l.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (l.map fun P => signed_nat_list.val x P.1).prod := by
  induction l with
  | nil => simp [signed_nat_list.val]
  | cons P l ih => rw [List.foldr_cons, valuation_preserves_multiplication_algebraic_independence_derivations_2 hL, ih, List.map_cons, List.prod_cons]

end Values

open Classical in
def rename_index_map {ι : Type} (e : ι → ℕ) (i : ℕ) : MvPolynomial ι ℤ :=
  if h : ∃ t, e t = i then X h.choose else 0

lemma rename_poly_val_eq {ι : Type} (e : ι → ℕ) (p : signed_nat_list)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) :
    rename e (signed_nat_list.val (rename_index_map e) p) = signed_nat_list.val X p := by
  rw [poly_val_map_ring_hom]
  exact poly_val_congr fun m hm i hi => by
    rw [rename_index_map, dite_eq_left_of_eq_true (eq_true (hp m hm i hi)), rename_X,
      (hp m hm i hi).choose_spec]

lemma aeval_rename_eq_eval_poly_valuation_coefficient_bounds {ι R : Type} [CommRing R] (e : ι → ℕ) (p : signed_nat_list)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) (z : ℕ → R) :
    aeval (fun t => z (e t)) (signed_nat_list.val (rename_index_map e) p) = signed_nat_list.val z p := by
  rw [show (fun t => z (e t)) = z ∘ e from rfl, ← aeval_rename, rename_poly_val_eq e p hp,
    ← poly_val_eq_aeval]

section approximation_condition_weighted_triple_approximation

variable {σ : Type}

def polynomial_l1_norm_local_density_root_counting (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma sum_abs_coeffs_over_superset_poly_valuation_coefficient_bounds {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    polynomial_l1_norm_local_density_root_counting P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    simp [ha]

lemma l1_norm_add_le (P Q : MvPolynomial σ ℤ) :
    polynomial_l1_norm_local_density_root_counting (P + Q) ≤ polynomial_l1_norm_local_density_root_counting P + polynomial_l1_norm_local_density_root_counting Q := by
  classical
  rw [sum_abs_coeffs_over_superset_poly_valuation_coefficient_bounds (s := P.support ∪ Q.support) support_add,
    sum_abs_coeffs_over_superset_poly_valuation_coefficient_bounds (s := P.support ∪ Q.support) Finset.subset_union_left,
    sum_abs_coeffs_over_superset_poly_valuation_coefficient_bounds (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma sum_abs_coeffs_neg_poly_valuation_coefficient_bounds (P : MvPolynomial σ ℤ) : polynomial_l1_norm_local_density_root_counting (-P) = polynomial_l1_norm_local_density_root_counting P := by
  simp [polynomial_l1_norm_local_density_root_counting, support_neg]

lemma l1_norm_monomial_local_density_root_counting (d : σ →₀ ℕ) (c : ℤ) : polynomial_l1_norm_local_density_root_counting (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [polynomial_l1_norm_local_density_root_counting, hc]
  · simp [polynomial_l1_norm_local_density_root_counting, support_monomial, hc]

lemma l1_norm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_l1_norm_local_density_root_counting (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomial_l1_norm_local_density_root_counting (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_l1_norm_local_density_root_counting]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (l1_norm_add_le _ _).trans (by omega)

lemma l1_norm_mul_le (P Q : MvPolynomial σ ℤ) :
    polynomial_l1_norm_local_density_root_counting (P * Q) ≤ polynomial_l1_norm_local_density_root_counting P * polynomial_l1_norm_local_density_root_counting Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h]
  refine (l1_norm_finset_sum_le _ _).trans ?_
  calc ∑ a ∈ P.support, polynomial_l1_norm_local_density_root_counting (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (l1_norm_finset_sum_le _ _).trans
          (by simp [l1_norm_monomial_local_density_root_counting, Int.natAbs_mul])
    _ = polynomial_l1_norm_local_density_root_counting P * polynomial_l1_norm_local_density_root_counting Q := by rw [polynomial_l1_norm_local_density_root_counting, polynomial_l1_norm_local_density_root_counting, Finset.sum_mul_sum]

lemma sum_abs_coeffs_one : polynomial_l1_norm_local_density_root_counting (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', l1_norm_monomial_local_density_root_counting]
  rfl

lemma l1_norm_finprod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_l1_norm_local_density_root_counting (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polynomial_l1_norm_local_density_root_counting (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma det_total_degree_and_norm_bound {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ)) {D B : ℕ}
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hB : ∀ i j, polynomial_l1_norm_local_density_root_counting (M i j) ≤ B) :
    M.det.totalDegree ≤ s * D ∧ polynomial_l1_norm_local_density_root_counting M.det ≤ s.factorial * B ^ s := by
  have bounded_dep_constant : ∀ (σ' : Equiv.Perm (Fin s)) (Q : MvPolynomial σ ℤ),
      (Equiv.Perm.sign σ' • Q).totalDegree = Q.totalDegree ∧
        polynomial_l1_norm_local_density_root_counting (Equiv.Perm.sign σ' • Q) = polynomial_l1_norm_local_density_root_counting Q := by
    intro σ' Q
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;>
      simp [h, Units.smul_def, totalDegree_neg, sum_abs_coeffs_neg_poly_valuation_coefficient_bounds]
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
    rw [(bounded_dep_constant σ' _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hD _ _
      _ = s * D := by simp
  · refine (l1_norm_finset_sum_le _ _).trans ?_
    calc ∑ σ' : Equiv.Perm (Fin s), polynomial_l1_norm_local_density_root_counting (Equiv.Perm.sign σ' • ∏ i, M (σ' i) i)
        ≤ ∑ h_perm_sum : Equiv.Perm (Fin s), B ^ s := Finset.sum_le_sum fun σ' _ => by
          rw [(bounded_dep_constant σ' _).2]
          refine (l1_norm_finprod_le _ _).trans ?_
          simpa using Finset.prod_le_pow_card Finset.univ _ B fun i _ => hB (σ' i) i
      _ = s.factorial * B ^ s := by simp [Fintype.card_perm]

lemma poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

lemma prod_rename_degree_and_norm (e : σ → ℕ) (L : List ℕ) :
    ((L.map (rename_index_map e)).prod).totalDegree ≤ L.length ∧
      polynomial_l1_norm_local_density_root_counting (L.map (rename_index_map e)).prod ≤ 1 := by
  induction L with
  | nil => simp [sum_abs_coeffs_one]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    have hi : (rename_index_map e i).totalDegree ≤ 1 ∧ polynomial_l1_norm_local_density_root_counting (rename_index_map e i) ≤ 1 := by
      unfold rename_index_map
      split_ifs
      · exact ⟨(totalDegree_X _).le, by rw [X, l1_norm_monomial_local_density_root_counting]; rfl⟩
      · simp [polynomial_l1_norm_local_density_root_counting]
    refine ⟨(totalDegree_mul _ _).trans ?_, (l1_norm_mul_le _ _).trans ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using Nat.mul_le_mul hi.2 ih.2

lemma val_rename_degree_and_norm_bound (e : σ → ℕ) (E : ℕ) : ∀ p : signed_nat_list, (∀ m ∈ p, m.2.length ≤ E) →
    (signed_nat_list.val (rename_index_map e) p).totalDegree ≤ E ∧ polynomial_l1_norm_local_density_root_counting (signed_nat_list.val (rename_index_map e) p) ≤ p.length
  | [], _ => by simp [val_empty_list_zero, polynomial_l1_norm_local_density_root_counting]
  | m :: p, h => by
    obtain ⟨h1, h2⟩ := prod_rename_degree_and_norm e m.2
    obtain ⟨h3, h4⟩ := val_rename_degree_and_norm_bound e E p fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hs : ((if m.1 then -1 else 1) * (m.2.map (rename_index_map e)).prod).totalDegree ≤ E ∧
        polynomial_l1_norm_local_density_root_counting ((if m.1 then -1 else 1) * (m.2.map (rename_index_map e)).prod) ≤ 1 := by
      split_ifs
      · rw [neg_one_mul, totalDegree_neg, sum_abs_coeffs_neg_poly_valuation_coefficient_bounds]; exact ⟨h1.trans hm, h2⟩
      · rw [one_mul]; exact ⟨h1.trans hm, h2⟩
    rw [val_cons_decomposition_poly_valuation_coefficient_bounds]
    refine ⟨(totalDegree_add _ _).trans (max_le hs.1 h3), (l1_norm_add_le _ _).trans ?_⟩
    simp only [List.length_cons]; omega

end approximation_condition_weighted_triple_approximation

lemma encode_mem_le_encode_list {α : Type} [Encodable α] {a : α} : ∀ {l : List α}, a ∈ l →
    encode a ≤ encode l
  | b :: l, h => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (encode_mem_le_encode_list h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

lemma encode_fst_le_encode_pair {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.1 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.left_le_pair _ _

lemma encode_snd_le_encode_pair {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.2 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.right_le_pair _ _

lemma eval_poly_degree_bound {σ : Type} (e : σ → ℕ) {p : signed_nat_list} {E : ℕ} (h : encode p ≤ E) :
    (signed_nat_list.val (rename_index_map e) p).totalDegree ≤ E ∧ polynomial_l1_norm_local_density_root_counting (signed_nat_list.val (rename_index_map e) p) ≤ E := by
  obtain ⟨h1, h2⟩ := val_rename_degree_and_norm_bound e E p fun m hm =>
    (length_le_encode _).trans ((encode_snd_le_encode_pair m).trans ((encode_mem_le_encode_list hm).trans h))
  exact ⟨h1, h2.trans ((length_le_encode p).trans h)⟩

lemma eval_poly_bounded_by {σ : Type} (e : σ → ℕ) {p : signed_nat_list} {E : ℕ} (h : encode p ≤ E) :
    bounded_height_number_field_structure E (signed_nat_list.val (rename_index_map e) p) :=
  ⟨(eval_poly_degree_bound e h).1, (eval_poly_degree_bound e h).2.trans Nat.lt_two_pow_self.le⟩

def tower_bound_poly_valuation_coefficient_bounds (E : ℕ) : ℕ := ((E + 2) ^ (E + 2)) ^ 2

lemma le_tower_bound (E : ℕ) : E ≤ tower_bound_poly_valuation_coefficient_bounds E := by
  unfold tower_bound_poly_valuation_coefficient_bounds
  calc E ≤ E + 2 := by omega
    _ ≤ (E + 2) ^ (E + 2) := Nat.le_self_pow (by omega) _
    _ ≤ ((E + 2) ^ (E + 2)) ^ 2 := Nat.le_self_pow (by omega) _

lemma factorial_power_le_tower_bound {E s : ℕ} (hs : s ≤ E) :
    s * E ≤ tower_bound_poly_valuation_coefficient_bounds E ∧ s.factorial * E ^ s ≤ 2 ^ tower_bound_poly_valuation_coefficient_bounds E := by
  have hA : E ≤ (E + 2) ^ (E + 2) :=
    (show E ≤ E + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have h1 : s.factorial ≤ (E + 2) ^ (E + 2) :=
    (Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left (by omega) s).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : E ^ s ≤ (E + 2) ^ (E + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold tower_bound_poly_valuation_coefficient_bounds; rw [sq]; exact Nat.mul_le_mul (hs.trans hA) hA
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold tower_bound_poly_valuation_coefficient_bounds; rw [sq]; exact Nat.mul_le_mul h1 h2

lemma vanishes_at_monotone {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := hx
  exact ⟨p, q, poly_degree_monotone_algebraic_independence_bounding h hp, poly_degree_monotone_algebraic_independence_bounding h hq, h1, h2⟩

lemma indices_bounded_iff {a : ℕ} {L : List ℕ} {p : signed_nat_list} :
    p.bounded_by_signed_list_polynomial_verification a L = true ↔ ∀ m ∈ p, ∀ i ∈ m.2, i < a ∨ i ∈ L := by
  simp [signed_nat_list.bounded_by_signed_list_polynomial_verification]

lemma indices_bounded_empty_list {a : ℕ} {p : signed_nat_list} (h : p.bounded_by_signed_list_polynomial_verification a [] = true) :
    ∀ m ∈ p, ∀ i ∈ m.2, i < a := fun m hm i hi => by
  simpa using indices_bounded_iff.1 h m hm i hi

lemma is_monomial_iff {a : ℕ} {p : signed_nat_list} :
    p.is_witness a = true ↔ p.bounded_by_signed_list_polynomial_verification a [] = true ∧ p.is_valid_partition = false := by
  simp [signed_nat_list.is_witness]

lemma valuation_nonzero_on_invertible_pair (hL : eval_ring_homomorphism_properties) {N : ℕ} {K : Type} [Field K] [CharZero K] {x : ℕ → K}
    (hx : AlgebraicIndependent ℚ fun i : Fin N => x i) {p : signed_nat_list}
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) (hz : p.is_valid_partition = false) : signed_nat_list.val x p ≠ 0 := by
  have hr : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t : Fin N, (t : ℕ) = i := fun m hm i hi =>
    ⟨⟨i, hp m hm i hi⟩, rfl⟩
  have hQ : signed_nat_list.val (rename_index_map (Fin.val : Fin N → ℕ)) p ≠ 0 := fun h =>
    poly_val_nonzero_of_not_is_zero hL hz (by rw [← rename_poly_val_eq _ p hr, h, map_zero])
  rw [← aeval_rename_eq_eval_poly_valuation_coefficient_bounds _ p hr x]
  intro h0
  apply hQ
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) (signed_nat_list.val (rename_index_map (Fin.val : Fin N → ℕ)) p) = 0 :=
    algebraicIndependent_iff.1 hx _ (by rw [aeval_map_algebraMap]; exact h0)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hm, map_zero])

lemma eval_poly_in_subfield {K : Type} [Field K] [CharZero K] (S : IntermediateField ℚ K) {x : ℕ → K} {p : signed_nat_list}
    (h : ∀ m ∈ p, ∀ i ∈ m.2, x i ∈ S) : signed_nat_list.val x p ∈ S := by
  induction p with
  | nil => rw [val_empty_list_zero]; exact zero_mem S
  | cons m p ih =>
    rw [val_cons_decomposition_poly_valuation_coefficient_bounds]
    refine add_mem (mul_mem ?_ (list_prod_mem ?_))
      (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    · split_ifs
      · exact neg_mem (one_mem S)
      · exact one_mem S
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact h m List.mem_cons_self i hi

lemma valuation_prod_le_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) : O.valuation (L.map x).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_le_one' (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma valuation_prod_lt_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) (h' : ∃ i ∈ L, O.valuation (x i) < 1) :
    O.valuation (L.map x).prod < 1 := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h'; simp at hi
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hL' : ∀ j ∈ L, O.valuation (x j) ≤ 1 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, hj, h_j_lt_w⟩ := h'
    rcases List.mem_cons.1 hj with rfl | hj
    · calc O.valuation (x j) * O.valuation (L.map x).prod ≤ O.valuation (x j) * 1 :=
            mul_le_mul_right (valuation_prod_le_one O x L hL') _
        _ < 1 := by rwa [mul_one]
    · calc O.valuation (x i) * O.valuation (L.map x).prod ≤ 1 * O.valuation (L.map x).prod :=
            mul_le_mul_left (h i List.mem_cons_self) _
        _ < 1 := by rw [one_mul]; exact ih hL' ⟨j, hj, h_j_lt_w⟩

lemma valuation_eval_poly_lt_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K) :
    ∀ p : signed_nat_list, (∀ m ∈ p, (∀ i ∈ m.2, O.valuation (x i) ≤ 1) ∧ ∃ i ∈ m.2, O.valuation (x i) < 1) →
      O.valuation (signed_nat_list.val x p) < 1
  | [], _ => by simp [val_empty_list_zero]
  | m :: p, h => by
    rw [val_cons_decomposition_poly_valuation_coefficient_bounds]
    refine Valuation.map_add_lt _ ?_
      (valuation_eval_poly_lt_one O x p fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    rw [map_mul]
    have h1 : O.valuation (if m.1 then (-1 : K) else 1) = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact valuation_prod_lt_one O x m.2 (h m List.mem_cons_self).1 (h m List.mem_cons_self).2

lemma inverse_not_in_valuation_ring {K : Type} [Field K] (O : ValuationSubring K) {b c : K}
    (h : b * c = 1) (hb : b ∉ O) : O.valuation c < 1 := by
  have h1 : 1 < O.valuation b := lt_of_not_ge fun h' => hb ((O.valuation_le_one_iff b).1 h')
  by_contra h2'
  have h2 := not_lt.1 h2'
  have h3 : O.valuation b * O.valuation c = 1 := by rw [← map_mul, h, map_one]
  have h4 : O.valuation b ≤ O.valuation b * O.valuation c := le_mul_of_one_le_right' h2
  rw [h3] at h4
  exact absurd h1 (not_lt.2 h4)

lemma sections_choice_lemma {α : Type} (B : α → Prop) : ∀ L : List (List α),
    (∀ l ∈ L, ∃ t ∈ l, B t) → ∃ ch ∈ L.sections, ∀ t ∈ ch, B t
  | [], _ => ⟨[], by simp, by simp⟩
  | l :: L, h => by
    obtain ⟨t, ht, hB⟩ := h l List.mem_cons_self
    obtain ⟨ch, hch, hB'⟩ := sections_choice_lemma B L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨t :: ch, List.mem_sections.2 (List.Forall₂.cons ht (List.mem_sections.1 hch)), ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hB, hB' u hu]

lemma zip_surjective_on_right {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {b : β} (hb : b ∈ l') : ∃ a, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨l[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩

lemma zipIdx_element_at_index {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

lemma consecutive_terms_product_one {K : Type} [Field K] (C : config_clause_construction) {x' : ℕ → K}
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ q ∈ C.clauses_list, signed_nat_list.val x' q = 0) {t : ℕ} (ht : t ∈ C.eval_term) :
    x' t * x' (t + 1) = 1 := by
  have hm : [(false, [t, t + 1]), (true, [])] ∈ C.clauses_list := by
    simp only [config_clause_construction.clauses_list, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)))
  have h := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ hm
  simp [signed_nat_list.val] at h
  linear_combination h

end bounded_height_framework.V.extended_scheme_height_properties.poly_valuation_coefficient_bounds
