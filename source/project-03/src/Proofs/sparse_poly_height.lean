module
public import Proofs.torsion_height_sign_consistency
public import Proofs.height_normalization
public import Proofs.height_subadditivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Polynomial

section section_name_48

variable {K : Type} [Field K] [NumberField K]

private theorem height_zero_is_zero_height_and_lattice_definitions : log_height_single_element (0 : K) = 0 := by
  rw [height_normalization_conjecture_theorem.1 K, Height.logHeight₁_zero, zero_div]

private theorem height_one_is_zero_height_and_lattice_definitions : log_height_single_element (1 : K) = 0 := by
  rw [height_normalization_conjecture_theorem.1 K, Height.logHeight₁_one, zero_div]

private theorem height_neg_eq_height_and_lattice_definitions (x : K) : log_height_single_element (-x) = log_height_single_element x := by
  rw [height_normalization_conjecture_theorem.1 K, height_normalization_conjecture_theorem.1 K, Height.logHeight₁_neg]

private theorem height_sum_bound_height_and_lattice_definitions (m : Multiset K) {η : ℝ}
    (h : ∀ x ∈ m, log_height_single_element x ≤ η) :
    log_height_single_element m.sum ≤ Multiset.card m * (η + Real.log 2) := by
  induction m using Multiset.induction_on with
  | empty => simp [height_zero_is_zero_height_and_lattice_definitions]
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have bound_add_diophantine_approximation_bounds_7 := (height_subadditivity_from_normalization height_normalization_conjecture_theorem K a m.sum).2
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    linarith

private def monomial_triple_to_poly (t : ℕ × ℕ × K) : K[X][X] := monomial t.1 (monomial t.2.1 t.2.2)

private def sparse_poly_representation (c : ℕ) (η : ℝ) (D : ℕ) (P : K[X][X]) : Prop :=
  ∃ m : Multiset (ℕ × ℕ × K), Multiset.card m ≤ c ∧
    (∀ t ∈ m, log_height_single_element t.2.2 ≤ η ∧ t.2.1 ≤ D) ∧ P = (m.map monomial_triple_to_poly).sum

private theorem sparse_poly_representation.weight_dominate {c c' D D' : ℕ} {η η' : ℝ} {P : K[X][X]}
    (h : sparse_poly_representation c η D P) (hc : c ≤ c') (hη : η ≤ η') (hD : D ≤ D') :
    sparse_poly_representation c' η' D' P := by
  obtain ⟨m, hm, hh, rfl⟩ := h
  exact ⟨m, hm.trans hc, fun t ht => ⟨(hh t ht).1.trans hη, (hh t ht).2.trans hD⟩, rfl⟩

private theorem bounded_poly_one {η : ℝ} (hη : 0 ≤ η) (D : ℕ) :
    sparse_poly_representation 1 η D (1 : K[X][X]) := by
  refine ⟨{(0, 0, 1)}, by simp, ?_, ?_⟩
  · intro t ht
    rw [Multiset.mem_singleton] at ht
    subst ht
    exact ⟨by rw [height_one_is_zero_height_and_lattice_definitions]; exact hη, Nat.zero_le D⟩
  · simp [monomial_triple_to_poly]

private theorem sparse_poly_representation.add {c₁ c₂ D : ℕ} {η : ℝ} {P Q : K[X][X]}
    (hP : sparse_poly_representation c₁ η D P) (hQ : sparse_poly_representation c₂ η D Q) :
    sparse_poly_representation (c₁ + c₂) η D (P + Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨m₁ + m₂, by rw [Multiset.card_add]; omega, ?_, by rw [Multiset.map_add, Multiset.sum_add]⟩
  intro t ht
  rcases Multiset.mem_add.1 ht with ht | ht
  · exact hh₁ t ht
  · exact hh₂ t ht

private theorem sparse_poly_representation.int_neg_primrec {c D : ℕ} {η : ℝ} {P : K[X][X]}
    (hP : sparse_poly_representation c η D P) : sparse_poly_representation c η D (-P) := by
  obtain ⟨m, hc, hh, rfl⟩ := hP
  refine ⟨m.map fun t => (t.1, t.2.1, -t.2.2), by simpa using hc, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    exact ⟨by rw [height_neg_eq_height_and_lattice_definitions]; exact (hh s hs).1, (hh s hs).2⟩
  · rw [Multiset.map_map, ← Multiset.sum_map_neg]
    congr 1
    refine Multiset.map_congr rfl fun t _ => ?_
    simp [monomial_triple_to_poly]

omit [NumberField K] in
private theorem eval_multiset_product_expansion (m₁ m₂ : Multiset (ℕ × ℕ × K)) :
    (m₁.map monomial_triple_to_poly).sum * (m₂.map monomial_triple_to_poly).sum =
      ((m₁ ×ˢ m₂).map fun p => monomial_triple_to_poly
        (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2)).sum := by
  induction m₁ using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, add_mul, ih, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 2
    refine Multiset.map_congr rfl fun s _ => ?_
    simp [monomial_triple_to_poly, monomial_mul_monomial]

private theorem sparse_poly_representation.mul {c₁ c₂ D₁ D₂ : ℕ} {η₁ η₂ : ℝ} {P Q : K[X][X]}
    (hP : sparse_poly_representation c₁ η₁ D₁ P) (hQ : sparse_poly_representation c₂ η₂ D₂ Q) :
    sparse_poly_representation (c₁ * c₂) (η₁ + η₂) (D₁ + D₂) (P * Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨(m₁ ×ˢ m₂).map fun p => (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2), ?_, ?_,
    by rw [eval_multiset_product_expansion, Multiset.map_map]; rfl⟩
  · rw [Multiset.card_map, Multiset.card_product]
    exact Nat.mul_le_mul hc₁ hc₂
  · intro t ht
    obtain ⟨⟨t₁, t₂⟩, hp, rfl⟩ := Multiset.mem_map.1 ht
    rw [Multiset.mem_product] at hp
    exact ⟨((height_subadditivity_from_normalization height_normalization_conjecture_theorem K _ _).1).trans
      (add_le_add (hh₁ t₁ hp.1).1 (hh₂ t₂ hp.2).1), add_le_add (hh₁ t₁ hp.1).2 (hh₂ t₂ hp.2).2⟩

private theorem sparse_poly_representation.bounded_weight_smul {c D : ℕ} {η : ℝ} {P : K[X][X]} (s : ℤˣ)
    (hP : sparse_poly_representation c η D P) : sparse_poly_representation c η D (s • P) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hP
  · simpa using hP.int_neg_primrec

private theorem bounded_poly_finset_sum_height_and_lattice_definitions {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, sparse_poly_representation c η D (f i)) :
    sparse_poly_representation (s.card * c) η D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).weight_dominate ?_ le_rfl le_rfl
    rw [Finset.card_insert_of_notMem ha]
    nlinarith

private theorem bounded_poly_finset_prod {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, sparse_poly_representation c η D (f i)) :
    sparse_poly_representation (c ^ s.card) (s.card * η) (s.card * D) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_poly_one (K := K) le_rfl 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (sparse_poly_representation.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).weight_dominate ?_ ?_ ?_ <;>
      rw [Finset.card_insert_of_notMem ha]
    · rw [pow_succ, mul_comm]
    · push_cast
      linarith
    · nlinarith

omit [NumberField K] in
private theorem coeff_of_multiset_sum (m : Multiset (ℕ × ℕ × K)) (i l : ℕ) :
    (((m.map monomial_triple_to_poly).sum).coeff i).coeff l =
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add, ih, monomial_triple_to_poly]
    congr 1
    by_cases h₁ : t.1 = i <;> by_cases h₂ : t.2.1 = l <;> simp [h₁, h₂, coeff_monomial]

omit [NumberField K] in
private theorem natDegree_bound_from_multiset (m : Multiset (ℕ × ℕ × K)) {D : ℕ}
    (h : ∀ t ∈ m, t.2.1 ≤ D) (i : ℕ) : (((m.map monomial_triple_to_poly).sum).coeff i).natDegree ≤ D := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add]
    refine natDegree_add_le_of_degree_le ?_ (ih fun s hs => h s (Multiset.mem_cons_of_mem hs))
    rw [monomial_triple_to_poly, coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans (h t (Multiset.mem_cons_self t m))
    · simp

private theorem matrix_entry_bounded_poly {ι : Type} [DecidableEq ι] (T : ℕ) (hA : ℝ)
    (hA₀ : 0 ≤ hA) (A : Matrix ι ι K[X]) (total_coeff_degree : ∀ a b, (A a b).natDegree ≤ T)
    (h_approx_bound_11 : ∀ a b l, log_height_single_element ((A a b).coeff l) ≤ hA) (a b : ι) :
    sparse_poly_representation (T + 2) hA 1
      ((if a = b then C X else 0) - (A a b).map C) := by
  refine ⟨(Multiset.range (T + 1)).map (fun l => (l, 0, -(A a b).coeff l)) +
    {(0, 1, if a = b then 1 else 0)}, by simp, ?_, ?_⟩
  · intro t ht
    rcases Multiset.mem_add.1 ht with ht | ht
    · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 ht
      exact ⟨by rw [height_neg_eq_height_and_lattice_definitions]; exact h_approx_bound_11 a b l, Nat.zero_le 1⟩
    · rw [Multiset.mem_singleton] at ht
      subst ht
      refine ⟨?_, le_rfl⟩
      split_ifs
      · rw [height_one_is_zero_height_and_lattice_definitions]; exact hA₀
      · rw [height_zero_is_zero_height_and_lattice_definitions]; exact hA₀
  · have is_unit_preserved_under_ring_map : (A a b).map C =
        ∑ l ∈ Finset.range (T + 1), monomial l (monomial 0 ((A a b).coeff l)) := by
      conv_lhs => rw [as_sum_range' ((A a b).map C) (T + 1)
        (Nat.lt_succ_of_le ((natDegree_map_le).trans (total_coeff_degree a b)))]
      simp [coeff_map, monomial_zero_left]
    have hdiag : (if a = b then C X else 0 : K[X][X]) =
        monomial 0 (monomial 1 (if a = b then 1 else 0)) := by
      split_ifs <;> simp [monomial_zero_left, monomial_one_one_eq_X]
    rw [is_unit_preserved_under_ring_map, hdiag, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_singleton,
      Multiset.sum_singleton, sub_eq_add_neg, add_comm, Finset.sum_eq_multiset_sum,
      ← Multiset.sum_map_neg, Finset.range_val]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun l _ => ?_
      simp [monomial_triple_to_poly]

end section_name_48

theorem determinant_height_degree_bound_instance : determinant_height_degree_bound := by
  intro K _ _ ι _ _ T hA A total_coeff_degree h_approx_bound_11
  have hrep : sparse_poly_representation ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι)
      (Fintype.card ι * (hA : ℝ)) (Fintype.card ι) (char_poly_of_matrix A) := by
    rw [char_poly_of_matrix, Matrix.det_apply]
    have hsum := bounded_poly_finset_sum_height_and_lattice_definitions Finset.univ _ fun σ _ =>
      (bounded_poly_finset_prod (s := Finset.univ) (η := (hA : ℝ)) _
        fun i _ => matrix_entry_bounded_poly T hA (Nat.cast_nonneg hA) A total_coeff_degree h_approx_bound_11 (σ i) i
        ).bounded_weight_smul (Equiv.Perm.sign σ)
    simpa [Finset.card_univ, Fintype.card_perm, Matrix.of_apply] using hsum
  obtain ⟨m, hc, hh, hP⟩ := hrep
  refine ⟨fun i l => ?_, fun i => ?_⟩
  · rw [hP, coeff_of_multiset_sum]
    have hη : (0 : ℝ) ≤ Fintype.card ι * (hA : ℝ) := by positivity
    have hle := height_sum_bound_height_and_lattice_definitions
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0) (η := Fintype.card ι * (hA : ℝ))
      fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      split_ifs
      · exact (hh t ht).1
      · rw [height_zero_is_zero_height_and_lattice_definitions]; exact hη
    rw [Multiset.card_map] at hle
    have hc' : (Multiset.card m : ℝ) ≤
        ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι : ℕ) := by exact_mod_cast hc
    have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    refine hle.trans ?_
    rw [bound_N_T_hA]
    push_cast at hc' ⊢
    have hpos : (0 : ℝ) ≤ Fintype.card ι * (hA : ℝ) + Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    calc (Multiset.card m : ℝ) * (Fintype.card ι * (hA : ℝ) + Real.log 2)
        ≤ (Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι *
          (Fintype.card ι * (hA : ℝ) + Real.log 2) := mul_le_mul_of_nonneg_right hc' hpos
      _ ≤ (Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι *
          (Fintype.card ι * (hA : ℝ) + 1) := by gcongr
  · rw [hP]
    exact natDegree_bound_from_multiset m (fun t ht => (hh t ht).2) i

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
