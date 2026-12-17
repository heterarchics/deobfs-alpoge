module
public import Proofs.witt_vector_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section section_name_9
variable {σ S : Type} [CommRing S]

def filter_ideal_mv_poly (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (w : (σ →₀ ℕ) →+ ℤ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem graded_valuation_membership_iff {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (filter_ideal_mv_poly Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem graded_valuation_monotone {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (filter_ideal_mv_poly Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((graded_valuation_membership_iff.1 hP) J)

variable (S) in
def trivial_valuation_graded_valuation_witt_vectors : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem trivial_valuation_membership {x : ℤ} {a : S} : a ∈ (trivial_valuation_graded_valuation_witt_vectors S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem trivial_valuation_monotone : Monotone (trivial_valuation_graded_valuation_witt_vectors S).F := fun x y h a ha => by
  rw [trivial_valuation_membership] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end section_name_9

section product_span_submodule_discriminant_height_main
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant R} {m : ℕ}

theorem witt_vector_product_bound (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (γ v) m (z v))
    (d : σ →₀ ℕ) : valuation_weight_filtration.coeff_in_filter_scaled F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (valuation_weight_filtration.coeff_in_filter_scaled.one_2 : valuation_weight_filtration.coeff_in_filter_scaled F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add, Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem witt_vector_power_difference_bound {z z' : WittVector p R} {γ δ : ℤ} (hz : valuation_weight_filtration.coeff_in_filter_scaled F γ m z)
    (hz' : valuation_weight_filtration.coeff_in_filter_scaled F γ m z') (hd : valuation_weight_filtration.coeff_in_filter_scaled F (δ + γ) m (z - z')) (k : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  rw [← geom_sum₂_mul]
  refine ((valuation_weight_filtration.coeff_in_filter_scaled.growth_bound_finset_sum (γ := k * γ) fun i hi => ?_).mul hd).approx_eq_gamma (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).approx_eq_gamma ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem prod_diff_congruence (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (γ v) m (z v)) (hz' : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (γ v) m (z' v))
    (hd : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled F (δ + Finsupp.weight γ d) m ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).approx_eq_gamma (by ring)).add
      (((witt_vector_power_difference_bound (hz v) (hz' v) (hd v) k).mul (witt_vector_product_bound z' γ hz' b)).approx_eq_gamma (by ring))

end product_span_submodule_discriminant_height_main

section weights
variable {κ : Type} {dep : κ → ℕ}

def weight_of_element (p : ℕ) (dep : κ → ℕ) : grid_index_type dep →+ ℤ := Finsupp.weight fun v : tree_node_tree_pullback_submodule dep => (p : ℤ) ^ v.1.2

theorem p_power_weight_sum_decomp (p : ℕ) [Fintype κ] [DecidableEq κ] (J : grid_index_type dep) :
    weight_of_element p dep J = ∑ l, (predicate_closed_under_iterate p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [predicate_closed_under_iterate]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [predicate_closed_under_iterate, map_add, Nat.cast_add]
  | single v k =>
    rw [weight_of_element, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [predicate_closed_under_iterate, Finsupp.weight_single]
    · intro l _ hl
      simp [predicate_closed_under_iterate, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem normalized_weight_ratio {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : grid_index_type fun _ : κ => m + 1) : max_fiber_cardinality p 1 J = (weight_of_element p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [weighted_sum_fintype_formula, p_power_weight_sum_decomp]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem weight_sum_elim {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem map_preserves_congruence_graded_valuation_witt_vectors {σ : Type} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (ha : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m a) :
    valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, graded_valuation_membership_iff]
  intro J
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · subst left_kernel_of_one_minus_eps; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem zero_congruence_trivial {m : ℕ} (a : WittVector p S) : valuation_weight_filtration.coeff_in_filter_scaled (trivial_valuation_graded_valuation_witt_vectors S) 0 m a := fun j _ => by
  rw [trivial_valuation_membership]; left; simp

omit [Fact p.Prime] in
theorem var_in_filtration_level {σ : Type} {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (filter_ideal_mv_poly Φ w).F x := by
  classical
  rw [graded_valuation_membership_iff]
  intro J
  rw [coeff_X]
  split_ifs with left_kernel_of_one_minus_eps
  · subst left_kernel_of_one_minus_eps; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem variable_in_scaled_weight_filter {κ : Type} {dep : κ → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (k : ℤ) (v : tree_node_tree_pullback_submodule dep) :
    (X v : computable_with_exp_bound S dep) ∈ (filter_ideal_mv_poly Φ (k • weight_of_element p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  var_in_filtration_level v (by simp [weight_of_element, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem witt_vector_single_element {κ : Type} {dep : κ → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (k : ℤ) (m : ℕ) (l : κ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly Φ (k • weight_of_element p dep)) (-k) m (teichm_ller_lift p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule dep) : MvPolynomial (tree_node_tree_pullback_submodule dep) S) else 0) ∈
    (filter_ideal_mv_poly Φ (k • weight_of_element p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact variable_in_scaled_weight_filter Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section term_bshfey
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem support_sum_lower_bound {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem support_sum_strict_lower_bound {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end term_bshfey

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def eval_witt_polynomial_graded_valuation_witt_vectors (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : valuation_ring_structure p ν (computable_with_exp_bound S fun _ : κ => m + 1)) (i : ν) : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i)

theorem eval_preserves_congruence_graded_valuation_witt_vectors [Fintype ν] [Fintype κ] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, valuation_weight_filtration.coeff_in_filter_scaled Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : valuation_ring_structure p ν (computable_with_exp_bound S fun _ : κ => m + 1)}
    (hΨ : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly Φ ((2 * c : ℤ) • weight_of_element p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-1) m (η i)) (i : ν) :
    valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly Φ ((2 * c : ℤ) • weight_of_element p fun _ : κ => m + 1)) (-c) m (eval_witt_polynomial_graded_valuation_witt_vectors m N η i) ∧
      valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-1) m (eval_witt_polynomial_graded_valuation_witt_vectors m N η i) := by
  rw [eval_witt_polynomial_graded_valuation_witt_vectors, eval₂_eq]
  constructor
  · have hz : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly Φ ((2 * c : ℤ) • weight_of_element p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m (Sum.elim η (teichm_ller_lift p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact witt_vector_single_element Φ (2 * c) m l
    refine valuation_weight_filtration.coeff_in_filter_scaled.growth_bound_finset_sum fun d hd => ?_
    refine ((map_preserves_congruence_graded_valuation_witt_vectors Φ _ (hN i d)).mul (witt_vector_product_bound _ _ hz d)).mono (graded_valuation_monotone hΦ _) ?_
    rw [weight_sum_elim]
    have h2 := (support_sum_lower_bound (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (teichm_ller_lift p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using witt_vector_single_element (trivial_valuation_graded_valuation_witt_vectors S) 1 m l
    refine valuation_weight_filtration.coeff_in_filter_scaled.growth_bound_finset_sum fun d hd => ?_
    refine ((map_preserves_congruence_graded_valuation_witt_vectors (trivial_valuation_graded_valuation_witt_vectors S) _ (zero_congruence_trivial (m := m) ((N i).coeff d))).mul
      (witt_vector_product_bound _ _ hz d)).mono (graded_valuation_monotone trivial_valuation_monotone _) ?_
    rw [weight_sum_elim]
    have h1 := (support_sum_lower_bound (hsupp i d hd)).2
    linarith

theorem eval_difference_congruence [Fintype ν] [Fintype κ] {m : ℕ} {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : valuation_ring_structure p ν (computable_with_exp_bound S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-1) m (η i))
    (eta_bound : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (eval_witt_polynomial_graded_valuation_witt_vectors m N η i - eval_witt_polynomial_graded_valuation_witt_vectors m N η' i) := by
  rw [eval_witt_polynomial_graded_valuation_witt_vectors, eval_witt_polynomial_graded_valuation_witt_vectors, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine valuation_weight_filtration.coeff_in_filter_scaled.growth_bound_finset_sum fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (teichm_ller_lift p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (teichm_ller_lift p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v fatou_component => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp fatou_component)
      · rfl
    rw [he, sub_self, mul_zero]
    exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  · push Not at hA
    have hz : ∀ ζ : valuation_ring_structure p ν (computable_with_exp_bound S fun _ : κ => m + 1),
        (∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (teichm_ller_lift p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using witt_vector_single_element (trivial_valuation_graded_valuation_witt_vectors S) 1 m l
    have h_forall_k_j : ∀ v, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (teichm_ller_lift p _ S) v - Sum.elim η' (teichm_ller_lift p _ S) v) := by
      rintro (l | l)
      · exact (hd l).approx_eq_gamma (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
    refine ((map_preserves_congruence_graded_valuation_witt_vectors (trivial_valuation_graded_valuation_witt_vectors S) _ (zero_congruence_trivial (m := m) ((N i).coeff d))).mul
      (prod_diff_congruence _ _ _ _ (hz η hη) (hz η' eta_bound) h_forall_k_j d)).mono (graded_valuation_monotone trivial_valuation_monotone _) ?_
    rw [weight_sum_elim]
    have h2 := support_sum_strict_lower_bound (hsupp i d hd') hA
    linarith

end iteration

theorem main_result_instance_graded_valuation_witt_vectors : ode_fixed_point_lipschitz := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (eval_witt_polynomial_graded_valuation_witt_vectors m N)^[n + 1] 0 = eval_witt_polynomial_graded_valuation_witt_vectors m N ((eval_witt_polynomial_graded_valuation_witt_vectors m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly Φ ((2 * c : ℤ) • weight_of_element p fun _ : κ => m + 1)) (-c) m
        ((eval_witt_polynomial_graded_valuation_witt_vectors m N)^[r] 0 i) ∧
      valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-1) m
        ((eval_witt_polynomial_graded_valuation_witt_vectors m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨valuation_weight_filtration.coeff_in_filter_scaled.zero_2, valuation_weight_filtration.coeff_in_filter_scaled.zero_2⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact eval_preserves_congruence_graded_valuation_witt_vectors hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (filter_ideal_mv_poly (trivial_valuation_graded_valuation_witt_vectors S) (weight_of_element p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      ((eval_witt_polynomial_graded_valuation_witt_vectors m N)^[r + 1] 0 i - (eval_witt_polynomial_graded_valuation_witt_vectors m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := eval_difference_congruence hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.approx_eq_gamma (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have pm_intertwining_2 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(eval_witt_polynomial_graded_valuation_witt_vectors m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := graded_valuation_membership_iff.1 ((good (t * p ^ m) i).2 j hj)
    rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro J left_kernel_of_one_minus_eps
    rcases trivial_valuation_membership.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ max_fiber_cardinality p 1 J
      rw [normalized_weight_ratio, div_le_div_iff_of_pos_right pm_intertwining_2]
      have h1 : (p : ℤ) ^ j ≤ weight_of_element p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp left_kernel_of_one_minus_eps)
  · intro J
    refine hΦ ?_ (graded_valuation_membership_iff.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, p_power_weight_sum_decomp]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((eval_witt_polynomial_graded_valuation_witt_vectors m N)^[t * p ^ m] 0)
        (teichm_ller_lift p (fun _ : κ => m + 1) S)) (N i) = (eval_witt_polynomial_graded_valuation_witt_vectors m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := graded_valuation_membership_iff.1 ((diff (t * p ^ m) i).rel_neg_x j hj)
    rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro J left_kernel_of_one_minus_eps
    rcases trivial_valuation_membership.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ max_fiber_cardinality p 1 J
      rw [normalized_weight_ratio, le_div_iff₀ pm_intertwining_2]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ weight_of_element p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp left_kernel_of_one_minus_eps)

end bounded_height_framework.V.graded_valuation_witt_vectors
