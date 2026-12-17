import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_inverse_bound
import Proofs.iterated_map_product_bound
import Proofs.witt_vector_poly_map
import Proofs.coeffs_in_subgroup_poly
import Proofs.witt_filtration_condition
import Proofs.witt_vector_ideal_weight
import Proofs.witt_valuation_submodule
import Proofs.growth_submodule_polynomial
import Proofs.valuation_filtration_monotone
import Proofs.witt_vector_truncation
import Proofs.witt_vector_truncation_valuation

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

private def graded_ideal_generator (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  witt_vector_weight_submodule p K (m + 1) w (c * n / p ^ m)

private def weight_function_witt_vector_truncation_divisibility (p m Γ : ℕ) {κ : Type} (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (graded_ideal_generator p m c K w) ∧ (1 : S) ∈ graded_ideal_generator p m c K w 0 ∧
      ∀ a b, graded_ideal_generator p m c K w a * graded_ideal_generator p m c K w b ≤ graded_ideal_generator p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := sl_condition p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [graded_ideal_generator] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [graded_ideal_generator, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def filtration_data_structure_module_map_teichmuller (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    graded_ideal_generator p m c K w (Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem filtration_data_structure_module_map_teichmuller.mono (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)} (ha : filtration_data_structure_module_map_teichmuller p m Γ c K w γ a) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w γ' a := by
  intro j hj I
  refine (witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 sl_condition w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem witt_filter_zero (γ : ℤ) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w γ (0 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem witt_vector_valuation_map (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w D s) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((sl_condition p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ pm_intertwining.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem one_coeffs_in_hom (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  have h := witt_vector_valuation_map (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) sl_condition (by simp) (s := ((1 : ℤ) : WittVector p S)) ((sl_condition p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem witt_bound_sum (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, filtration_data_structure_module_map_teichmuller p m Γ c K w γ (f i)) : filtration_data_structure_module_map_teichmuller p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (p := p) (m := m) (c := c) (K := K) sl_condition w
  obtain ⟨bound_add_diophantine_approximation_bounds_7, -, -⟩ := hSub p m K S κ (graded_ideal_generator p m c K w) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using witt_filter_zero (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (bound_add_diophantine_approximation_bounds_7 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem witt_bound_product (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, filtration_data_structure_module_map_teichmuller p m Γ c K w (γ i) (f i)) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (p := p) (m := m) (c := c) (K := K) sl_condition w
  obtain ⟨-, H_product_rule, -⟩ := hSub p m K S κ (graded_ideal_generator p m c K w) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using one_coeffs_in_hom (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) sl_condition
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact H_product_rule _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem witt_bound_power (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {γ : ℤ}
    {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)} (ha : filtration_data_structure_module_map_teichmuller p m Γ c K w γ a) (e : ℕ) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (e * γ) (a ^ e) := by
  have h := witt_bound_product (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) sl_condition hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem witt_vector_valuation_base_case (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (a : κ) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (Γ : ℤ) (teichm_ller_lift p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : tree_node_tree_pullback_submodule fun _ : κ => m + 1,
        Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) (Finsupp.single v 1) = weight_function_witt_vector_truncation_divisibility p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [weight_function_witt_vector_truncation_divisibility, sub_self]
    simpa [graded_ideal_generator] using (sl_condition p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem witt_poly_degree_bound_witt_vector_valuation_filtration_3 (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) (d : κ →₀ ℕ) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, teichm_ller_lift p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := witt_bound_product (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) sl_condition hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => witt_bound_power sl_condition hSub (witt_vector_valuation_base_case sl_condition i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem witt_poly_sum_bound (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : tree_lift_data p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (p := p) (m := m) (c := c) (K := K) sl_condition w
  obtain ⟨bound_add_diophantine_approximation_bounds_7, H_product_rule, -⟩ := hSub p m K S ι (graded_ideal_generator p m c K w) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  have hxl : filtration_data_structure_module_map_teichmuller p m Γ c K w (-1) (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) (x l)) := by
    simpa using witt_vector_valuation_map (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') sl_condition (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (bound_add_diophantine_approximation_bounds_7 _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine witt_bound_sum sl_condition hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have total_coeff_degree : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have h_deg := witt_vector_valuation_map (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) sl_condition (by push_cast; rfl) ((hg l).2 a)
  refine filtration_data_structure_module_map_teichmuller.mono sl_condition ?_ (H_product_rule _ _ _ _ h_deg (witt_poly_degree_bound_witt_vector_valuation_filtration_3 sl_condition hSub a))
  have h_coeff_eq_4 : (1 : ℤ) ≤ a.degree := by exact_mod_cast total_coeff_degree
  have h_step_infimum : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem weight_pow_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : grid_index_type fun _ : ι => m + 1) (h : degree_2 p 1 I ≤ k) :
    (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      degree_2 p 1 I * p ^ m := by
    simp only [degree_2, monomial_weight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h pm_intertwining.le

private theorem weight_alternating_lower_bound {p m : ℕ} {ι : Type} (I : grid_index_type fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem eval_coeff_valuation_bound (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : tree_lift_data p ι (computable_with_exp_bound S fun _ : κ => m + 1))
    (hy : ∀ l, filtration_data_structure_module_map_teichmuller p m Γ c K w (-1) (y l)) (Q : witt_mv_polynomial K (m + 1) ι) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k)
    (I : grid_index_type fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ graded_ideal_generator p m c K w
      (Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (p := p) (m := m) (c := c) (K := K) sl_condition w
  obtain ⟨-, -, h_nat_degree_bound⟩ := hSub p m K S κ (graded_ideal_generator p m c K w) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  have hm := h_nat_degree_bound ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have total_coeff_degree : degree_2 p 1 I' ≤ k := hQ hI'
  have hw := weight_pow_bound I' total_coeff_degree
  have hw' : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := weight_alternating_lower_bound (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem index_equals_weight_witt_vector_valuation_filtration_3_3 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : grid_index_type fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I := by
  simp only [index, weight_function_witt_vector_truncation_divisibility, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem main_result_17 : main_result_part_one_witt_vector_valuation_filtration_3 := by
  intro sl_condition hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have h_witness_31 : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have existence_special_eigenvector := witt_poly_sum_bound (Γ := Γ) (c := (c + k + 2) ^ 4) sl_condition hSub (by omega) h_witness_31 x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := eval_coeff_valuation_bound sl_condition hSub _ existence_special_eigenvector Q hQ I'
  unfold graded_ideal_generator at hmem
  refine (sl_condition p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← index_equals_weight_witt_vector_valuation_filtration_3_3 (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_partial_choice : (((Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have h_cast_le : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (h_partial_choice.trans (mul_le_mul_of_nonneg_right h_cast_le hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem main_theorem_from_auxiliary_properties : main_theorem_implication_chain_witt_vector_valuation_filtration_3 := fun span sub _ inverse =>
  five_hypotheses_implication_chain_witt_vector_valuation_filtration_3 (main_theorem_witt_vector_valuation_filtration_3_4 span inverse) (witt_vector_polynomial_main span sub)
    (witt_filtration_main_implication witt_vector_module_main_implication coefficient_membership_from_multiplicity_holds
        main_implication_2_instance
      main_implication_three_result span sub)
    (main_result_combined_witt_vector_valuation_filtration_3_3 span (main_result_17 span sub)
        (witt_vector_divisibility_main_witt_vector_valuation_filtration_3_3 span sub)
      (main_result_part_three_holds span sub))
    witt_vector_vanishing_under_unit_condition

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma witt_vector_norm_subadditivity (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (a b : ℝ) :
    witt_vector_weight_submodule p K n x a * witt_vector_weight_submodule p K n x b ≤ witt_vector_weight_submodule p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma valuation_module_product (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * witt_vector_weight_submodule p K n x a) (hz : z ∈ witt_vector_weight_submodule p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * witt_vector_weight_submodule p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((witt_vector_norm_subadditivity hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma power_sum_bound_by_ten {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem opaque_implication_chain_witt_vector_valuation_filtration_3 : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → matrix_factorization_existence_witt_vector_valuation_filtration_3_3 → coefficients_in_submodule_product →
    coefficient_bound_induction_step → generalized_coefficient_divisibility := by
  intro hS h_symplectic_invariance hBe h_is_open_t p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk
      hQ h_mem_t hδ
    ht hx boolean_component_weight hu hxs unique_derivation_implies_homogeneous_irreducibility h_last_component_2 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have h_set_eq_singleton : hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, h_mem_t, hδ, ht, hx, boolean_component_weight, hu, hxs, unique_derivation_implies_homogeneous_irreducibility⟩
  obtain ⟨M, hsum, hidx, hw, h_det_norm_lower_bound⟩ := h_symplectic_invariance p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w
      h_set_eq_singleton hu₁
  have ideal_restriction_norm_bound := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_set_eq_singleton hu₁ h_last_component_2
  have h_g_d_c := h_is_open_t p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_set_eq_singleton hu₁ ideal_restriction_norm_bound
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h_cast_left : N + δ ≤ k + 1 := by omega
  have h_ball_bound : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have h_span_bound : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_sum_bound_by_ten (by omega) (by norm_num) (by norm_num)
  have pow_sum_bound : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_sum_bound_by_ten (by omega) (by norm_num) (by norm_num)
  have h_witness_29 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    power_sum_bound_by_ten (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases left_kernel_of_one_minus_eps : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := ideal_restriction_norm_bound J left_kernel_of_one_minus_eps
    have h2 := hw J I (N + δ) h_cast_left
    rw [mul_left_comm]
    exact valuation_module_product hS h1 h2 (by exact_mod_cast h_span_bound)
  · push_neg at left_kernel_of_one_minus_eps
    have h1 := h_g_d_c J (lt_of_le_of_lt hJI hI)
    have h2 := h_det_norm_lower_bound J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (evaluated_lifted_polynomial p m Q x u₁ e δ
            ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (valuation_module_product hS ha h2 (by exact_mod_cast h_witness_29))
      (valuation_module_product hS hb h3 (by exact_mod_cast pow_sum_bound))

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace prime_decomposition_bound

lemma prime_not_divides_small_abs {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma existence_of_decomposition_with_bound (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : monomial_kind ι) (D W : ℕ)
    (P₀ : Prop)
    (hL : κ.bounded_error_term W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.monomial_kind_degree D W ∧ has_int_sieve_bilinear_intersection_axioms_3 p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩,
        Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [monomial_kind.monomial_kind_degree, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [monomial_kind.monomial_kind_degree, h]
    · exact prime_not_divides_small_abs (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [monomial_kind.monomial_kind_degree, h]

end prime_decomposition_bound

open prime_decomposition_bound in
theorem implication_chain_a_transformed_coefficient : prime_decomposition_bound := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ
      hk h_last_component_2 hI
  obtain ⟨hxu, -, differentiability_of_specific_matrix_map⟩ := hC.structure_property_gamma.2 f
  obtain ⟨hy0, -, -, -⟩ := differentiability_of_specific_matrix_map j
  have hsize := hC.size
  have h_d_in_adjoin := hC.degree_lt
  have h_n_component := hC.lattice_invariant_bounds.2.2.2.1 f
  obtain ⟨N, δ, h_power_bound, h_index_eq, hδ, hN⟩ := existence_of_decomposition_with_bound p (P.shape f) D W _ h_n_component
      (by have := hC.g_lt_p; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W :=
          Finset.sum_le_sum fun l _ => h_n_component.1 l
      _ = (s + r) * W := by simp
  have h_det_norm_eq : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_n_le_d : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_poly_ineq : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [h_poly_ineq] at hk
  have hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, level_weight p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.finite_field_main_approximation.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have h_mem_t := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.finite_field_main_approximation.2.2.2 _ _ N h_index_eq)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have eventually_near_zero : ∀ l a, z.u (P.shape f).real * P.pair_adjoin_ratios z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f
          (none, a)) := by
    intro l a
    simp only [elimination_data_witt_vector_valuation_filtration_3.pair_adjoin_ratios]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have h_ball_bound := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x
      (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.pair_adjoin_ratios z j f) w 𝔅 I hΓ
        (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ h_mem_t hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) eventually_near_zero hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) h_last_component_2 hI
  rw [h_power_bound] at h_ball_bound
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) h_ball_bound
  have hsub := (hL p K (m + 1) _ S (P.indicator_map z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f))
        (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.indicator_map z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end bounded_height_framework.witt_vector_valuation_filtration

end
