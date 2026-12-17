import Proofs.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

private def graded_ideal_generator (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  witt_filter_submodule p K (m + 1) w (c * n / p ^ m)

private def weight_function_witt_vector_truncation_divisibility (p m Γ : ℕ) {κ : Type} (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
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

private theorem filtration_data_structure_module_map_teichmuller.mono (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {γ γ' : ℤ} (h : γ' ≤ γ)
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

private theorem witt_vector_valuation_map (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : derivation_in_unit_ball p K (m + 1) w D s) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((sl_condition p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have pm_intertwining_2 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ pm_intertwining_2.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem one_coeffs_in_hom (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  have h := witt_vector_valuation_map (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) sl_condition (by simp) (s := ((1 : ℤ) : WittVector p S)) ((sl_condition p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem witt_bound_sum (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (hSub : phase_map_structure_matrix_quadratic_forms_2) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, filtration_data_structure_module_map_teichmuller p m Γ c K w γ (f i)) : filtration_data_structure_module_map_teichmuller p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (p := p) (m := m) (c := c) (K := K) sl_condition w
  obtain ⟨height_sum_bound_root_of_unity_height, -, -⟩ := hSub p m K S κ (graded_ideal_generator p m c K w) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using witt_filter_zero (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (height_sum_bound_root_of_unity_height _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem witt_bound_product (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (hSub : phase_map_structure_matrix_quadratic_forms_2) {ι : Type} (s : Finset ι)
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

private theorem witt_bound_power (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (hSub : phase_map_structure_matrix_quadratic_forms_2) {γ : ℤ}
    {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)} (ha : filtration_data_structure_module_map_teichmuller p m Γ c K w γ a) (e : ℕ) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (e * γ) (a ^ e) := by
  have h := witt_bound_product (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) sl_condition hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem witt_vector_valuation_base_case (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (a : κ) :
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
private theorem witt_poly_degree_bound_witt_vector_valuation_filtration_3 (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (hSub : phase_map_structure_matrix_quadratic_forms_2) (d : κ →₀ ℕ) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, teichm_ller_lift p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := witt_bound_product (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) sl_condition hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => witt_bound_power sl_condition hSub (witt_vector_valuation_base_case sl_condition i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem witt_poly_sum_bound (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (hSub : phase_map_structure_matrix_quadratic_forms_2) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : valuation_ring_structure p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, derivation_in_unit_ball p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, derivation_in_unit_ball p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    filtration_data_structure_module_map_teichmuller p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (p := p) (m := m) (c := c) (K := K) sl_condition w
  obtain ⟨height_sum_bound_root_of_unity_height, H_product_rule, -⟩ := hSub p m K S ι (graded_ideal_generator p m c K w) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  have hxl : filtration_data_structure_module_map_teichmuller p m Γ c K w (-1) (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) (x l)) := by
    simpa using witt_vector_valuation_map (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') sl_condition (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (height_sum_bound_root_of_unity_height _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine witt_bound_sum sl_condition hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have total_coeff_degree : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have h_deg := witt_vector_valuation_map (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) sl_condition (by push_cast; rfl) ((hg l).2 a)
  refine filtration_data_structure_module_map_teichmuller.mono sl_condition ?_ (H_product_rule _ _ _ _ h_deg (witt_poly_degree_bound_witt_vector_valuation_filtration_3 sl_condition hSub a))
  have h_coeff_eq_13 : (1 : ℤ) ≤ a.degree := by exact_mod_cast total_coeff_degree
  have h_step_infimum : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem weight_pow_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : spanning_communicator_condition fun _ : ι => m + 1) (h : degree_2 p 1 I ≤ k) :
    (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have pm_intertwining_2 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      degree_2 p 1 I * p ^ m := by
    simp only [degree_2, adjugate_times_eval, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h pm_intertwining_2.le

private theorem weight_alternating_lower_bound {p m : ℕ} {ι : Type} (I : spanning_communicator_condition fun _ : ι => m + 1) :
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

private theorem eval_coeff_valuation_bound (sl_condition : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (hSub : phase_map_structure_matrix_quadratic_forms_2) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1))
    (hy : ∀ l, filtration_data_structure_module_map_teichmuller p m Γ c K w (-1) (y l)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k)
    (I : spanning_communicator_condition fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ graded_ideal_generator p m c K w
      (Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_vector_valuation_filtration_3 (p := p) (m := m) (c := c) (K := K) sl_condition w
  obtain ⟨-, -, h_nat_degree_bound_3⟩ := hSub p m K S κ (graded_ideal_generator p m c K w) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  have hm := h_nat_degree_bound_3 ι (fun _ => -1) _ hy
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
    (I : spanning_communicator_condition fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I := by
  simp only [index, weight_function_witt_vector_truncation_divisibility, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem main_result_71 : main_result_part_one_witt_vector_valuation_filtration_3 := by
  intro sl_condition hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have h_witness_99 : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have existence_special_eigenvector := witt_poly_sum_bound (Γ := Γ) (c := (c + k + 2) ^ 4) sl_condition hSub (by omega) h_witness_99 x g hx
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

end bounded_height_framework_2.witt_vector_valuation_filtration
