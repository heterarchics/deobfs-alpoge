module
public import Proofs.witt_vector_evaluation_2
public import Auxiliary.witt_vector_frobenius

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem prime_positive : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
private theorem weight_of_single_finsupp (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    degree_2 p ω (Finsupp.single v k) = k * (ω v.1.1 * dvd_map p v) := by
  simp [degree_2, Finsupp.weight_single]
omit [Fact p.Prime] in
private theorem R_zero_is_unit (ω : ι → ℝ) : degree_2 p ω (0 : spanning_communicator_condition dep) = 0 := by
  simp [degree_2]
omit [Fact p.Prime] in
private theorem weight_function_formula (ω : ι → ℝ) (a : spanning_communicator_condition dep) :
    degree_2 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * dvd_map p v) := by
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
private theorem weighted_degree_additive_in_omega (ω₁ ω₂ : ι → ℝ) (a : spanning_communicator_condition dep) :
    degree_2 p (fun l => ω₁ l + ω₂ l) a = degree_2 p ω₁ a + degree_2 p ω₂ a := by
  simp [weight_function_formula, add_mul, mul_add, Finset.sum_add_distrib]
omit [Fact p.Prime] in
private theorem map_zero_witt_vector_filtration_construction [DecidableEq ι] (l : ι) : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) l = 0 := by
  simp [iterated_power_tower_bounded_height_finiteness]
omit [Fact p.Prime] in
private theorem map_additivity_witt_vector_filtration_construction [DecidableEq ι] (a b : spanning_communicator_condition dep) (l : ι) : iterated_power_tower_bounded_height_finiteness p (a + b) l = iterated_power_tower_bounded_height_finiteness p a l + iterated_power_tower_bounded_height_finiteness p
    b l := by
  simp [iterated_power_tower_bounded_height_finiteness]
omit [Fact p.Prime] in
private theorem finsupp_map_single [DecidableEq ι] (v : tree_node_tree_pullback_submodule dep) (k : ℕ) (l : ι) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  simp [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, smul_ite]
theorem weight_positive_graded_ideal_witt_constructions (v : tree_node_tree_pullback_submodule dep) : 0 < dvd_map p v := by
  exact div_pos (pow_pos prime_positive _) (pow_pos prime_positive _)
theorem weight_coeff_le_one (v : tree_node_tree_pullback_submodule dep) : dvd_map p v ≤ 1 := by
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) v.2)
    (pow_pos prime_positive _).le
theorem total_degree_add (ω : ι → ℝ) (a b : spanning_communicator_condition dep) : degree_2 p ω (a + b) = degree_2 p ω a + degree_2 p ω b := by
  simp [degree_2]
theorem weighted_sum_nonneg_graded_ideal_witt_constructions {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : spanning_communicator_condition dep) : 0 ≤ degree_2 p ω a := by
  rw [weight_function_formula]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (weight_positive_graded_ideal_witt_constructions v).le)
theorem valuation_ring_monotone_in_bound {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : spanning_communicator_condition dep) : degree_2 p ω a ≤ degree_2 p ω' a := by
  simp only [weight_function_formula]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (weight_positive_graded_ideal_witt_constructions v).le) (Nat.cast_nonneg _)
private theorem finsupp_weight_decomp {R : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι] (c : ι → R)
    (a : spanning_communicator_condition dep) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => c v.1.1 * (p : R) ^ v.1.2) a = ∑ l, c l * (iterated_power_tower_bounded_height_finiteness p a l : R) :=
      by
  induction a using Finsupp.induction_linear with
  | zero => simp [map_zero_witt_vector_filtration_construction]
  | add a b ha hb => simp [map_additivity_witt_vector_filtration_construction, ha, hb, mul_add, Finset.sum_add_distrib]
  | single v k => simp [finsupp_map_single, Finsupp.weight_single] <;> ring
theorem weight_one_eval_formula [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : spanning_communicator_condition dep) :
    degree_2 p ω a = ∑ l, ω l * ((iterated_power_tower_bounded_height_finiteness p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  rw [degree_2, show (fun v : tree_node_tree_pullback_submodule dep => ω v.1.1 * dvd_map p v) =
      fun v => ω v.1.1 * p / p ^ dep v.1.1 * (p : ℝ) ^ v.1.2 from funext fun v => by
        rw [dvd_map, pow_succ]; ring, finsupp_weight_decomp (fun l => ω l * p / p ^ dep l)]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem sublevel_set_finite_graded_ideal_witt_constructions_4 [Finite ι] (γ : ℝ) : {a : spanning_communicator_condition dep | degree_2 p 1 a ≤ γ}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈γ / dvd_map p v⌉₊)).subset
    fun a ha => Finsupp.le_def.2 fun v => ?_
  have h : (a v : ℝ) * dvd_map p v ≤ degree_2 p 1 a := by
    simp only [degree_2, Finsupp.weight_eq_sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    exact Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (weight_positive_graded_ideal_witt_constructions u).le)
      (Finset.mem_univ v)
  exact_mod_cast ((le_div_iff₀ (weight_positive_graded_ideal_witt_constructions v)).2 (h.trans ha)).trans (Nat.le_ceil _)
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}

theorem mem_closed_sublevel_iff : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ↔ ∀ a ∈ Q.support, degree_2 p ω a ≤ γ := Iff.rfl
theorem mem_open_sublevel_iff : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ↔ ∀ a ∈ Q.support, degree_2 p ω a < γ := Iff.rfl
theorem mem_closed_superlevel_iff : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ degree_2 p ω a := Iff.rfl
theorem mem_open_superlevel_iff : Q ∈ weight_gt_submodule p dep K ω γ ↔ ∀ a ∈ Q.support, γ < degree_2 p ω a := Iff.rfl
theorem mem_gr_bner_basis_criterion : Q ∈ weight_eq_submodule p dep K ω γ ↔ ∀ a ∈ Q.support, degree_2 p ω a = γ := Iff.rfl
theorem product_support_decomposition_graded_ideal_witt_constructions {a : spanning_communicator_condition dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, e⟩ := Finset.mem_add.1 (support_mul Q R ha)
  exact ⟨b, hb, c, hc, e.symm⟩
theorem mem_set_mul_add_grade (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h' : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ +
    γ') := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions ha
  rw [total_degree_add]; linarith [mem_closed_sublevel_iff.1 h b hb, mem_closed_sublevel_iff.1 h' c hc]
theorem mem_set2_mul_add_grade (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h' : R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω
    (γ + γ') := by
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions ha
  rw [total_degree_add]; linarith [mem_closed_sublevel_iff.1 h b hb, mem_open_sublevel_iff.1 h' c hc]
theorem mem_set3_mul_add_grade (h : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h' : R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ +
    γ') := by
  refine mem_closed_superlevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions ha
  rw [total_degree_add]; linarith [mem_closed_superlevel_iff.1 h b hb, mem_closed_superlevel_iff.1 h' c hc]
theorem mem_set4_mul_add_grade (h : Q ∈ weight_gt_submodule p dep K ω γ) (h' : R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ') : Q * R ∈ weight_gt_submodule p dep K ω
    (γ + γ') := by
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions ha
  rw [total_degree_add]; linarith [mem_open_superlevel_iff.1 h b hb, mem_closed_superlevel_iff.1 h' c hc]
theorem mem_set5_mul_add_grade (h : Q ∈ weight_eq_submodule p dep K ω γ) (h' : R ∈ weight_eq_submodule p dep K ω γ') : Q * R ∈ weight_eq_submodule p dep K ω (γ +
    γ') := by
  refine mem_gr_bner_basis_criterion.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions ha
  rw [total_degree_add]; linarith [mem_gr_bner_basis_criterion.1 h b hb, mem_gr_bner_basis_criterion.1 h' c hc]
omit [Fact p.Prime] in
private theorem valuation_zero_on_support_unit {a : spanning_communicator_condition dep} (ha : a ∈ (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep).support) : degree_2 p ω a
    = 0 := by
  classical
  rw [mem_support_iff, coeff_one] at ha
  split_ifs at ha with h
  exacts [h ▸ R_zero_is_unit ω, absurd rfl ha]
theorem mem_set_mul_pow_grade (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (k : ℕ) : Q ^ k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_closed_sublevel_iff.2 fun a ha => (valuation_zero_on_support_unit ha).le
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mem_set_mul_add_grade ih h
theorem mem_set3_mul_pow_grade (h : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (k : ℕ) : Q ^ k ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_closed_superlevel_iff.2 fun a ha => (valuation_zero_on_support_unit ha).ge
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mem_set3_mul_add_grade ih h
theorem mem_set5_mul_pow_grade (h : Q ∈ weight_eq_submodule p dep K ω γ) (k : ℕ) : Q ^ k ∈ weight_eq_submodule p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_gr_bner_basis_criterion.2 fun a ha => valuation_zero_on_support_unit ha
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mem_set5_mul_add_grade ih h
variable [Fintype ι] [DecidableEq ι]

private theorem valuation_div_le_minus_index {I a : spanning_communicator_condition dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, degree_2 p ω a = degree_2 p ω b - degree_2 p ω I := by
  obtain ⟨b, hb, e⟩ := derivation_support_bound ha
  refine ⟨b, hb, ?_⟩
  simp only [weight_one_eval_formula, e, Pi.add_apply, Nat.cast_add, add_mul, add_div, mul_add,
    Finset.sum_add_distrib]
  ring
private theorem valuation_mul_le_graded_ideal_witt_constructions (hω : ∀ l, 0 ≤ ω l) {y : triplet_structure p ι K} {a : spanning_communicator_condition dep} (ha : a ∈ (transpose_2 dep K y
    Q).support) :
    ∃ b ∈ Q.support, degree_2 p ω a ≤ degree_2 p ω b := by
  obtain ⟨b, hb, h, -⟩ := ahs_support_bound ha
  refine ⟨b, hb, ?_⟩
  simp only [weight_one_eval_formula]
  exact Finset.sum_le_sum fun l _ => by have := h l; gcongr; exact hω l
private theorem valuation_mul_eq {y : triplet_structure p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : spanning_communicator_condition dep}
    (ha : a ∈ (transpose_2 dep K y Q).support) : ∃ b ∈ Q.support, degree_2 p ω a = degree_2 p ω b := by
  obtain ⟨b, hb, -, e⟩ := ahs_support_bound ha
  refine ⟨b, hb, ?_⟩
  simp only [weight_one_eval_formula]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases eq_or_ne (ω l) 0 with h | h
  · simp [h]
  · rw [e l (hy l h)]
theorem mem_set_div_grade (I : spanning_communicator_condition dep) (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ - degree_2 p ω I)
    := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := valuation_div_le_minus_index ha ω
  rw [e]; linarith [mem_closed_sublevel_iff.1 h b hb]
theorem mem_set5_div_grade (I : spanning_communicator_condition dep) (h : Q ∈ weight_eq_submodule p dep K ω γ) : D p K I Q ∈ weight_eq_submodule p dep K ω (γ - degree_2 p ω I)
    := by
  refine mem_gr_bner_basis_criterion.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := valuation_div_le_minus_index ha ω
  rw [e]; linarith [mem_gr_bner_basis_criterion.1 h b hb]
theorem mem_set2_mul_preserves_grade (hω : ∀ l, 0 ≤ ω l) (y : triplet_structure p ι K) (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : transpose_2 dep K y Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p
    dep K ω γ := by
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := valuation_mul_le_graded_ideal_witt_constructions hω ha
  linarith [mem_open_sublevel_iff.1 h b hb]

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_iff_mul_mem {y : triplet_structure p ι K} : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ ↔ transpose_2 dep K y Q ∈ weight_gt_submodule p dep K ω
    γ := Iff.rfl
theorem mem_weighted_ideal_iff_coeff_vanishing {y : triplet_structure p ι K} :
    Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ ↔ ∀ I : spanning_communicator_condition dep, degree_2 p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  simp only [mem_iff_mul_mem, mem_open_superlevel_iff, mem_support_iff, ← ahs_coeff_via_evaluation, ← not_le, ne_eq, not_imp_not]
theorem weighted_ideal_at_zero : comap_submodule_graded_ideal_witt_constructions dep K (0 : triplet_structure p ι K) ω γ = weight_gt_submodule p dep K ω γ := by
  ext; simp [mem_iff_mul_mem, one_zero_id]
theorem weighted_ideal_mul_right (hω : ∀ l, 0 ≤ ω l) {y : triplet_structure p ι K} (h : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    Q * R ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ := by
  rw [mem_iff_mul_mem, map_mul, ← add_zero γ]
  exact mem_set4_mul_add_grade h (mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions hω a)
theorem derivative_weighted_ideal_bound {y : triplet_structure p ι K} (I : spanning_communicator_condition dep) (h : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω γ) :
    D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω (γ - degree_2 p ω I) := by
  rw [mem_iff_mul_mem, ahs_commutes_with_derivation]
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := valuation_div_le_minus_index ha ω
  rw [e]; linarith [mem_open_superlevel_iff.1 (mem_iff_mul_mem.1 h) b hb]
private theorem weighted_ideal_truncation_le {y y' : triplet_structure p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    comap_submodule_graded_ideal_witt_constructions dep K y ω γ ≤ comap_submodule_graded_ideal_witt_constructions dep K y' ω γ := by
  classical
  intro Q hQ
  let d : triplet_structure p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have e : transpose_2 dep K y' = transpose_2 dep K (d + y) := ahs_truncation_invariant fun l => by
    by_cases hl : ω l = 0 <;> simp [d, hl, h]
  rw [mem_iff_mul_mem, e, ahs_additive]
  exact mem_open_superlevel_iff.2 fun a ha => by
    obtain ⟨b, hb, hab⟩ := valuation_mul_eq (fun l hl => if_neg hl) ha
    rw [hab]; exact hQ hb
theorem weighted_ideal_truncation_eq {y y' : triplet_structure p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    comap_submodule_graded_ideal_witt_constructions dep K y ω γ = comap_submodule_graded_ideal_witt_constructions dep K y' ω γ := by
  exact le_antisymm (weighted_ideal_truncation_le h)
    (weighted_ideal_truncation_le fun l hl => (h l hl).symm)
theorem weighted_ideal_decompose_weight {y : triplet_structure p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω (γ + γ')) (h' : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω₂ γ') : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω₁ γ := by
  rw [mem_iff_mul_mem]
  refine mem_open_superlevel_iff.2 fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := valuation_mul_le_graded_ideal_witt_constructions h₂ ha
  linarith [mem_open_superlevel_iff.1 (mem_iff_mul_mem.1 h) a ha, mem_open_sublevel_iff.1 h' b hb, valuation_ring_monotone_in_bound (p := p) hω a,
    weighted_degree_additive_in_omega (p := p) ω₁ ω₂ a]

variable (p) in
def indicator_nonneg_real (n : ℕ) (T : Finset ι) (v : tree_node_tree_pullback_submodule dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep
    v.1.1)) else 0

omit [Fintype ι] in
theorem weight_function_finsupp_weight {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : spanning_communicator_condition dep) :
    (Finsupp.weight (indicator_nonneg_real p n T) a : ℝ) * p = degree_2 p (coefficients_small_mod_p T) a * (p : ℝ) ^ n := by
  simp only [Finsupp.weight_apply, weight_function_formula, Finsupp.sum, Nat.cast_sum, Finset.sum_mul,
    smul_eq_mul, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := (prime_positive (p := p)).ne'
  have e : (p : ℝ) ^ n = p ^ (n - dep v.1.1) * p ^ dep v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (hn _)]
  simp only [indicator_nonneg_real, coefficients_small_mod_p, dvd_map, e]
  split_ifs <;> push_cast <;> field_simp <;> ring
variable (p dep K) in
def graded_ideal_generator (n : ℕ) (T : Finset ι) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => (indicator_nonneg_real p n T v : ℤ)

variable (dep K) in
def weighted_ideal_valuation (n : ℕ) (T : Finset ι) (y : triplet_structure p ι K) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) where
  F x := ((valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).F x).comap (transpose_2 dep K y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+*
    main_hypotheses_bundle_automorphic_transfer_framework_2 K dep).toAddMonoidHom
  one := by simpa using (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_of_ghost_component (l : ι) {j : ℕ} (hj : j < dep l) :
    (teichm_ller_lift p dep K l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) := by
  simp [teichm_ller_lift, hj]; rfl
omit [Fact p.Prime] [Fintype ι] in
private theorem weight_function_at_monomial (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (indicator_nonneg_real p n T (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p :
      ℤ) ^ j := by
  simp only [indicator_nonneg_real]
  split_ifs <;> push_cast [pow_add] <;> ring
theorem valuation_on_basis_polynomial {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (teichm_ller_lift p dep K l) :=
      by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_of_ghost_component l hj, ← weight_function_at_monomial n T l hj]; exact valuation_weight_filtration.monomial_in_finite_support_set _ _
  · simp [teichm_ller_lift, hj]
omit [Fintype ι] [DecidableEq ι] in
private theorem eval_of_residual_coefficient (y : triplet_structure p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    transpose_2 dep K y ((teichm_ller_lift p dep K l - triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule
      dep) := by
  have h1 : WittVector.truncate (dep l) (WittVector.map (transpose_2 dep K y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)
      (teichm_ller_lift p dep K l)) = WittVector.truncate (dep l)
        ((triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y + teichm_ller_lift p dep K : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) l) :=
    truncate_map_ev _ l
  have hc (c : K) : transpose_2 dep K y (C c) = C c := (transpose_2 dep K y).commutes c
  have h2 : WittVector.map (transpose_2 dep K y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y l) =
      triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y l := by
    ext; simp [triplet_structure.map, hc]
  have h3 : WittVector.truncate (dep l) (WittVector.map (transpose_2 dep K y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)
      (teichm_ller_lift p dep K l - triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y l)) =
        WittVector.truncate (dep l) (teichm_ller_lift p dep K l) := by
    rw [map_sub, map_sub, h1, h2, Pi.add_apply, map_add, add_sub_cancel_left]
  have h4 := congrArg (fun w => w.coeff ⟨j, hj⟩) h3
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, coeff_of_ghost_component l hj] at h4
  exact h4
theorem valuation_on_residual_polynomial {n : ℕ} (T : Finset ι) (y : triplet_structure p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (teichm_ller_lift p dep K l - triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y l) := by
  intro j hj
  refine AddSubgroup.mem_comap.2 ?_
  show transpose_2 dep K y _ ∈ _
  rw [eval_of_residual_coefficient y l (hj.trans_lt hm)]
  refine valuation_weight_filtration.weight_filtration_mem_iff.2 fun a ha => ?_
  rw [valuation_weight_filtration.weighted_grading_homomorphism.variable_polynomial_support_is_single ha]
  refine (valuation_weight_filtration.weighted_grading_homomorphism.weight_single_eq _ _).trans_le ?_
  simp only [weight_function_at_monomial]
  split_ifs <;> simp
theorem evaluation_in_valuation_filtration {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : triplet_structure p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (iterated_power_tower_bounded_height_finiteness p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  exact valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le Φ hm hK (fun v : tree_node_tree_pullback_submodule dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q
    (fun v _ => hz _ _ v.2) fun a ha => (finsupp_weight_decomp g a).trans_le (hQ a ha)
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem finite_module_annihilator_applied (N : ℝ) : Module.Finite K (forall_D_t_T_o_m_x_R p dep K N) := by
  have h : {a : spanning_communicator_condition dep | degree_2 p 1 a < N}.Finite := (sublevel_set_finite_graded_ideal_witt_constructions_4 (p := p) N).subset
    (Set.setOf_subset_setOf.2 fun _ h => h.le)
  have := h.to_subtype
  change Module.Finite K (restrictSupport K {a : spanning_communicator_condition dep | degree_2 p 1 a < N})
  exact Module.Finite.of_basis (basisRestrictSupport K _)
instance (N : ℝ) : Module.Finite K (forall_D_t_T_o_m_x_R p dep K N) := finite_module_annihilator_applied N

variable (p dep K) in
def coannihilator_map_to_series (N : ℝ) (b : Submodule K (filtration_dual p dep K N)) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :=
  b.dualCoannihilator.map (forall_D_t_T_o_m_x_R p dep K N).subtype

theorem annihilator_of_image_eq_meet (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) : coannihilator_map_to_series p dep K N (dual_annihilator_of_submodule p dep K N M) = M ⊓ forall_D_t_T_o_m_x_R p dep K N
    := by
  rw [coannihilator_map_to_series, dual_annihilator_of_submodule, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype,
    inf_comm]
theorem annihilator_sup_eq_meet (a b : Submodule K (filtration_dual p dep K N)) : coannihilator_map_to_series p dep K N (a ⊔ b) = coannihilator_map_to_series p dep K N a ⊓ coannihilator_map_to_series
    p dep K N b := by
  rw [coannihilator_map_to_series, Submodule.dualCoannihilator_sup_eq,
    Submodule.map_inf _ (Submodule.injective_subtype _)]
  rfl
private theorem dual_coannihilator_meet_eq_sup {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  conv_lhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := a),
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b)]
  rw [← Submodule.dualAnnihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
theorem annihilator_meet_eq_sup (a b : Submodule K (filtration_dual p dep K N)) : coannihilator_map_to_series p dep K N (a ⊓ b) = coannihilator_map_to_series p dep K N a ⊔ coannihilator_map_to_series
    p dep K N b := by
  rw [coannihilator_map_to_series, dual_coannihilator_meet_eq_sup, Submodule.map_sup]
  rfl
theorem annihilator_antitone {a b : Submodule K (filtration_dual p dep K N)} : a ≤ b ↔ coannihilator_map_to_series p dep K N b ≤ coannihilator_map_to_series p dep K N a
    := by
  rw [coannihilator_map_to_series, coannihilator_map_to_series, Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _)]
  exact ⟨Submodule.dualCoannihilator_anti, fun h => by
    simpa [Subspace.dualCoannihilator_dualAnnihilator_eq] using Submodule.dualAnnihilator_anti h⟩
private theorem finite_annihilator_submodule_applied (b : Submodule K (filtration_dual p dep K N)) : Module.Finite K (coannihilator_map_to_series p dep K N b) :=
    by
  exact Module.Finite.map _ _
private theorem finrank_annihilator_complement (b : Submodule K (filtration_dual p dep K N)) :
    Module.finrank K b + Module.finrank K (coannihilator_map_to_series p dep K N b) = Module.finrank K (forall_D_t_T_o_m_x_R p dep K N) := by
  rw [coannihilator_map_to_series, Submodule.finrank_map_subtype_eq,
    Subspace.finrank_add_finrank_dualCoannihilator_eq]
theorem finrank_bound_disjoint_annihilator {a b : Submodule K (filtration_dual p dep K N)} {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} (hb : M ≤
    coannihilator_map_to_series p dep K N b)
    (ha : Disjoint M (coannihilator_map_to_series p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finite_annihilator_submodule_applied a
  have := finite_annihilator_submodule_applied b
  have := Submodule.finiteDimensional_of_le hb
  have h1 := finrank_annihilator_complement b
  have h2 := finrank_annihilator_complement (a ⊔ b)
  rw [annihilator_sup_eq_meet] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq M (coannihilator_map_to_series p dep K N a ⊓ coannihilator_map_to_series p dep K N b)
  have h4 := Submodule.finrank_mono (sup_le hb (inf_le_right : coannihilator_map_to_series p dep K N a ⊓ _ ≤ _))
  rw [(ha.mono_right inf_le_left).eq_bot, finrank_bot] at h3
  omega
private theorem membership_iff_weight_finite_condition [DecidableEq ι] (γ : ℝ) : ∃ (w : tree_node_tree_pullback_submodule dep → ℕ) (s : ℕ),
    ∀ Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep, Q ∈ weight_gt_submodule p dep K 1 γ ↔ valuation_weight_filtration.mv_polynomial_weight_lower_bound w s Q := by
  have := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := Finite.bddAbove_range dep
  refine ⟨indicator_nonneg_real p M Finset.univ, (⌊γ * p ^ M / p⌋ + 1).toNat,
    fun Q => forall₂_congr fun a _ => ?_⟩
  have h := weight_function_finsupp_weight (p := p) (fun l => hM ⟨l, rfl⟩) Finset.univ a
  rw [show coefficients_small_mod_p (Finset.univ : Finset ι) = 1 from
    funext fun l => if_pos (Finset.mem_univ l)] at h
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ prime_positive,
    h]
  exact (mul_lt_mul_iff_left₀ (pow_pos prime_positive M)).symm
theorem divisibility_membership_transfer_nonvanishing [DecidableEq ι] {y : triplet_structure p ι K} {F Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y 1 γ) : Q ∈ comap_submodule_graded_ideal_witt_constructions dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := membership_iff_weight_finite_condition (p := p) (K := K) (dep := dep) γ
  rw [mem_iff_mul_mem, hw] at h ⊢
  rw [map_mul] at h
  refine valuation_weight_filtration.mv_polynomial_weight_lower_bound.approx_le_of_scaled h ?_
  rw [constantCoeff_eq, ahs_coeff_via_evaluation, D_zero]
  exact hF
end field

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
