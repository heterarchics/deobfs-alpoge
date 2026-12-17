module
public import Proofs.local_galois_implications

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.witt_filtration_predicates
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

section y_bound_implies_integral
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem graded_algebra_pow (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ witt_filter_submodule p K n x d) (e : ℕ) :
    s ^ e ∈ witt_filter_submodule p K n x (e * d) := by
  induction e with
  | zero => simpa using (sl_condition p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (sl_condition p K n η S x).2.2.1 _ _ _ _ ih h

theorem mem_filtration_prod (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ witt_filter_submodule p K n x (d v)) : ∏ v ∈ s, f v ∈ witt_filter_submodule p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (sl_condition p K n η S x).2.1
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact (sl_condition p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem mem_filtration_monotone (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ witt_filter_submodule p K n x d)
    (hd : d ≤ d') : s ∈ witt_filter_submodule p K n x d' := (sl_condition p K n η S x).1 hd h

theorem predicate_monotone_real_bound (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c a) (hc : c ≤ c') : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c' a := fun j hj =>
  mem_filtration_monotone sl_condition (h j hj) (by gcongr)

theorem predicate_holds_at_zero_witt_vector_predicate_closure (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S) (c : ℕ) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c 0 :=
  predicate_monotone_real_bound sl_condition (by simpa using (sl_condition p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem predicate_closed_under_finset_sum (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (f v)) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_at_zero_witt_vector_predicate_closure sl_condition x c
  | insert v s boolean_component_weight ih =>
    rw [Finset.sum_insert boolean_component_weight]
    exact ((sl_condition p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem predicate_power_bound (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c a) (e : ℕ) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (sl_condition p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (sl_condition p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem witt_poly_eval_bound (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c₁ θ) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine predicate_closed_under_finset_sum sl_condition x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact predicate_monotone_real_bound sl_condition ((sl_condition p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (predicate_power_bound sl_condition x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem pred_teichmuller_coeff {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c a) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end y_bound_implies_integral


section product_ideal_of_degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem ev_monomial_formula (F : tree_truncation_data p ι S) (m : grid_index_type dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem weight_function_formula (ω : ι → ℝ) (m : grid_index_type dep) :
    degree_2 p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * eqn_to_divisor p v) := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end product_ideal_of_degree

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem main_filtration_estimate (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (submatrix_inv_mul_eq_id : teichmuller_unit_filtration) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (boolean_component_weight : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (morphism_evaluation_at_points : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : computable_with_exp_bound K fun _ : η ⊕ ζ => n) (k infinite_place_coefficient_data : ℕ) (hk : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (hκ : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (Sum.elim 0 1) infinite_place_coefficient_data) :
    v ^ (c * infinite_place_coefficient_data * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ witt_filter_submodule p K n x (k + 2 * (c * infinite_place_coefficient_data) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [ev_monomial_formula, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      witt_filter_submodule p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * eqn_to_divisor p w) := by
    refine mem_filtration_prod sl_condition _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact graded_algebra_pow sl_condition (by simpa [eqn_to_divisor] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      witt_filter_submodule p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * eqn_to_divisor p w)) := by
    refine mem_filtration_prod sl_condition _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact graded_algebra_pow sl_condition (by simpa [eqn_to_divisor, mul_div_assoc] using morphism_evaluation_at_points i l hl) _
  have hsum := mem_closed_sublevel_iff.1 hk m hm
  have h_sublevel := mem_closed_sublevel_iff.1 hκ m hm
  rw [weight_function_formula, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [weight_function_formula, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at h_sublevel
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * eqn_to_divisor p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * eqn_to_divisor p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * eqn_to_divisor p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at h_sublevel
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * eqn_to_divisor p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (weight_positive_graded_ideal_witt_constructions w).le
  have hR' := submatrix_inv_mul_eq_id p K n ι S x v u 1 (c * infinite_place_coefficient_data) hn hvu (by simpa using boolean_component_weight) _ (mem_filtration_monotone sl_condition hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (sl_condition p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine mem_filtration_monotone sl_condition (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def combine_witt_vectors (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem weight_pn_formula (hn : 0 < n) {ι : Type} (w : tree_node_tree_pullback_submodule fun _ : ι => n) : eqn_to_divisor p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [eqn_to_divisor, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem main_sum_filtration_bound (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (h_equivariant_perm : witt_vector_membership_condition) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ witt_filter_submodule p K n r (1 / (p : ℝ) ^ (n - 1)))
    (pred_trace : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ witt_filter_submodule p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : computable_with_exp_bound K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (combine_witt_vectors r t) Q a ∈ witt_filter_submodule p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have dual_alg_hom : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let algebraic_dependence_decomposition : ℕ → Submodule K Ω := fun d => witt_filter_submodule p K n r (d / (p : ℝ) ^ (n - 1))
  have b_le_approximation : Monotone algebraic_dependence_decomposition := fun a b h => (sl_condition p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ algebraic_dependence_decomposition 0 := by simpa [algebraic_dependence_decomposition] using (sl_condition p K n η' Ω r).2.1
  have h_class_mul_le : ∀ a b, algebraic_dependence_decomposition a * algebraic_dependence_decomposition b ≤ algebraic_dependence_decomposition (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [algebraic_dependence_decomposition, add_div] using (sl_condition p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have total_coeff_degree := mem_closed_sublevel_iff.1 hQ m hm
  simp_rw [ev_monomial_formula, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((combine_witt_vectors r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [combine_witt_vectors, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set antisymmetric_bilinear_form := m.support.filter fun w => w.1.1.isLeft
  set norm_at_infty := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (tree_node_tree_pullback_submodule fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ norm_at_infty with g w = j, m w
  let index_degree : ℕ := ∑ w ∈ antisymmetric_bilinear_form, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ antisymmetric_bilinear_form, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ norm_at_infty, m w := Finset.sum_fiberwise norm_at_infty g _
  have h_deriv_degree_le : ((index_degree + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) total_coeff_degree
    rw [weight_function_formula, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [index_degree, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, weight_pn_formula hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, weight_pn_formula hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have transition_bound : index_degree + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ dual_alg_hom).1 h_deriv_degree_le
    rw [hN]; exact_mod_cast (by linarith : ((index_degree + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ algebraic_dependence_decomposition index_degree := by
    have := mem_filtration_prod (K := K) (n := n) sl_condition (x := r) antisymmetric_bilinear_form
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * eqn_to_divisor p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (sl_condition p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact graded_algebra_pow sl_condition h _
      · cases (Finset.mem_filter.1 hw).2
    refine mem_filtration_monotone sl_condition this (le_of_eq ?_)
    simp only [index_degree, weight_pn_formula hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := h_equivariant_perm K Ω algebraic_dependence_decomposition J A (fun j a => e a * t j a) b_le_approximation hB1 h_class_mul_le
    (fun j k => by simpa [algebraic_dependence_decomposition] using hchar j k) (fun μ hμ => by simpa [algebraic_dependence_decomposition] using pred_trace μ hμ) B index_degree μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (combine_witt_vectors r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ antisymmetric_bilinear_form, ((combine_witt_vectors r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [combine_witt_vectors, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ norm_at_infty, ((combine_witt_vectors r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise norm_at_infty g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, exists_lift_with_decomposition⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := exists_lift_with_decomposition
        simp [combine_witt_vectors]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine mem_filtration_monotone sl_condition key ?_
  rw [div_le_iff₀ dual_alg_hom]
  have h1 : ((index_degree : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) transition_bound
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section chain_indicator
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def witt_vector_curry (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem proj_apply_witt_vector (w : A → WittVector p Ω) (a : A) : proj a (witt_vector_curry w) = w a := by
  ext j; simp [proj, witt_vector_curry, WittVector.map_coeff]

theorem proj_comp_const_is_id (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem proj_teichmuller_commutes (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem coeff_proj_eq (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem proj_injective {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [coeff_proj_eq, coeff_proj_eq, h]

theorem proj_eval_commutes_witt_vector_valuation_filtration_2 (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, proj_comp_const_is_id, Polynomial.map_id]

theorem ev_proj_commutes {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : tree_truncation_data p ι (A → Ω)) (Q : computable_with_exp_bound K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, coeff_proj_eq]
  exact DFunLike.congr_fun this Q

end chain_indicator

theorem witt_vector_pow_coeff_zero_witt_filtration_predicates {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem coeff_zero_bound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 w) :
    w.coeff 0 ∈ witt_filter_submodule p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem p_pow_cancel_real {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem lagrange_interp_nat_degree_bound_witt_filtration_predicates {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem prod_linear_factor_nat_degree_bound {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end bounded_height_framework.height_bound_implications.Loc.witt_filtration_predicates

namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization bounded_height_framework.height_bound_implications.Loc.witt_filtration_predicates

theorem loc_instance_local_embedding_approximation : witt_filtration_predicates := by
  intro sl_condition leading_coeff_in_ideal submatrix_inv_mul_eq_id h_discriminant_2 h_equivariant_perm δ n
  obtain ⟨c₁, hc₁⟩ := leading_coeff_in_ideal δ 2 n
  obtain ⟨c₂, hc₂⟩ := leading_coeff_in_ideal 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ infinite_place_coefficient_data k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE intro_hypothesis hvp h_bound_57 h_intro_var_34 hypothesis_3 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set vp_coeff_zero := T.vp.coeff 0 with h_coeff_zero_ne
  set k₂ := degree_formula_local_embedding_approximation (c₂ + 1) infinite_place_coefficient_data k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.rational_units_to_U_map a] (Sum.elim (T.y · a) fun v => ![T.coefficient_true_branch v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := combine_witt_vectors r t
  let u : A → Ω := fun _ => vp_coeff_zero⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (x l) := (sl_condition p K n _ _ x).2.2.2.1
  have hx' : ∀ o, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' 1 (x' o) := (sl_condition p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c a → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c' b →
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (c + c' : ℕ) (a * b) := (sl_condition p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have poly_comb_height_bound : ∀ j, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * vp_coeff_zero⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (poly_comb_height_bound j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => witt_vector_curry fun a => T.coefficient_true_branch i (T.s i a)
  have h_proj_coefficient : ∀ i a, proj a (Θ i) = T.coefficient_true_branch i (T.s i a) := fun i a => proj_apply_witt_vector _ a
  have homogeneous_poly_deriv_at_zero : ∀ i τ, (derivative (∏ σ, (X - C (T.coefficient_true_branch i σ)))).eval (T.coefficient_true_branch i τ) = T.g' i τ := fun i τ => by
    have := h_discriminant_2 _ _ (T.coefficient_true_branch i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, local_data_structure_local_embedding_approximation_3.g', ← this]
    simp
  have hΘ : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.coefficient_true_branch i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * vp_coeff_zero⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((prod_linear_factor_nat_degree_bound _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact predicate_monotone_real_bound sl_condition (hconst l) (by norm_num)
    · refine proj_injective fun a => ?_
      rw [proj_eval_commutes_witt_vector_valuation_filtration_2, map_zero, h_proj_coefficient, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (intro_hypothesis.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_proj_eq, derivative_map, proj_eval_commutes_witt_vector_valuation_filtration_2, h_proj_coefficient, homogeneous_poly_deriv_at_zero]
      show (T.ia i a).coeff 0 * vp_coeff_zero⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact predicate_monotone_real_bound sl_condition (poly_comb_height_bound (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let witt_component : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.lagrange_basis_polynomial_lagrange_interp_polynomials i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (witt_component i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (witt_component i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => witt_vector_curry fun a => T.z i (T.s i a)
  have prime_int_p : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => proj_apply_witt_vector _ a
  have h_proj_eq : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_commutes_witt_vector_valuation_filtration_2, h_proj_coefficient]; exact h_discriminant_2 _ _ (T.coefficient_true_branch i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_commutes_witt_vector_valuation_filtration_2, h_proj_coefficient]; exact h_discriminant_2 _ _ (T.coefficient_true_branch i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    witt_poly_eval_bound sl_condition x' _ (natDegree_map_le.trans ((lagrange_interp_nat_degree_bound_witt_filtration_predicates _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    witt_poly_eval_bound sl_condition x' _ (natDegree_map_le.trans ((lagrange_interp_nat_degree_bound_witt_filtration_predicates _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have morphism_evaluation_at_points : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = vp_coeff_zero := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (intro_hypothesis.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * vp_coeff_zero⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact predicate_monotone_real_bound sl_condition (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact predicate_monotone_real_bound sl_condition (((sl_condition p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact predicate_monotone_real_bound sl_condition (predicate_holds_at_zero_witt_vector_predicate_closure sl_condition x' 0) (by push_cast; positivity)
    · refine proj_injective fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_proj_eq, hpL, prime_int_p]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_proj_eq, h_proj_eq, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * vp_coeff_zero⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * vp_coeff_zero⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_proj_eq (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * vp_coeff_zero⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * vp_coeff_zero⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * vp_coeff_zero⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact predicate_monotone_real_bound sl_condition (hmul' _ _ _ _ (hinv _) (pred_teichmuller_coeff (hL i))) (by push_cast; linarith)
    · exact predicate_monotone_real_bound sl_condition (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have boolean_component_weight : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (WittVector.teichmuller p fun _ : A => vp_coeff_zero) := hx (.inr (.inl 1))
  have h_eval_lift_zero := main_filtration_estimate sl_condition submatrix_inv_mul_eq_id hn x (fun _ => vp_coeff_zero) u (funext fun _ => mul_inv_cancel₀ hvp) boolean_component_weight Y (fun j => hx _)
    Z c₂ morphism_evaluation_at_points R k infinite_place_coefficient_data h_intro_var_34 hypothesis_3
  have q_le_u := graded_algebra_pow sl_condition (coeff_zero_bound hn (hx (.inr (.inl 2)))) q
  have h_mul_self_sqrt := graded_algebra_pow sl_condition (coeff_zero_bound hn boolean_component_weight) (infinite_place_coefficient_data * q)
  rw [p_pow_cancel_real] at q_le_u
  rw [Nat.cast_mul, mul_assoc, p_pow_cancel_real, mul_one] at h_mul_self_sqrt
  have hW := (sl_condition p K n _ _ x).2.2.1 _ _ _ _ ((sl_condition p K n _ _ x).2.2.1 _ _ _ _ q_le_u h_mul_self_sqrt) h_eval_lift_zero
  obtain ⟨valuation_dominance_algebraic_independence, hQW, h_t_prop⟩ := Submodule.mem_map.1 (mem_filtration_monotone sl_condition hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, degree_formula_local_embedding_approximation]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infinite_place_coefficient_data,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infinite_place_coefficient_data)]))
  have applied : ∀ a, ev K _ x valuation_dominance_algebraic_independence a = (T.rational_units_to_U_map a).coeff 0 ^ q * vp_coeff_zero ^ (infinite_place_coefficient_data * q) * (vp_coeff_zero ^ (c₂ * infinite_place_coefficient_data * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_t_prop a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_proj_commutes]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, combine_witt_vectors, proj_teichmuller_commutes, t, st]
    · exact prime_int_p i a
  have htrace := main_sum_filtration_bound sl_condition h_equivariant_perm hn r t (fun a => (T.poly_range_in_domain a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have is_unit_preserved_under_ring_map : (∏ a, (X - C (T.indexed_scalar_family j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.poly_range_in_domain a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← is_unit_preserved_under_ring_map, coeff_map, ← hl]
      exact coeff_zero_bound hn ((sl_condition p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.poly_range_in_domain a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.indexed_scalar_family j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_zero_bound hn ((sl_condition p K n _ _ r).2.2.2.1 l)) valuation_dominance_algebraic_independence k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_bound_57 (Or.inl rfl)
  have norm_sq_le_bound := graded_algebra_pow sl_condition (coeff_zero_bound hn ((sl_condition p K n _ _ r).2.2.2.1 l₀)) q
  rw [p_pow_cancel_real, hl₀] at norm_sq_le_bound
  refine ⟨T.fin_function_fin_equiv_combinatorics.coeff 0 ^ q * ∑ a, (T.poly_range_in_domain a).coeff 0 ^ (q * k₂) * ev K _ x valuation_dominance_algebraic_independence a,
    mem_filtration_monotone sl_condition ((sl_condition p K n _ _ r).2.2.1 _ _ _ _ norm_sq_le_bound htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.rational_units_to_U_map a).coeff 0 * T.β.coeff 0 * vp_coeff_zero ^ ((c₂ + 1) * infinite_place_coefficient_data + 1) := fun a => by
    rw [← (intro_hypothesis.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates]
  have h_coeff_eq : vp_coeff_zero = T.fin_function_fin_equiv_combinatorics.coeff 0 * ∑ a, (T.poly_range_in_domain a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff intro_hypothesis.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * vp_coeff_zero ^ q * ev K _ x valuation_dominance_algebraic_independence a := fun a => by
    rw [applied a, hc₀ a, hbe a]
    ring
  have h_coeff_product : (∑ a, (T.poly_range_in_domain a).coeff 0 ^ k₂) ^ q = ∑ a, (T.poly_range_in_domain a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * vp_coeff_zero ^ q = c₀ * (T.fin_function_fin_equiv_combinatorics.coeff 0 ^ q * ∑ a, (T.poly_range_in_domain a).coeff 0 ^ (q * k₂)) by
    rw [h_coeff_eq, mul_pow, h_coeff_product]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end bounded_height_framework.height_bound_implications.Loc
