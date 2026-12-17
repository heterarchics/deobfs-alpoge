import Proofs.witt_vector_truncation_valuation
import Proofs.witt_vector_inverse_bound
import Proofs.iterated_map_product_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

namespace witt_valuation_submodule

private def witt_submodule_def (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  witt_vector_weight_submodule p K (m + 1) w ((n : ℝ) / p ^ m)

private def weight_exponent_def (p m D : ℕ) {κ : Type} (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)

private theorem witt_submodule_monotone_and_multiplicative_witt_valuation_submodule (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (witt_submodule_def p m K w) ∧ (1 : S) ∈ witt_submodule_def p m K w 0 ∧
      ∀ a b, witt_submodule_def p m K w a * witt_submodule_def p m K w b ≤ witt_submodule_def p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := sl_condition p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [witt_submodule_def] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [witt_submodule_def, Int.cast_add] at this ⊢
    rwa [add_div]

private def filtration_data_structure_module_map_teichmuller (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    witt_submodule_def p m K w (Finsupp.weight (weight_exponent_def p m D) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem filtration_data_structure_module_map_teichmuller.mono (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)} (ha : filtration_data_structure_module_map_teichmuller p m D K w γ a) :
    filtration_data_structure_module_map_teichmuller p m D K w γ' a := by
  intro j hj I
  refine (witt_submodule_monotone_and_multiplicative_witt_valuation_submodule sl_condition w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem witt_filter_zero (γ : ℤ) :
    filtration_data_structure_module_map_teichmuller p m D K w γ (0 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem one_coeffs_in_hom (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) :
    filtration_data_structure_module_map_teichmuller p m D K w 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [witt_submodule_def] using (sl_condition p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]

private theorem witt_vector_valuation_map (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {e : ℕ} {s : WittVector p S}
    (hs : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (e : ℝ) s) :
    filtration_data_structure_module_map_teichmuller p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((sl_condition p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ pm_intertwining.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _

private theorem witt_vector_valuation_base_case (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (a : κ) :
    filtration_data_structure_module_map_teichmuller p m D K w (D : ℤ) (teichm_ller_lift p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : tree_node_tree_pullback_submodule fun _ : κ => m + 1,
        Finsupp.weight (weight_exponent_def p m D) (Finsupp.single v 1) = weight_exponent_def p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [weight_exponent_def, sub_self]
    simpa [witt_submodule_def] using (sl_condition p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded

section filtration_data_structure_submodule_filtration_floor_decomposition
variable (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include sl_condition hSub

private theorem valuation_add_mul_witt_valuation_submodule :
    (∀ γ (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller p m D K w γ a →
      filtration_data_structure_module_map_teichmuller p m D K w γ b → filtration_data_structure_module_map_teichmuller p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), filtration_data_structure_module_map_teichmuller p m D K w γ a →
      filtration_data_structure_module_map_teichmuller p m D K w γ' b → filtration_data_structure_module_map_teichmuller p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_valuation_submodule (p := p) (m := m) (K := K) sl_condition w
  obtain ⟨bound_add_diophantine_approximation_bounds_7, H_product_rule, -⟩ := hSub p m K S κ (witt_submodule_def p m K w) (weight_exponent_def p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (bound_add_diophantine_approximation_bounds_7 γ a b ha hb).1, H_product_rule⟩

private theorem witt_bound_sum {α : Type} (γ : ℤ) (f : α → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, filtration_data_structure_module_map_teichmuller p m D K w γ (f i)) :
    filtration_data_structure_module_map_teichmuller p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_filter_zero (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (valuation_add_mul_witt_valuation_submodule sl_condition hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem valuation_pow_variable (a : κ) (n : ℕ) :
    filtration_data_structure_module_map_teichmuller p m D K w ((D : ℤ) * n) (teichm_ller_lift p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using one_coeffs_in_hom (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) sl_condition
  | succ n ih =>
    rw [pow_succ]
    refine filtration_data_structure_module_map_teichmuller.mono sl_condition (le_of_eq ?_)
      ((valuation_add_mul_witt_valuation_submodule sl_condition hSub).2 _ _ _ _ ih (witt_vector_valuation_base_case (D := D) (K := K) (w := w) sl_condition a))
    push_cast
    ring

private theorem valuation_finsupp_prod (e : κ →₀ ℕ) (s : Finset κ) :
    filtration_data_structure_module_map_teichmuller p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, teichm_ller_lift p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_coeffs_in_hom (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) sl_condition
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine filtration_data_structure_module_map_teichmuller.mono sl_condition (le_of_eq ?_)
      ((valuation_add_mul_witt_valuation_submodule sl_condition hSub).2 _ _ _ _ (valuation_pow_variable sl_condition hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring

private theorem valuation_mvpolynomial_eval [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    filtration_data_structure_module_map_teichmuller p m D K w 0 (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine witt_bound_sum sl_condition hSub _ _ _ fun a _ => ?_
  refine filtration_data_structure_module_map_teichmuller.mono sl_condition (le_of_eq ?_)
    ((valuation_add_mul_witt_valuation_submodule sl_condition hSub).2 _ _ _ _ (witt_vector_valuation_map sl_condition (hf a))
      (valuation_finsupp_prod sl_condition hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end filtration_data_structure_submodule_filtration_floor_decomposition

private theorem witt_poly_sum_bound (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (hSub : matrix_proportionality) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : tree_lift_data p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (x l))
    (hg : ∀ l a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    filtration_data_structure_module_map_teichmuller p m D K w (-(c : ℤ)) (lift_witt_vector_element p m x g l) := by
  have h := (valuation_add_mul_witt_valuation_submodule sl_condition hSub).1 _ _ _ (witt_vector_valuation_map (D := D) sl_condition (hx l))
    (filtration_data_structure_module_map_teichmuller.mono sl_condition (by omega) (valuation_mvpolynomial_eval sl_condition hSub (g l) (hg l)))
  exact h

private theorem weight_bound_D {p m D : ℕ} {κ : Type} (I : grid_index_type fun _ : κ => m + 1) :
    Finsupp.weight (weight_exponent_def p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, weight_exponent_def]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]

private theorem weight_alternating_lower_bound {p m : ℕ} {ι : Type} (c : ℕ) (I : grid_index_type fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem weight_pow_bound {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : grid_index_type fun _ : ι => m + 1) (h : degree_2 p 1 I ≤ k) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      degree_2 p 1 I * p ^ m := by
    simp only [degree_2, monomial_weight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h pm_intertwining.le
  exact_mod_cast this

private theorem weight_le_index {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : grid_index_type fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private theorem polynomial_inequality {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring

end witt_valuation_submodule

open witt_valuation_submodule in
theorem main_implication_2_instance : witt_valuation_submodule := by
  intro sl_condition hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := witt_submodule_monotone_and_multiplicative_witt_valuation_submodule (p := p) (m := m) (K := K) sl_condition w
  obtain ⟨-, -, h_nat_degree_bound⟩ := hSub p m K S (σ ⊕ ν) (witt_submodule_def p m K w)
    (weight_exponent_def p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have existence_special_eigenvector := fun l => witt_poly_sum_bound sl_condition hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := h_nat_degree_bound (σ ⊕ ν) (fun _ => -(c : ℤ)) _ existence_special_eigenvector
  have h_weight_bounded_2 : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (weight_le_index (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have weight_bound_2 : Finsupp.weight (weight_exponent_def p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (weight_bound_D I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h_weight_bounded_2) (by positivity))
  have final_assembly_result : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (polynomial_inequality final_assembly_result)
  have hfin : witt_submodule_def p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      witt_vector_weight_submodule p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [witt_submodule_def]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have h_weight_bound_5 := weight_pow_bound (p := p) (m := m) (k := k) I' (hB hI')
  have hn := weight_alternating_lower_bound (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left h_weight_bound_5 hA
  push_cast at hbound weight_bound_2 hB' hn ⊢
  nlinarith

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace witt_bound_monotonicity

private theorem predicate_monotone_real_bound {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (witt_vector_weight_submodule p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) (hc : c ≤ c') : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem fin_sum_split_at_index {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end witt_bound_monotonicity

open witt_bound_monotonicity in
theorem witt_norm_bound_implication_chain : witt_bound_monotonicity := by
  intro sl_condition h_local_bound h_total_deg_zero hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁
      hjs h_forall_b_y
  have j_lt_bound : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := sl_condition p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.scaled_matrix_column_entry z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.scaled_matrix_column_entry z j with a_norm_sq
  have hcol : ν * a = P.scaled_matrix_column_entry z j := by rw [a_norm_sq, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ c : ℕ, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact predicate_monotone_real_bound hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (f l)) →
      coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c) (fun x y hx hy => (bound_add_diophantine_approximation_bounds_7 c x y hx hy).1)
        (house_zero_eq_zero_house_function_and_theta_polynomials c)
      fun l _ => hf l
  have hx := hC.elements.1
  have h_p_divides : ∀ l i, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (g + g : ℕ) (P.scaled_matrix_column_entry z j l i) := by
    intro l i
    have hfr : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (P.param_matrix z j l i) := by
      unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact predicate_monotone_real_bound hmono h1 (Nat.cast_nonneg _)
      · exact house_zero_eq_zero_house_function_and_theta_polynomials g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [a_norm_sq, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (h_p_divides l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have std_index_eq : ∀ l, P.scaled_matrix_column_entry z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, elimination_data_witt_vector_valuation_filtration_3.scaled_matrix_column_entry, elimination_data_witt_vector_valuation_filtration_3.param_matrix, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [a_norm_sq, Matrix.mul_apply, std_index_eq]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have obtain_witness_3 : ∀ I : grid_index_type fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, level_weight p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.index_trichotomy p m T (j + 1) I := by
    intro I hd
    by_cases h_cone_matrix : ∃ k, T * p ^ m ≤ level_weight p I k
    · exact Or.inl h_cone_matrix
    push Not at h_cone_matrix
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, level_weight p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [fin_sum_split_at_index j_lt_bound] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : level_weight p I ⟨j, j_lt_bound⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.lattice_invariant_bounds.2.2.2.2.2.1 ⟨j, j_lt_bound⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, j_lt_bound⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, j_lt_bound⟩, σ k * level_weight p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, j_lt_bound⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (h_cone_matrix k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * level_weight p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, j_lt_bound⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, j_lt_bound⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have h_m_le_j := Nat.mul_le_mul_left (σ ⟨j, j_lt_bound⟩) hd'
    have h_remaining_assumption := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have h_intro_var3 : ∀ I : grid_index_type fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, level_weight p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m →
          (edge_point p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact h_forall_b_y ⟨I, hI, obtain_witness_3 I (by omega), rfl⟩
  intro I hI aeval_homogeneous_scaling_span_integrality_transcendence
  have h := h_total_deg_zero sl_condition h_local_bound p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g))
      ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat h_intro_var3 I hI
        (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have reduction_coordinate_height_dichotomy : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end bounded_height_framework.witt_vector_valuation_filtration

end
