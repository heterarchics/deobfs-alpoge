import Proofs.witt_bounded_forms
import Proofs.witt_vector_polynomial_expansion

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

section Clear
variable {R : Type} [CommRing R]

private def clear (n : ℕ) (d : R) : Polynomial R →ₗ[R] R where
  toFun f := Polynomial.eval d (Polynomial.reflect n f)
  map_add' f g := by rw [Polynomial.reflect_add, Polynomial.eval_add]
  map_smul' a f := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rfl

private theorem clear_smul_const (n : ℕ) (d a : R) (f : Polynomial R) :
    clear n d (Polynomial.C a * f) = a * clear n d f := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem clear_vanishes_on_XCd_minus_one [IsDomain R] {n : ℕ} {d : R} (hd : d ≠ 0) (h : Polynomial R)
    (hn : (h * (Polynomial.X * Polynomial.C d - 1)).natDegree ≤ n) :
    clear n d (h * (Polynomial.X * Polynomial.C d - 1)) = 0 := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have e : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) =
      Polynomial.C d * Polynomial.X ^ 1 + Polynomial.C (-1) * Polynomial.X ^ 0 := by
    simp only [map_neg, map_one]
    ring
  have h1 : (Polynomial.X * Polynomial.C d - 1 : Polynomial R).natDegree = 1 := by
    rw [e, pow_one, pow_zero, mul_one]
    exact Polynomial.natDegree_linear hd
  have kernel_nonzero : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) ≠ 0 := fun h2 => by
    rw [h2, Polynomial.natDegree_zero] at h1
    exact zero_ne_one h1
  rw [Polynomial.natDegree_mul h0 kernel_nonzero, h1] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change Polynomial.eval d (Polynomial.reflect (m + 1) _) = 0
  rw [Polynomial.reflect_mul _ _ (by omega : h.natDegree ≤ m) h1.le, Polynomial.eval_mul, e, Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le le_rfl,
    Polynomial.revAt_le zero_le_one]
  simp

private theorem eval2_hom_prime_power_factor (p : ℕ) [Fact p.Prime] (g a : R) :
    eval₂Hom (Int.castRingHom R) ![g, g * a] (D.witt_add_correction_poly p) =
      g ^ p * eval₂Hom (Int.castRingHom R) ![1, a] (D.witt_add_correction_poly p) := by
  have key : ∀ u v : MvPolynomial (Fin 2) ℤ,
      (p : MvPolynomial (Fin 2) ℤ) * eval₂Hom (Int.castRingHom _) ![u, v] (D.witt_add_correction_poly p) =
        u ^ p + v ^ p - (u + v) ^ p := fun u v => by
    simpa using congrArg (eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![u, v]) (D.witt_add_two_var_formula p)
  have h : eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![X 0, X 0 * X 1] (D.witt_add_correction_poly p) =
      X 0 ^ p * eval₂Hom (Int.castRingHom _) ![1, X 1] (D.witt_add_correction_poly p) := by
    refine mul_left_cancel₀ (D.multivar_poly_ne_zero p _) ?_
    rw [key, mul_left_comm, key, ← mul_one_add, mul_pow, mul_pow]
    ring
  have h' := congrArg (eval₂Hom (Int.castRingHom R) ![g, a]) h
  rw [map_mul, D.eval2_hom_commutes_with_ring_hom, D.eval2_hom_commutes_with_ring_hom] at h'
  simpa using h'
end Clear

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α : Type} {dep : α → ℕ} {ω : α → ℝ} {γ γ' : ℝ}

private theorem valuation_monotone_ball_containment_transcendence (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem norm_set_submultiplicative : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ h _ h' => norm_set_mul h h'

private theorem one_in_filtered_module_at_zero : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := 0) (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

omit [Fact p.Prime] in
private theorem coeff_single_finsupp (ω : α → ℝ) (v : tree_node_tree_pullback_submodule dep) : field_extension_degree p ω (Finsupp.single v 1) = ω v.1.1 * monomial_weight p v := by
  simp [field_extension_degree, Finsupp.weight_single]

private theorem generator_in_valuation_set (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (monomial_weight p v) :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    unfold X at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), coeff_single_finsupp, Pi.one_apply, one_mul]
end Degrees

namespace main_structure_prop
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : main_structure_prop ι κ c p) (K : Type) [Field K]

private def constant_coeff_submodule : Submodule K (witt_mv_polynomial K 2 ι) :=
  Submodule.span K (Set.range fun i => (def_witt_eval_poly p K (S.ρ i)).coeff 0)

private def hyperbolic_graph_data (F : Polynomial (Polynomial (witt_mv_polynomial K 2 ι))) (m : grid_index_type fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : witt_mv_polynomial K 2 ι) (w : ℝ),
    F = Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e ∧
    q ∈ S.constant_coeff_submodule K ^ e * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 w ∧
    field_extension_degree p (Sum.elim (1 : ι → ℝ) fun o : Option κ => o.elim 0 fun _ => -(2 * 0 + c * 1)) m = w - c * e / p ∧
    field_extension_degree p (Sum.elim (0 : ι → ℝ) fun o : Option κ => o.elim 1 fun _ => -(2 * 1 + c * 0)) m = (i - 2 * e) / p

private theorem bounded_form_trivial : S.hyperbolic_graph_data K 1 0 :=
  Or.inr ⟨0, 0, 1, 0, by simp, by rw [pow_zero, one_mul]; exact one_in_filtered_module_at_zero, by simp [field_extension_degree], by simp [field_extension_degree]⟩

private theorem hyperbolic_graph_data.mul {F F' m m'} (h : S.hyperbolic_graph_data K F m) (h' : S.hyperbolic_graph_data K F' m') : S.hyperbolic_graph_data K (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, w, rfl, hq, h1, h2⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', w', rfl, hq', h_coeff_eq_9, h2'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', w + w', ?_, ?_, ?_, ?_⟩
  · simp only [pow_add, map_mul]
    ring
  · have := Submodule.mul_mem_mul hq hq'
    rw [mul_mul_mul_comm, ← pow_add] at this
    exact mul_le_mul' le_rfl norm_set_submultiplicative this
  · rw [weighted_sum_additive_in_finsupp, h1, h_coeff_eq_9]
    push_cast
    ring
  · rw [weighted_sum_additive_in_finsupp, h2, h2']
    push_cast
    ring

private theorem eval_single_is (v : tree_node_tree_pullback_submodule fun _ : ι ⊕ Option κ => 2) :
    S.hyperbolic_graph_data K (ev K _ (S.lifted_witt_vector_map K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, monomial_weight p v, ?_, ?_, ?_, ?_⟩
    · simp [lifted_witt_vector_map, teichm_ller_lift, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · rw [pow_zero, one_mul]
      exact mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 (generator_in_valuation_set (dep := fun _ : ι => 2) ⟨(l, v.1.2), hj⟩) a ha).le
    · simp [coeff_single_finsupp, hl]
    · simp [coeff_single_finsupp, hl]
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, 0, ?_, by rw [pow_zero, one_mul]; exact one_in_filtered_module_at_zero, ?_, ?_⟩
      · simp [lifted_witt_vector_map, WittVector.teichmuller_coeff_zero]
      · simp [coeff_single_finsupp, hl]
      · simp only [coeff_single_finsupp, monomial_weight, hl, hj']
        field_simp
        simp
    · refine Or.inl ?_
      simp only [lifted_witt_vector_map]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (def_witt_eval_poly p K (S.ρ b)).coeff 0, 0, ?_, ?_, ?_, ?_⟩
      · simp only [lifted_witt_vector_map, WittVector.teichmuller_coeff_zero, pow_zero, pow_one, mul_one]
        ring
      · rw [pow_one, ← mul_one ((def_witt_eval_poly p K (S.ρ b)).coeff 0)]
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨b, rfl⟩) one_in_filtered_module_at_zero
      · simp only [coeff_single_finsupp, monomial_weight, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
      · simp only [coeff_single_finsupp, monomial_weight, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
    · refine Or.inl ?_
      simp only [lifted_witt_vector_map]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem eval_monomial_is (m : grid_index_type fun _ : ι ⊕ Option κ => 2) :
    S.hyperbolic_graph_data K (ev K _ (S.lifted_witt_vector_map K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using bounded_form_trivial S K
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul S K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using bounded_form_trivial S K
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul S K (eval_single_is S K v)

private theorem shift_coeff_derivative [CharP K p] (facts : coeff_truncation_and_eval_property) (weight : shift_boundedness_property) {b : ℝ} {A : witt_mv_polynomial K 2 ι}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) {j : ℕ} (hj : j < p) :
    ((ev K _ (S.lifted_witt_vector_map K) (S.shift K A)).coeff j).natDegree ≤ 2 * p ∧
      clear (2 * p) ((def_witt_eval_poly p K S.Δ).coeff 0) ((ev K _ (S.lifted_witt_vector_map K) (S.shift K A)).coeff j) ∈
        S.constant_coeff_submodule K ^ j * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + 3 * c) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hΔ := ((facts p K ι S.Δ).1 c 1 1 S.total_degree_le_c zero_le_one fun _ => le_rfl).1
  have h₁ := weight ι κ c p S K 1 1 0 b zero_le_one le_rfl (fun _ => ⟨zero_le_one, le_rfl⟩) A hA
  have h₂ := weight ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (mem_closed_sublevel_iff.2 fun a _ => by simp [field_extension_degree, Finsupp.weight_apply])
  rw [← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Finset.sum_induction _ (fun F : Polynomial (Polynomial (witt_mv_polynomial K 2 ι)) => (F.coeff j).natDegree ≤ 2 * p ∧
    clear (2 * p) ((def_witt_eval_poly p K S.Δ).coeff 0) (F.coeff j) ∈ S.constant_coeff_submodule K ^ j * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + 3 * c))
    (fun F F' h h' => ?_) (by simp) fun m hm => ?_
  · rw [Polynomial.coeff_add, map_add]
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h.1 h'.1), add_mem h.2 h'.2⟩
  have hm₁ := mem_closed_sublevel_iff.1 h₁ m hm
  have hm₂ := mem_closed_sublevel_iff.1 h₂ m hm
  have h_nat_degree_bound_3 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_nat_degree_bound_3, map_smul, Polynomial.coeff_smul, LinearMap.map_smul_of_tower]
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans ?_, Submodule.smul_mem _ _ ?_⟩ <;>
    rcases eval_monomial_is S K m with h | ⟨e, i, q, w, h, hq, h1, h2⟩ <;> rw [h]
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with poly_subst_rename
    · rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * e := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * e := by exact_mod_cast this
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with poly_subst_rename
    · subst poly_subst_rename
      rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * j := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * j := by exact_mod_cast this
      change Polynomial.eval _ (Polynomial.reflect _ _) ∈ _
      rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h4 := Submodule.mul_mem_mul hq (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hΔ (2 * p - i))
      rw [mul_assoc] at h4
      refine mul_le_mul' le_rfl (norm_set_submultiplicative.trans (valuation_monotone_ball_containment_transcendence ?_)) h4
      have h5 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast Nat.sub_le _ _
      have reduction_coordinate_height_dichotomy : ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * c :=
        calc ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * p * (c * 1 / p) := by gcongr
          _ = 2 * c := by field_simp
      have h7 : (c : ℝ) * j / p ≤ c := by
        rw [div_le_iff₀ hp]
        gcongr
      have z_sub_x_ne_zero : w - c * j / p ≤ b := h1 ▸ hm₁
      exact (add_le_add (sub_le_iff_le_add.1 z_sub_x_ne_zero) reduction_coordinate_height_dichotomy).trans (by linarith only [h7])
    · simp

private theorem witt_power_le_map_bound (e : ℕ) : S.constant_coeff_submodule K ^ e ≤ (weight_eq_submodule p (fun _ : κ => 2) K 1 (e / p)).map
    (ev K (fun _ : κ => 2) fun i => def_witt_eval_poly p K (S.ρ i)).toLinearMap := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction e with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have h1 := pow_mem_valuation_set_graded_ideal_witt_constructions_4 (Q := 0) (Submodule.zero_mem (weight_eq_submodule p (fun _ : κ => 2) K 1 (p : ℝ)⁻¹)) 0
    rw [pow_zero, ← div_eq_mul_inv] at h1
    exact ⟨1, h1, map_one (ev K (fun _ : κ => 2) fun i => def_witt_eval_poly p K (S.ρ i))⟩
  | succ e ih =>
    have h1 : S.constant_coeff_submodule K ≤ (weight_eq_submodule p (fun _ : κ => 2) K 1 (1 / p)).map
        (ev K (fun _ : κ => 2) fun i => def_witt_eval_poly p K (S.ρ i)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h2 := generator_in_valuation_set (p := p) (K := K) (dep := fun _ : κ => 2) ⟨(i, 0), Nat.two_pos⟩
      have h3 : monomial_weight (dep := fun _ : κ => 2) p ⟨(i, 0), Nat.two_pos⟩ = 1 / p := by
        change (p : ℝ) ^ 1 / (p : ℝ) ^ 2 = 1 / p
        field_simp
      rw [h3] at h2
      exact ⟨_, h2, aeval_X _ _⟩
    rw [pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    obtain ⟨x', hx', rfl⟩ := ih hx
    obtain ⟨y', hy', rfl⟩ := h1 hy
    have h4 := mul_mem_valuation_set_graded_ideal_witt_constructions_4 hx' hy'
    rw [← add_div, ← Nat.cast_succ] at h4
    exact ⟨x' * y', h4, map_mul (ev K (fun _ : κ => 2) fun i => def_witt_eval_poly p K (S.ρ i)) _ _⟩

private theorem aeval_rename_eq_witt_map (f : MvPolynomial ι ℤ) : aeval (S.lifted_witt_vector_map K) (rename Sum.inl f) =
    WittVector.map (Polynomial.C.comp Polynomial.C) (def_witt_eval_poly p K f) := by
  unfold def_witt_eval_poly
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f l hf =>
    simp only [map_mul, hf, rename_X, aeval_X]
    rfl

variable [CharP K p] (facts : coeff_truncation_and_eval_property)
include facts

private theorem eval_coeff_zero_inr_some (i : κ) : ev K _ (S.lifted_witt_vector_map K)
    ((def_witt_eval_poly (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0) =
      Polynomial.X * Polynomial.C (Polynomial.C ((def_witt_eval_poly p K (S.ρ i)).coeff 0)) := by
  rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, aeval_X]
  simp only [lifted_witt_vector_map, WittVector.teichmuller_coeff_zero]

private theorem eval_coeff_rename_inl (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < 2) : ev K _ (S.lifted_witt_vector_map K)
    ((def_witt_eval_poly (ι := ι ⊕ Option κ) p K (rename .inl f)).coeff j) =
      Polynomial.C (Polynomial.C ((def_witt_eval_poly p K f).coeff j)) := by
  rw [(facts p K _ _).2.2 _ _ j hj, aeval_rename_eq_witt_map, WittVector.map_coeff, RingHom.comp_apply]

private theorem eval_decomposition_X_pow_p {H : witt_mv_polynomial K 2 (ι ⊕ Option κ)} (hH : H ∈ S.ideal_from_coefficients_witt_vector_bounded_forms K) :
    ∃ a b, ev K _ (S.lifted_witt_vector_map K) H = a * Polynomial.X ^ p +
      b * Polynomial.C (Polynomial.X * Polynomial.C ((def_witt_eval_poly p K S.Δ).coeff 0) - 1) := by
  have boolean_component_weight : ev K _ (S.lifted_witt_vector_map K)
      ((def_witt_eval_poly (ι := ι ⊕ Option κ) p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0) =
        Polynomial.C (Polynomial.X * Polynomial.C ((def_witt_eval_poly p K S.Δ).coeff 0) - 1) := by
    rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, map_sub, map_mul, map_one, aeval_X, aeval_rename_eq_witt_map,
      ← WittVector.constantCoeff_apply, map_sub, map_mul, map_one]
    simp only [lifted_witt_vector_map, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, WittVector.map_coeff,
      RingHom.comp_apply, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]
  have hle : Ideal.map (ev K (fun _ : ι ⊕ Option κ => 2) (S.lifted_witt_vector_map K)).toRingHom (S.ideal_from_coefficients_witt_vector_bounded_forms K) ≤
      Ideal.span {Polynomial.X ^ p} ⊔
        Ideal.span {Polynomial.C (Polynomial.X * Polynomial.C ((def_witt_eval_poly p K S.Δ).coeff 0) - 1)} := by
    rw [ideal_from_coefficients_witt_vector_bounded_forms, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Ideal.map_span, ← Ideal.span_singleton_pow]
    refine sup_le_sup (Ideal.pow_right_mono (Ideal.span_le.2 ?_) p) (Ideal.span_le.2 ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := Ideal.mul_mem_right (Polynomial.C (Polynomial.C ((def_witt_eval_poly p K (S.ρ i)).coeff 0))) _
        (Ideal.mem_span_singleton_self Polynomial.X)
      rw [← eval_coeff_zero_inr_some S K facts i] at h1
      exact h1
    · rintro _ ⟨_, rfl, rfl⟩
      exact Ideal.subset_span boolean_component_weight
  obtain ⟨u, hu, v, hv', h⟩ := Submodule.mem_sup.1 (hle (Ideal.mem_map_of_mem _ hH))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hv'
  exact ⟨a, b, h.symm⟩

private theorem shift_product_sum_formula (weight : shift_boundedness_property) (h₀ : (def_witt_eval_poly p K S.Δ).coeff 0 ≠ 0) {b b' : ℝ}
    {G B : witt_mv_polynomial K 2 ι} (hG : G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b') (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) {g : witt_mv_polynomial K 2 (ι ⊕ Option κ)}
    (hg : S.shift K G - g ∈ S.ideal_from_coefficients_witt_vector_bounded_forms K) {γ : Polynomial (witt_mv_polynomial K 2 ι)}
    (hγ : ev K _ (S.lifted_witt_vector_map K) g = γ.map Polynomial.C) :
    S.frobenius_like_operator K (G * B) = ∑ j ∈ Finset.range p, clear (2 * p) ((def_witt_eval_poly p K S.Δ).coeff 0)
      ((γ.map Polynomial.C * ev K _ (S.lifted_witt_vector_map K) (S.shift K B)).coeff j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨a, a', h⟩ := eval_decomposition_X_pow_p S K facts (Ideal.mul_mem_right (S.shift K B) _ hg)
  rw [sub_mul, ← map_mul (S.shift K), map_sub, map_mul _ g, hγ] at h
  have hc := congrArg (fun F => Polynomial.coeff F j) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj'),
    Polynomial.coeff_mul_C, zero_add] at hc
  have h1 := (shift_coeff_derivative S K facts weight (norm_set_mul hG hB) hj').1
  have h2 : ((γ.map Polynomial.C * ev K _ (S.lifted_witt_vector_map K) (S.shift K B)).coeff j).natDegree ≤ 2 * p := by
    rw [Polynomial.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [Polynomial.coeff_map]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (shift_coeff_derivative S K facts weight hB (by omega)).1
  have h3 := clear_vanishes_on_XCd_minus_one (n := 2 * p) h₀ (a'.coeff j)
    (by rw [← hc]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2))
  rw [← hc, map_sub] at h3
  exact sub_eq_zero.1 h3

private theorem witt_power_le_scaled_set (j : ℕ) : S.constant_coeff_submodule K ^ j ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (j * (c * 1 / p)) := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le, Nat.cast_zero, zero_mul]
    exact one_in_filtered_module_at_zero
  | succ j ih =>
    have h1 : S.constant_coeff_submodule K ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * 1 / p) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ((facts p K ι (S.ρ i)).1 c 1 1 (S.degree_bound_6 i) zero_le_one fun _ => le_rfl).1)
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h1).trans norm_set_submultiplicative
end main_structure_prop

private theorem sum_coeff_of_F_minus_X_mul_F {R : Type} [CommRing R] (F : Polynomial R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (F - Polynomial.X * F).coeff j = F.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    ring

open main_structure_prop in
theorem main_result_ball_containment_transcendence_5 : valuation_hypothesis_chain := by
  intro facts weight relations T_structure_bundle _ ι κ _ _ c p _ S K _ _ _ h₀ b A hA
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp1
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h_ideal_membership_4 : ∀ {w : ℝ}, w = 1 → (weight_eq_submodule p (fun _ : κ => 2) K 1 w).map
      (ev K (fun _ : κ => 2) fun i => def_witt_eval_poly p K (S.ρ i)).toLinearMap ≤
        evaluation_submodule_bounded_height_framework p K 2 (b + (9 * c + 2)) fun i => def_witt_eval_poly p K (S.ρ i) := by
    rintro _ rfl
    refine Submodule.map_mono fun Q hQ => ⟨mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).ge,
      mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).le.trans ?_⟩
    push_cast
    linarith
  have morphism_evaluation_at_points := (witt_power_le_map_bound S K p).trans (h_ideal_membership_4 (div_self hp.ne'))
  let 𝒯 := (T_structure_bundle ι κ c p S K).1.mk' _
  change A ∈ (def_shifted_submodule p K S.ρ (b + (9 * c + 2))).comap 𝒯
  refine (?_ : def_span_submodule p K S.ρ b ≤ _) hA
  rw [def_span_submodule, ← Submodule.span_eq (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b), Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, j, hj, rfl⟩, B, hB, rfl⟩
  change S.frobenius_like_operator K (_ * B) ∈ def_shifted_submodule p K S.ρ (b + (9 * c + 2))
  have hG := (facts p K ι (S.ρ i)).1 c 1 1 (S.degree_bound_6 i) zero_le_one fun _ => le_rfl
  have h0 : (def_witt_eval_poly p K (S.ρ i)).coeff 0 ∈ S.constant_coeff_submodule K := Submodule.subset_span ⟨i, rfl⟩
  have hrel := relations ι κ c p S K i j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [shift_product_sum_formula S K facts weight h₀ hG.1 hB hrel
      (γ := Polynomial.C ((def_witt_eval_poly p K (S.ρ i)).coeff 0) * (1 - Polynomial.X)) (by
        rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, map_add, map_neg, eval_coeff_zero_inr_some S K facts,
          eval_coeff_rename_inl S K facts _ hj]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X]
        ring)]
    have telescoping_valuation_bound := sum_coeff_of_F_minus_X_mul_F (ev K _ (S.lifted_witt_vector_map K) (S.shift K B)) (p - 1)
    rw [Nat.sub_add_cancel hp1] at telescoping_valuation_bound
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X,
      mul_assoc, sub_mul, one_mul, Polynomial.coeff_C_mul, clear_smul_const]
    rw [← Finset.mul_sum, ← map_sum (clear _ _), telescoping_valuation_bound]
    have h1 := Submodule.mul_mem_mul h0 (shift_coeff_derivative S K facts weight hB (Nat.sub_lt hp1 one_pos)).2
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1] at h1
    refine mul_le_mul' morphism_evaluation_at_points (valuation_monotone_ball_containment_transcendence ?_) h1
    push_cast
    linarith
  · have h1 : (def_witt_eval_poly p K (S.ρ i)).coeff 1 ∈
        evaluation_submodule_bounded_height_framework p K 2 (b + (9 * c + 2)) fun i => def_witt_eval_poly p K (S.ρ i) :=
      h_ideal_membership_4 (w := monomial_weight (dep := fun _ : κ => 2) p ⟨(i, 1), hj⟩) (div_self (pow_pos hp 2).ne')
        ⟨X ⟨(i, 1), hj⟩, generator_in_valuation_set _, aeval_X _ _⟩
    rw [shift_product_sum_formula S K facts weight h₀ hG.2 hB hrel
      (γ := Polynomial.C ((def_witt_eval_poly p K (S.ρ i)).coeff 1) + Polynomial.C ((def_witt_eval_poly p K (S.ρ i)).coeff 0 ^ p) *
        (eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![1, -Polynomial.X] (D.witt_add_correction_poly p)).map (Int.castRingHom _)) (by
        rw [D.witt_add_coeff_one_formula, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos _ _ _ one_pos,
          add_zero, map_add, eval_coeff_rename_inl S K facts _ hj, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_map, ← Polynomial.coe_mapRingHom, D.eval2_hom_commutes_with_ring_hom]
        congr 1
        refine (D.eval2_hom_commutes_with_ring_hom (ev K (fun _ : ι ⊕ Option κ => 2) (S.lifted_witt_vector_map K)).toRingHom _ _ _).trans ?_
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_one, map_pow, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.map_neg, Polynomial.map_one]
        rw [eval_coeff_zero_inr_some S K facts, eval_coeff_rename_inl S K facts _ Nat.two_pos, ← eval2_hom_prime_power_factor, mul_neg, mul_comm Polynomial.X])]
    refine Submodule.sum_mem _ fun j hj' => ?_
    rw [Polynomial.coeff_mul, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hx' : x.2 < p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have := Finset.mem_range.1 hj'
      omega
    rw [Polynomial.coeff_map, clear_smul_const]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm (_ ^ p),
        ← zsmul_eq_mul,
        Polynomial.coeff_C]
      refine add_mem ?_ (zsmul_mem (morphism_evaluation_at_points (Submodule.pow_mem_pow _ h0 p)) _)
      split_ifs
      exacts [h1, zero_mem _]
    · refine ((mul_le_mul' (witt_power_le_scaled_set S K facts _) le_rfl).trans (norm_set_submultiplicative.trans (valuation_monotone_ball_containment_transcendence ?_)))
        (shift_coeff_derivative S K facts weight hB hx').2
      have h5 : (x.2 : ℝ) * (c * 1 / p) ≤ c :=
        calc (x.2 : ℝ) * (c * 1 / p) ≤ p * (c * 1 / p) := by gcongr
          _ = c := by field_simp
      push_cast
      linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
