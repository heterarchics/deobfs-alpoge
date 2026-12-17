import Proofs.transcendental_derivation_data
import Proofs.valuation_bounded_sets

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

section Constants
variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

private lemma algebra_map_valuation_bounded (v : theory_with_continuous_lub Ω) (a : algebraic_closure_Q_galois_stabilizer_arithmetic) : v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (v.2.2 a h).le

private lemma valuation_of_nonzero_nat_is_one_height_bound_transcendence (v : theory_with_continuous_lub Ω) {n : ℕ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω)]
  exact v.2.2 _ (Nat.cast_ne_zero.2 hn)

private lemma valuation_of_nonzero_int_is_one (v : theory_with_continuous_lub Ω) {n : ℤ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_intCast (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω)]
  exact v.2.2 _ (Int.cast_ne_zero.2 hn)

private lemma valuation_exp_manipulation {v : theory_with_continuous_lub Ω} {e : ℕ} {j : ℤ} {s g : Ω} (he : e ≠ 0)
    (hs : v.1 s = exp (-e : ℤ)) (h : v.1 (e * s * g) = exp (-j)) : v.1 g = exp (e - j) := by
  rw [map_mul, map_mul, valuation_of_nonzero_nat_is_one_height_bound_transcendence v he, one_mul, hs] at h
  calc v.1 g = exp (e : ℤ) * (exp (-e : ℤ) * v.1 g) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (e - j) := by rw [h, ← exp_add, sub_eq_add_neg]

end Constants

private lemma foldl_additive_distributivity_house_gauss_norm_bounds {α β : Type} [Add α] (f : α → β → α)
    (hf : ∀ u u' p, f (u + u') p = f u p + f u' p)
    (l : List β) (w w' : α) : l.foldl f (w + w') = l.foldl f w + l.foldl f w' := by
  induction l generalizing w w' with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

private lemma foldl_smul_distributivity_house_gauss_norm_bounds {α β γ : Type} [SMul γ α] (f : α → β → α) (a : γ)
    (hf : ∀ u p, f (a • u) p = a • f u p) (l : List β) (w : α) :
    l.foldl f (a • w) = a • l.foldl f w := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

namespace step_function_structure_matrix_step_filtration_foundations
variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω)

def over_set_definition : Set (theory_with_continuous_lub Ω) := {v | ∃ b e, C.Over v b e ∧ 2 ≤ e}

theorem additive_derivation_valuation_bounds_5 (ρ : Ω) (N M : ℕ) (w w' : Ω) :
    C.map_complement_finset ρ N M (w + w') = C.map_complement_finset ρ N M w + C.map_complement_finset ρ N M w' := by
  refine foldl_additive_distributivity_house_gauss_norm_bounds _ (fun u u' p => ?_) _ w w'
  rw [map_add]
  ring

theorem operator_smul_linearity (ρ : Ω) (N M : ℕ) (a : algebraic_closure_Q_galois_stabilizer_arithmetic) (w : Ω) :
    C.map_complement_finset ρ N M (a • w) = a • C.map_complement_finset ρ N M w := by
  refine foldl_smul_distributivity_house_gauss_norm_bounds _ a (fun u p => ?_) _ w
  rw [C.d.map_smul]
  simp only [Algebra.smul_def]
  ring

theorem integral_element_valuation_le_one_valuation_ratio_properties {v : theory_with_continuous_lub Ω} (boolean_component_weight : v.1 C.t ≤ 1) {f : Ω}
    (hf : IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) f) : v.1 f ≤ 1 := by
  have hA : ∀ x ∈ Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}, v.1 x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.1 h]; exact boolean_component_weight
    | algebraMap r => exact algebra_map_valuation_bounded v r
    | add x y _ _ hx hy => exact v.1.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let φ : Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t} →+* v.1.integer :=
    { toFun := fun x => ⟨x, hA x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (Valuation.integer.integers v.1).mem_of_integral (hf.map_of_comp_eq φ (RingHom.id Ω) rfl)

theorem derivative_valuation_upper_bound_valuation_over_element (log_ratio_nonneg : valuation_derivative_bound_house_gauss_norm_bounds_2) {v : theory_with_continuous_lub Ω} {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ}
    (boolean_component_weight : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) : v.1 (C.d f) ≤ exp (e - 1 : ℤ) := by
  have : valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  obtain ⟨a, ha⟩ := valuation_derivation_degree.V.shift_valuation_below_one (k := algebraic_closure_Q_galois_stabilizer_arithmetic) (F := Ω) v hf
  have diagonal_neg_x : C.d (f - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) = C.d f := by rw [map_sub, C.d.map_algebraMap, sub_zero]
  rcases eq_or_ne (f - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) 0 with h0 | h0
  · rw [← diagonal_neg_x, h0, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v.1 (f - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) = exp (-j) :=
    ⟨-log (v.1 (f - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a)), by rw [neg_neg, exp_log ((_root_.map_ne_zero _).2 h0)]⟩
  have hj1 : 1 ≤ j := by
    have h := ha
    rw [hj, ← exp_zero, exp_lt_exp] at h
    omega
  have h_nilpotent : v.1 ((j : Ω) * (f - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a)) = v.1 (f - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) := by
    rw [map_mul, valuation_of_nonzero_int_is_one v (by omega), one_mul]
  have h2 : v.1 (e * (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * C.d (f - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a)) = exp (-j) := by
    rw [← hj, ← h_nilpotent]
    apply Valuation.map_eq_of_sub_lt
    rw [h_nilpotent]
    exact log_ratio_nonneg Ω C v b e j _ boolean_component_weight hj
  rw [diagonal_neg_x] at h2
  rw [valuation_exp_manipulation boolean_component_weight.1.ne' boolean_component_weight.2 h2, exp_le_exp]
  omega

theorem derivative_valuation_exact_valuation_over_element (log_ratio_nonneg : valuation_derivative_bound_house_gauss_norm_bounds_2) {v : theory_with_continuous_lub Ω} {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ}
    (boolean_component_weight : C.Over v b e) {f : Ω} (hf : v.1 f = exp (-1 : ℤ)) :
    v.1 (C.d f) = exp (e - 1 : ℤ) := by
  have h_nilpotent : v.1 (((1 : ℤ) : Ω) * f) = v.1 f := by rw [Int.cast_one, one_mul]
  have h2 : v.1 (e * (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * C.d f) = exp (-1 : ℤ) := by
    rw [← hf, ← h_nilpotent]
    apply Valuation.map_eq_of_sub_lt
    rw [h_nilpotent]
    exact log_ratio_nonneg Ω C v b e 1 f boolean_component_weight hf
  exact valuation_exp_manipulation boolean_component_weight.1.ne' boolean_component_weight.2 h2
end step_function_structure_matrix_step_filtration_foundations

theorem subsingleton_shift_set {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (v : theory_with_continuous_lub Ω)
    (x z : Ω) (k : ℤ) (hx : v.1 x = exp k) : {c : algebraic_closure_Q_galois_stabilizer_arithmetic | v.1 (x + c • z) < exp k}.Subsingleton := by
  intro c₁ h₁ c₂ h₂
  have h₁' : v.1 (x + c₁ • z) < exp k := h₁
  have h₂' : v.1 (x + c₂ • z) < exp k := h₂
  by_contra kernel_nonzero
  have hz : v.1 z < exp k := by
    have h := Valuation.map_sub_lt v.1 h₁' h₂'
    rwa [add_sub_add_left_eq_sub, ← sub_smul, Algebra.smul_def, map_mul,
      v.2.2 _ (sub_ne_zero.2 kernel_nonzero), one_mul] at h
  have hc : v.1 (c₁ • z) < exp k := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (algebra_map_valuation_bounded v c₁)).trans_lt hz
  have h := Valuation.map_sub_lt v.1 h₁' hc
  rw [add_sub_cancel_right, hx] at h
  exact lt_irrefl _ h

section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
  {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (C : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω)

theorem auxiliary_data_structure_house_gauss_norm_bounds.integral_element_adjoin (hg : M.good_hypothesis i C y) :
    IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) y := by
  let φ : 𝓞 K →+* Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t} :=
    (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t})).comp (i.comp (algebraMap (𝓞 K) K))
  let ψ : (𝓞 K)[X] →+* Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t} :=
    eval₂RingHom φ ⟨C.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hψ : (algebraMap (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {C.t}) Ω).comp ψ =
      eval₂RingHom (((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, φ]) (by simp [ψ])
  refine ⟨M.g.map ψ, M.monic.map ψ, ?_⟩
  rw [eval₂_map, hψ]
  exact hg.1

theorem auxiliary_data_structure_house_gauss_norm_bounds.degree_bounded_by_delta (hg : M.good_hypothesis i C y) : 1 ≤ C.adjoin_finite_rank ∧ C.adjoin_finite_rank ≤ δ := by
  obtain ⟨h0, -, hd⟩ := hg
  refine ⟨?_, hd ▸ M.degree⟩
  rw [hd, Nat.one_le_iff_ne_zero]
  intro h
  rw [eq_one_of_monic_natDegree_zero M.monic h] at h0
  simp [tensor_table_evaluate] at h0

theorem auxiliary_data_structure_house_gauss_norm_bounds.finite_set_cardinality_bound_house_gauss_norm_bounds (h_intro_var_15 : valuation_finiteness_statement_height_bound_transcendence) (hU : pi_transcendence_via_valuation) (hg : M.good_hypothesis i C y) :
    C.over_set_definition.Finite ∧ C.over_set_definition.ncard ≤ 2 * δ ^ 4 := by
  classical
  have hφ : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp RingOfIntegers.coe_injective
  have hP : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 M.ne_zero
  set S := (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots.toFinset with h_s_def_3
  have hS : S.card ≤ 2 * δ ^ 3 := by
    have hΔ : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
    calc S.card ≤ Multiset.card (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).natDegree := card_roots' _
      _ ≤ M.Δ.natDegree := natDegree_map_le
      _ ≤ 2 * δ ^ 3 := hΔ
  have hsub : C.over_set_definition ⊆ ⋃ b ∈ S, {v | ∃ e, C.Over v b e} := by
    rintro v ⟨b, e, boolean_component_weight, he⟩
    have hb := (hU K δ Λ M i Ω C y v b e hg boolean_component_weight he).1
    refine Set.mem_biUnion (x := b) ?_ ⟨e, boolean_component_weight⟩
    rw [h_s_def_3, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map]
    simpa [tensor_table_evaluate] using hb
  have last_component_2 : ∀ b, {v | ∃ e, C.Over v b e}.encard ≤ δ := fun b =>
    ((h_intro_var_15 Ω C).2.2.1 b).trans (by exact_mod_cast (M.degree_bounded_by_delta i C y hg).2)
  have h_range_encard : C.over_set_definition.encard ≤ (2 * δ ^ 4 : ℕ) :=
    calc C.over_set_definition.encard ≤ (⋃ b ∈ S, {v | ∃ e, C.Over v b e}).encard := Set.encard_le_encard hsub
      _ ≤ ∑ b ∈ S, {v | ∃ e, C.Over v b e}.encard := S.set_encard_biUnion_le _
      _ ≤ ∑ _b ∈ S, (δ : ℕ∞) := Finset.sum_le_sum fun b _ => last_component_2 b
      _ = (S.card * δ : ℕ) := by simp
      _ ≤ (2 * δ ^ 4 : ℕ) := by
        have h : S.card * δ ≤ 2 * δ ^ 4 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
        exact_mod_cast h
  have hfin := Set.finite_of_encard_le_coe h_range_encard
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at h_range_encard
  exact_mod_cast h_range_encard
end

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
