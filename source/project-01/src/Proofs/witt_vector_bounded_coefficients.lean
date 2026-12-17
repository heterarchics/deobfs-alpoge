import Proofs.witt_vector_truncation_ideal

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace witt_vector_bounded_coefficients

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem eval2_perturbation_in_ideal_mixed_weight_ideal {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B)
    (a h : ι → B) (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

private theorem witt_vector_coefficient_decomposition_witt_vector_bounded_coefficients {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (i : ν) :
    witt_eval_hom_witt_vector_polynomial_idioms p K (lift_witt_vector_element p m x g) (ρ i) = WittVector.map C (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) +
      eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S)
        (aeval g (substituted_polynomial_map p ρ x (.inr i))) := by
  set φ := eval₂Hom (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1))
    (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S) with hφ
  have key : ∀ P : MvPolynomial (σ ⊕ ν) (WittVector p K),
      witt_eval_hom_witt_vector_polynomial_idioms p K (lift_witt_vector_element p m x g) P = φ (aeval g (aeval (fun l => C (x l) + X l)
        (MvPolynomial.map (WittVector.map (algebraMap K S)) P))) := by
    intro P
    have h := congrArg (fun f => f P) (MvPolynomial.ringHom_ext
      (f := witt_eval_hom_witt_vector_polynomial_idioms p K (lift_witt_vector_element p m x g))
      (g := φ.comp ((aeval g).toRingHom.comp ((aeval (fun l => C (x l) + X l)).toRingHom.comp
        (MvPolynomial.map (WittVector.map (algebraMap K S)))))) ?_ ?_)
    · exact h
    · intro a
      simp only [bounded_height_framework_2.height_bound_implications.ratio_in_submodule.witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_C, RingHom.coe_comp,
        Function.comp_apply, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
        algebraMap_eq, hφ]
      refine WittVector.ext fun n => ?_
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    · intro l
      simp only [bounded_height_framework_2.height_bound_implications.ratio_in_submodule.witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X, RingHom.coe_comp,
        Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        map_add, aeval_C, algebraMap_eq, hφ, lift_witt_vector_element]
      rw [eval₂_add, eval₂_C]
  rw [key]
  simp only [substituted_polynomial_map, Sum.elim_inr, map_sub, aeval_C, algebraMap_eq, hφ, coe_eval₂Hom,
    eval₂_C]
  abel

private theorem single_variable_coeff_at_other_monomial {ι R : Type} [CommSemiring R] (i : ι) (I : ι →₀ ℕ)
    (h : Finsupp.single i 1 ≠ I) : (X i : MvPolynomial ι R).coeff I = 0 := by
  classical
  rw [MvPolynomial.coeff_X']
  exact if_neg h

private theorem weight_single_eq {ι : Type} (ω : ι → ℤ) (s : ι) :
    Finsupp.weight ω (Finsupp.single s (1 : ℕ)) = ω s := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

private def witt_vector_bounded_coefficients_2 (p m : ℕ) (Γ T : ℕ) {κ S : Type} [CommRing S]
    (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ ideal_of_index_lt p m Γ T κ S

private theorem eval2hom_preserves_bounded_coefficients (hSub : phase_map_structure_matrix_quadratic_forms_2) {Γ T : ℕ} {K S κ : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (hΓ : 2 * m + 2 ≤ Γ)
    (D : MvPolynomial κ (WittVector p S)) (hD : ∀ a ∈ D.support, T < a.degree) :
    witt_vector_bounded_coefficients_2 p m Γ T (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : κ => m + 1) S) D) := by
  classical
  set Φ : ℤ → Submodule K S := fun n => if 0 ≤ n then ⊤ else ⊥ with hΦ
  set ω : (tree_node_tree_pullback_submodule fun _ : κ => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2) with hω
  have hmono : Monotone Φ := by
    intro a b hab
    simp only [hΦ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  have h1 : (1 : S) ∈ Φ 0 := by simp [hΦ]
  have hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    simp only [hΦ]
    split_ifs with ha hb hab <;> simp_all <;> omega
  obtain ⟨height_sum_bound_root_of_unity_height, H_product_rule, -⟩ := hSub p m K S κ Φ ω hmono h1 hmul
  let dimension_type : ℤ → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  have hmem : ∀ {n : ℤ} {s : S}, 0 ≤ n → s ∈ Φ n := fun hn => by simp [hΦ, hn]
  have generates_monotone : ∀ γ γ' a, γ' ≤ γ → dimension_type γ a → dimension_type γ' a := by
    intro γ γ' a h ha j hj I
    refine hmono ?_ (ha j hj I)
    have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left (show γ' - 2 * (j : ℤ) ≤ γ - 2 * j by linarith) hp
    linarith
  have hC : ∀ c : WittVector p S, dimension_type 0 (WittVector.map C c) := by
    intro c j hj I
    rw [WittVector.map_coeff, coeff_C]
    split_ifs with h
    · subst h
      apply hmem
      have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      have hj0 : (0 : ℤ) ≤ j := by positivity
      rw [map_zero]
      nlinarith
    · exact Submodule.zero_mem _
  have hU : ∀ l, dimension_type Γ (teichm_ller_lift p (fun _ : κ => m + 1) S l) := by
    intro l j hj I
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with hjm
    · by_cases h : Finsupp.single (⟨(l, j), hjm⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) 1 = I
      · subst h
        apply hmem
        exact sub_nonneg.mpr (weight_single_eq ω _).ge
      · have h0 : (X (⟨(l, j), hjm⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : computable_with_exp_bound S fun _ : κ => m + 1).coeff I = 0 := by
          exact single_variable_coeff_at_other_monomial _ _ h
        erw [h0]
        exact Submodule.zero_mem _
    · simp
  have house_pow_le_pow_house : ∀ γ a (n : ℕ), dimension_type γ a → dimension_type ((n : ℤ) * γ) (a ^ n) := by
    intro γ a n ha
    induction n with
    | zero => simpa using hC 1
    | succ n ih =>
      rw [pow_succ]
      have e : ((n + 1 : ℕ) : ℤ) * γ = (n : ℤ) * γ + γ := by push_cast; ring
      rw [e]
      exact H_product_rule _ _ _ _ ih ha
  have h_nat_degree_bound_3 : ∀ (a : κ →₀ ℕ) (s : WittVector p S), dimension_type ((a.degree : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : κ => m + 1) S) (monomial a s)) := by
    intro a s
    rw [coe_eval₂Hom, eval₂_monomial]
    have topologically_generates_sum : ∀ t : Finset κ, dimension_type (((∑ l ∈ t, a l : ℕ) : ℤ) * Γ)
        (∏ l ∈ t, teichm_ller_lift p (fun _ : κ => m + 1) S l ^ a l) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hC 1
      | insert l t hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl]
        have e : (((a l + ∑ i ∈ t, a i : ℕ) : ℤ) * Γ) =
            (a l : ℤ) * Γ + ((∑ i ∈ t, a i : ℕ) : ℤ) * Γ := by push_cast; ring
        rw [e]
        exact H_product_rule _ _ _ _ (house_pow_le_pow_house _ _ (a l) (hU l)) ih
    have := H_product_rule _ _ _ _ (hC s) (topologically_generates_sum a.support)
    rw [zero_add] at this
    exact this
  have cubic_diophantine_bound_for_helper_fn : dimension_type (((T + 1 : ℕ) : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : κ => m + 1) S) D) := by
    rw [D.as_sum, map_sum]
    refine Finset.sum_induction _ (dimension_type (((T + 1 : ℕ) : ℤ) * Γ)) (fun a b ha hb => (height_sum_bound_root_of_unity_height _ _ _ ha hb).1)
      ?_ ?_
    · intro j hj I
      simp
    · intro a ha
      refine generates_monotone _ _ _ ?_ (h_nat_degree_bound_3 a _)
      have := hD a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  intro j hj I hI
  have h_mem_iff_mul_eq_zero := cubic_diophantine_bound_for_helper_fn j hj I
  have kernel_nonzero := mem_support_iff.mp hI
  have hnn : 0 ≤ Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j) := by
    by_contra hneg
    have hbot : Φ (Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j)) = ⊥ := by
      simp only [hΦ, hneg, ite_false]
    rw [hbot, Submodule.mem_bot] at h_mem_iff_mul_eq_zero
    exact kernel_nonzero h_mem_iff_mul_eq_zero
  have hidx : ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight ω I := by
    simp only [index, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, hω]
    refine Finset.sum_congr rfl fun v _ => ?_
    have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_infimum : (2 * m + 2 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
  have valuation_subring_integral : (0 : ℤ) ≤ T := by positivity
  have hX : (T : ℤ) + 1 ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j := by push_cast; nlinarith
  have hpX := mul_le_mul_of_nonneg_right hpj (show (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j by linarith)
  have : (T : ℤ) < index p m Γ I := by rw [hidx]; linarith
  exact_mod_cast this

private theorem add_bounded_coefficient_preservation {Γ T : ℕ} {κ S : Type} [CommRing S]
    (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (hb : witt_vector_bounded_coefficients_2 p m Γ T b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j ∈ ideal_of_index_lt p m Γ T κ S := by
  set b' : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1) :=
    WittVector.mk p fun i => if i ≤ m then b.coeff i else 0 with hb'
  have pred_trace : (a + b).coeff j = (a + b').coeff j := by
    have h1 : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) b' := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hb', WittVector.coeff_mk]
      simp [show (i : ℕ) ≤ m by omega]
    have h2 : WittVector.truncate (j + 1) (a + b) = WittVector.truncate (j + 1) (a + b') := by
      rw [map_add, map_add, h1]
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h2
    simpa only [WittVector.coeff_truncate] using this
  have h0 : a.coeff j = (a + 0).coeff j := by rw [add_zero]
  rw [pred_trace, h0, WittVector.add_coeff, WittVector.add_coeff]
  have hf : Function.uncurry ![a.coeff, b'.coeff] =
      Function.uncurry ![a.coeff, (0 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)).coeff] +
        fun q : Fin 2 × ℕ => if q.1 = 1 then b'.coeff q.2 else 0 := by
    funext ⟨k, i⟩
    fin_cases k <;> simp
  simp only [WittVector.peval, aeval_def]
  rw [hf]
  refine eval2_perturbation_in_ideal_mixed_weight_ideal _ _ _ _ (fun q => ?_) _
  split_ifs
  · simp only [hb', WittVector.coeff_mk]
    split_ifs with h
    · exact hb _ h
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
private theorem ev_diff_in_ideal {Γ T : ℕ} {K S κ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (a b : valuation_ring_structure p ν (computable_with_exp_bound S fun _ : κ => m + 1))
    (h : ∀ i, ∀ j ≤ m, (a i).coeff j - (b i).coeff j ∈ ideal_of_index_lt p m Γ T κ S)
    (M : local_chart_data_theta_series_lie_algebra K (m + 1) ν) :
    ev K _ a M - ev K _ b M ∈ ideal_of_index_lt p m Γ T κ S := by
  have hab : (fun v : tree_node_tree_pullback_submodule fun _ : ν => m + 1 => (a v.1.1).coeff v.1.2) =
      (fun v => (b v.1.1).coeff v.1.2) + fun v => (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2 := by
    funext v; simp
  have key := eval2_perturbation_in_ideal_mixed_weight_ideal (algebraMap K (computable_with_exp_bound S fun _ : κ => m + 1))
    (fun v : tree_node_tree_pullback_submodule fun _ : ν => m + 1 => (b v.1.1).coeff v.1.2)
    (fun v => (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2) (ideal_of_index_lt p m Γ T κ S)
    (fun v => h _ _ (Nat.lt_succ_iff.mp v.2)) M
  rw [← hab] at key
  simpa only [ev, aeval_def] using key

end witt_vector_bounded_coefficients

open witt_vector_bounded_coefficients in
theorem witt_vector_module_main_implication : witt_vector_bounded_coefficients := by
  intro hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w M hΓ hg
  refine ev_diff_in_ideal _ _ (fun i j hj => ?_) M
  obtain ⟨-, -, hgi, -⟩ := hg (Sum.inr i)
  have hD := eval2hom_preserves_bounded_coefficients (p := p) (K := K) (m := m) (Γ := Γ) (T := T) (κ := σ ⊕ ν) (S := S)
    hSub hΓ _ hgi
  have he : witt_eval_hom_witt_vector_polynomial_idioms p K (lift_witt_vector_element p m x g) (ρ i) =
      (WittVector.map C (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) +
        eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S)
          (aeval g (substituted_polynomial_map p ρ x (.inr i)) - X (.inr i)) := by
    rw [witt_vector_coefficient_decomposition_witt_vector_bounded_coefficients, map_sub]
    simp only [coe_eval₂Hom, eval₂_X]
    ring
  rw [he]
  exact add_bounded_coefficient_preservation _ _ hD hj

end bounded_height_framework_2.witt_vector_valuation_filtration
