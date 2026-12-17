module
public import Proofs.witt_vector_filtration_6
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def bounded_height_framework.height_bound_implications.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem filter_monotone_in_gamma {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hP a ha).trans h

theorem C_c_mem_one_zero {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [degree_2]

def scaled_filter_def {ι : Type} (τ : ι → ℝ) (u : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (local_chart_data_theta_series_lie_algebra K n ι) where
  F x := (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact C_c_mem_one_zero p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mem_set_mul_add_grade ha hb

theorem scaled_filter_monotone {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (scaled_filter_def p K n τ u).F := by
  intro x y hxy P hP
  exact filter_monotone_in_gamma p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem algebra_map_in_scaled_filter_zero {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (local_chart_data_theta_series_lie_algebra K n ι) r ∈ (scaled_filter_def p K n τ u).F 0 := by
  show algebraMap K (local_chart_data_theta_series_lie_algebra K n ι) r ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact C_c_mem_one_zero p K τ r

theorem witt_vector_coefficient_bound_witt_vector_filtration_and_weighted_graded {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (teichm_ller_lift p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (teichm_ller_lift p (fun _ : ι => n) K l).coeff j ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (teichm_ller_lift p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) by simp [teichm_ller_lift, hjn]; rfl]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => n => τ v.1.1 * dvd_map p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem filter_preserves_polynomial_evaluation {σ S : Type} [CommRing S] [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun a ha => ?_
  have H_product_rule : ∀ s : Finset σ, valuation_weight_filtration.coeff_in_filter_scaled Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).of_equality (by push_cast; ring)
  refine ((valuation_weight_filtration.coeff_in_filter_scaled.ring_hom_agreement_on_vanishing_elements hK (P.coeff a)).mul (H_product_rule a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem complexity_bound_B : schwartz_lemma_statement := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := scaled_filter_monotone p K n (ι := α ⊕ β) τ hu
  have hK := algebra_map_in_scaled_filter_zero p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (teichm_ller_lift p (fun _ : α ⊕ β => n) K l) :=
    fun l => witt_vector_coefficient_bound_witt_vector_filtration_and_weighted_graded p K n (fun l => (hτ l).2) l hj
  have hD : valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (witt_vector_inl_embedding p K n (β := β) den) :=
    filter_preserves_polynomial_evaluation p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => filter_preserves_polynomial_evaluation p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (witt_vector_inl_embedding p K n (β := β) den).coeff j ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show valuation_weight_filtration.coeff_in_filter_scaled _ _ j (witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)) den *
        teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inr l) -
        witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact valuation_weight_filtration.coeff_in_filter_scaled.add ((hD.mul (huni (.inr l))).of_equality (by ring)) ((hW l).neg_2.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end bounded_height_framework.height_bound_implications.principal_element_conditions
