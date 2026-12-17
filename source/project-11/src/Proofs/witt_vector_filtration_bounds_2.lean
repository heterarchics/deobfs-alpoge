import Proofs.bounded_weight_finset
import Proofs.graded_ring_filtration

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section h_section_3

omit [CharP K p] in
private theorem p_power_scaling_identity (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem witt_vector_coefficient_membership_witt_vector_filtered_ring {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (number_field_height_closure.witt_polynomial_ring K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_filter_by_scaled_valuation p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (witt_frobenius_factor n D) := by
  refine frobenius_factor_verschiebung n fun i hi => ?_
  rw [graded_filter_membership_iff, p_power_scaling_identity hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem scaled_coefficient_membership {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : number_field_height_closure.witt_polynomial_ring K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (graded_filter_by_scaled_valuation p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [graded_filter_membership_iff, p_power_scaling_identity (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem witt_vector_transform_coefficient_bound {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (number_field_height_closure.witt_polynomial_ring K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (witt_frobenius_factor n D).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  scaled_coefficient_membership hj
    (witt_vector_coefficient_membership_witt_vector_filtered_ring (by omega) hD j (by omega))

omit [CharP K p] in
theorem neg_trunc_coeff_bound {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (number_field_height_closure.witt_polynomial_ring K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-witt_frobenius_factor n D).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  scaled_coefficient_membership hj
    ((witt_vector_coefficient_membership_witt_vector_filtered_ring (by omega) hD).tag_negate j (by omega))

end h_section_3

section Relations

omit [CharP K p] in
private theorem filtration_element_membership {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_filter_by_scaled_valuation p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (teichm_ller_lift p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (teichm_ller_lift p (fun _ : ι => n) K l).coeff j = X v := variable_filtration_witt_coefficient.coeff_of_witt_poly v
  rw [graded_filter_membership_iff, hX]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [field_extension_degree, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem algebraMap_in_filtration_zero_witt_vector_filtered_ring {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (number_field_height_closure.witt_polynomial_ring K n ι) r ∈ (graded_filter_by_scaled_valuation p K n τ u).F 0 := by
  rw [graded_filter_membership_iff, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact constant_in_valuation_filter r le_rfl

omit [CharP K p] in
private theorem monotone_filtration_preserves_evaluation {σ S : Type} [CommRing S] [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ e m (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x P) := by
  rw [number_field_height_closure.witt_eval_hom_number_field_height_closure, coe_eval₂Hom, eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
  refine ((valuation_weight_filtration.coeff_in_filter_scaled.card_le_pow_self hK (P.coeff a)).mul (frobenius_product _ x a fun i _ => hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem filtration_coeff_transfer {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : number_field_height_closure.witt_polynomial_ring K n ι}
    (h : A ∈ (graded_filter_by_scaled_valuation p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [graded_filter_membership_iff] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem denominator_coeff_bound (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (witt_vector_of_denominator p K n (β := β) den).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  filtration_coeff_transfer (Int.cast_natCast c)
    (monotone_filtration_preserves_evaluation (graded_filter_monotone τ (by positivity)) (algebraMap_in_filtration_zero_witt_vector_filtered_ring τ _)
      (fun a => filtration_element_membership (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem numerator_coeff_bound (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (number_field_height_closure.witt_poly_element p K n den num l).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (graded_filter_by_scaled_valuation p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    graded_filter_monotone τ (by positivity)
  have huni : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_filter_by_scaled_valuation p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (teichm_ller_lift p (fun _ : α ⊕ β => n) K l) := fun l =>
    filtration_element_membership (fun l => (hτ l).2) l hj
  have hK := algebraMap_in_filtration_zero_witt_vector_filtered_ring (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have den_le_n := monotone_filtration_preserves_evaluation hΦ hK (fun a => huni (.inl a)) hden
  have eval_split_eq_aeval := monotone_filtration_preserves_evaluation hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : valuation_weight_filtration.coeff_in_filter_scaled (graded_filter_by_scaled_valuation p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (number_field_height_closure.witt_poly_element p K n den num l) := by
    simp only [number_field_height_closure.witt_poly_element, sub_eq_add_neg]
    exact (den_le_n.mul (huni (.inr l))).add (eval_split_eq_aeval.tag_negate.mono hΦ (by omega))
  exact filtration_coeff_transfer (by norm_num) (hrel j le_rfl)

end Relations

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
