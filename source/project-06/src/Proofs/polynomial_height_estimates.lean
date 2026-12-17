module
public import Proofs.teichmuller_lift_construction
public import Proofs.beta_polynomial_construction
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_l1_norm_height
public import Proofs.ball_containment_tower
public import Proofs.polynomial_coefficient_sums

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.height_bound_assembly.beta_polynomial_construction
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)
open bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.ball_containment_and_tower_bounds (integrality_degree_monotone_polynomial_homogenization_lift product_degree_bound_homogenization_degree_bounds_2 pow_bounded_complexity_framework)
open bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.auxiliary_singularity_bound (degree_bound_rename_injective)

namespace polynomial_height_degree_bounds
open Polynomial

variable {σ : Type}

theorem zero_has_property (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := by
  simp [main_estimates_and_descent]

theorem one_has_property : main_estimates_and_descent 0 (1 : MvPolynomial σ ℤ) := by
  simp [main_estimates_and_descent, MvPolynomial.support_one]

theorem mvpoly_variable_satisfies (i : σ) : main_estimates_and_descent 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simp [main_estimates_and_descent, MvPolynomial.support_X, MvPolynomial.totalDegree_X]

theorem property_monotone_in_degree_mv_poly_degree_monotonicity {a b : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hP : bounded_univariate_poly_of_mv a P) :
    bounded_univariate_poly_of_mv b P :=
  ⟨hP.1.trans h, fun k => integrality_degree_monotone_polynomial_homogenization_lift h (hP.2 k)⟩

theorem height_of_finite_sum {a c N : ℕ} (f : ℕ → MvPolynomial σ ℤ) (hf : ∀ i, main_estimates_and_descent a (f i)) (hN : N + 1 ≤ 2 ^ c) :
    main_estimates_and_descent (a + c) (∑ i ∈ Finset.range (N + 1), f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).1.trans (by omega)), ?_⟩
  refine (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_finset_sum_le _ f).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (f i) ≤ ∑ _i ∈ Finset.range (N + 1), 2 ^ a :=
        Finset.sum_le_sum fun i _ => (hf i).2
    _ = (N + 1) * 2 ^ a := by simp
    _ ≤ 2 ^ c * 2 ^ a := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (a + c) := by rw [pow_add, mul_comm]

theorem optionEquivLeft_mul_height {a b : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : bounded_univariate_poly_of_mv a P)
    (hQ : bounded_univariate_poly_of_mv b Q) : bounded_univariate_poly_of_mv (2 * a + b) (P * Q) := by
  refine ⟨(natDegree_mul_le).trans (by have := hP.1; have := hQ.1; omega), fun k => ?_⟩
  have hsum : (P * Q).coeff k = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (if i ≤ k then Q.coeff (k - i) else 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine integrality_degree_monotone_polynomial_homogenization_lift (by omega) (height_of_finite_sum (a := a + b) (c := a) _ (fun i => ?_) ?_)
  · split_ifs
    · exact product_degree_bound_homogenization_degree_bounds_2 (hP.2 i) (hQ.2 _)
    · rw [mul_zero]; exact zero_has_property _
  · exact (Nat.succ_le_succ hP.1).trans (Nat.lt_two_pow_self)

theorem height_of_power {a : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (hP : bounded_univariate_poly_of_mv a P) (k : ℕ) :
    bounded_univariate_poly_of_mv (k * (2 * a)) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact integrality_degree_monotone_polynomial_homogenization_lift (Nat.zero_le _) one_has_property
    · exact zero_has_property _
  | succ k ih =>
    rw [pow_succ']
    exact property_monotone_in_degree_mv_poly_degree_monotonicity (le_of_eq (by ring)) (optionEquivLeft_mul_height hP ih)

theorem height_of_scalar_mul_polynomial {a b : ℕ} {c : MvPolynomial σ ℤ} {P : Polynomial (MvPolynomial σ ℤ)} (hc : main_estimates_and_descent a c)
    (hP : bounded_univariate_poly_of_mv b P) : bounded_univariate_poly_of_mv (a + b) (C c * P) :=
  ⟨natDegree_C_mul_le c P |>.trans (hP.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [coeff_C_mul]; exact product_degree_bound_homogenization_degree_bounds_2 hc (hP.2 k)⟩


variable {γ Φ B : Type} {s : ℕ}

theorem height_preserved_under_reindexing {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (h : main_estimates_and_descent g q) : main_estimates_and_descent g (extend_polynomial q) :=
  degree_bound_rename_injective _ h

theorem height_preserved_under_polynomial_map {g : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : bounded_univariate_poly_of_mv g q) :
    bounded_univariate_poly_of_mv g (q.map extend_polynomial) :=
  ⟨natDegree_map_le.trans h.1, fun k => by rw [coeff_map]; exact height_preserved_under_reindexing (h.2 k)⟩

theorem height_one_of_special_element (j : Bool) : main_estimates_and_descent 1 (bool_variable_polynomial (γ := γ) (s := s) j) :=
  mvpoly_variable_satisfies _

theorem degree_bound_linear_combination {g : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : main_estimates_and_descent g dl) (a b : ℕ) :
    main_estimates_and_descent (a * g + 2 * (b + 1)) (index_one_index_type_constructors_3 dl a b) :=
  integrality_degree_monotone_polynomial_homogenization_lift (le_of_eq (by ring))
    (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (height_preserved_under_reindexing hdl) a) (pow_bounded_complexity_framework (product_degree_bound_homogenization_degree_bounds_2 (height_one_of_special_element false) (height_one_of_special_element true)) (b + 1)))

theorem degree_bound_extended_construction {g p t : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : main_estimates_and_descent g dl) {a b k : ℕ} (j : Bool)
    {z : ℤ} {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)} (hP : bounded_univariate_poly_of_mv p P)
    (ht : ((b : ℤ) + 1 + z).toNat ≤ t) : bounded_univariate_poly_of_mv (a * g + (b + 1) + t + p) (index_zero_index_type_constructors_3 dl a b k j z P) := by
  have hc : main_estimates_and_descent ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1)
      (extend_polynomial dl ^ (a - k) * bool_variable_polynomial (!j) ^ (b + 1) * bool_variable_polynomial j ^ ((b : ℤ) + 1 + z).toNat) :=
    product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (height_preserved_under_reindexing hdl) (a - k)) (pow_bounded_complexity_framework (height_one_of_special_element _) (b + 1)))
      (pow_bounded_complexity_framework (height_one_of_special_element j) _)
  have hak : (a - k) * g ≤ a * g := Nat.mul_le_mul_right _ (Nat.sub_le a k)
  exact property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) (height_of_scalar_mul_polynomial hc hP)

theorem constant_polynomial_degree_zero_polynomial_height_degree_bounds : bounded_univariate_poly_of_mv 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  simpa using height_of_power (a := 0) (P := (1 : Polynomial (MvPolynomial σ ℤ))) ⟨by simp, fun k => by
    rw [coeff_one]; split_ifs
    · exact one_has_property
    · exact zero_has_property _⟩ 0


theorem degree_bound_model_element [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B} (hM : system_size_bound g 𝓜)
    (f : Φ) : bounded_univariate_poly_of_mv g (mapped_model_polynomial 𝓜 f) :=
  height_preserved_under_polynomial_map (hM.2.2.2.1 f)

theorem degree_bound_with_kappa [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B}
    (hM : system_size_bound g 𝓜) {κ : combinatorial_data_structure Φ B s} (hκ : bounded_coefficient_property_teichmuller_lift_construction g κ) (a b : ℕ) (i : tower_data_probabilistic_independence_bounds Φ s) :
    bounded_univariate_poly_of_mv (a * g + (b + 1) + (b + 2 + 2 * g) + 3 * g) (case_defined_polynomial_family 𝓜 a b κ i) := by
  rcases i with (_ | f) | (_ | i) | i
  · exact degree_bound_extended_construction hM.2.1 _ (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) (degree_bound_model_element hM _)) (by omega)
  · exact degree_bound_extended_construction hM.2.1 _ (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega)
      (optionEquivLeft_mul_height (degree_bound_model_element hM f) (degree_bound_model_element hM _))) (by omega)
  · exact degree_bound_extended_construction hM.2.1 _ (property_monotone_in_degree_mv_poly_degree_monotonicity (Nat.zero_le _) constant_polynomial_degree_zero_polynomial_height_degree_bounds) (by omega)
  · have := hκ.1 i
    exact degree_bound_extended_construction hM.2.1 _ (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) (degree_bound_model_element hM _)) (by omega)
  · have := hκ.1 i
    have := hκ.2
    exact degree_bound_extended_construction hM.2.1 _ (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) (degree_bound_model_element hM _)) (by omega)

theorem degree_bound_with_l_D_kappa [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B}
    (hM : system_size_bound g 𝓜) (κ : combinatorial_data_structure Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (a b : ℕ) :
    bounded_univariate_poly_of_mv (a * g + (b + 1) + (b + 2 + 2 * g) + 6 * g * g) (def_beta_polynomial 𝓜 l D a b κ) := by
  have hP := optionEquivLeft_mul_height (height_of_power (degree_bound_model_element hM (𝓜.lattice_elem_from_scalars κ.frame)) l)
    (height_of_power (degree_bound_model_element hM κ.top) D)
  have hlg := Nat.mul_le_mul_right (2 * g) hl
  have h_valuation_bound_3 := Nat.mul_le_mul_right (2 * g) hD
  exact degree_bound_extended_construction hM.2.1 _ (property_monotone_in_degree_mv_poly_degree_monotonicity (by nlinarith) hP) (by omega)

theorem cardinality_bound_kappa_family {φ : Type} [Fintype φ] {κ : φ → combinatorial_data_structure Φ B s} {g : ℕ} (hs : s ≤ g) (hφ : card φ ≤ g)
    (hκ : ∀ f, bounded_coefficient_property_teichmuller_lift_construction g (κ f)) : def_total_weight κ ≤ g * (g * g + g) := by
  have hf : ∀ f, ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ g * g + g := fun f => by
    have h1 : ∑ i, ((κ f).e i).natAbs ≤ ∑ _i : Fin s, g := Finset.sum_le_sum fun i _ => (hκ f).1 i
    have h2 : s * g ≤ g * g := Nat.mul_le_mul_right _ hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := (hκ f).2
    omega
  calc def_total_weight κ ≤ ∑ _f : φ, (g * g + g) := Finset.sum_le_sum fun f _ => hf f
    _ = card φ * (g * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul_right _ hφ

def combined_degree_formula (g a b : ℕ) : ℕ := a * g + 2 * (b + 1) + (b + 2 + 2 * g) + 6 * g * g + 3 * g

theorem degree_bound_full_construction [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B} (hM : system_size_bound g 𝓜)
    {φ : Type} [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (hκ : ∀ f, bounded_coefficient_property_teichmuller_lift_construction g (κ f)) :
    is_good_parameter (combined_degree_formula g (l + D + 2) (def_total_weight κ)) (def_structured_instance 𝓜 κ l D) := by
  unfold combined_degree_formula
  refine ⟨integrality_degree_monotone_polynomial_homogenization_lift (by nlinarith) (degree_bound_linear_combination hM.2.1 _ _),
    property_monotone_in_degree_mv_poly_degree_monotonicity (by nlinarith) (height_preserved_under_polynomial_map hM.2.2.1),
    fun f i => property_monotone_in_degree_mv_poly_degree_monotonicity (by nlinarith) (degree_bound_with_kappa hM (hκ f) _ _ i),
    fun f => property_monotone_in_degree_mv_poly_degree_monotonicity (by nlinarith) (degree_bound_with_l_D_kappa hM (κ f) hl hD _ _)⟩

theorem degree_bound_dominated_by_iterated_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g a b : ℕ} (ha : a ≤ g + 2) (hb : b ≤ g * (g * g + g)) :
    combined_degree_formula g a b ≤ G (G g) := by
  have h1 : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 := hG.2 (G g)
  have h_sum_le_tower := Nat.mul_le_mul_right g ha
  have h3 : combined_degree_formula g a b ≤ 4 * ((g + 2) ^ 2 * (g + 2)) := by unfold combined_degree_formula; nlinarith
  have h4 : (g + 2) ^ 2 * (g + 2) ≤ G g * G g := Nat.mul_le_mul h1 (by nlinarith)
  have h5 : G g + 2 ≤ (G g + 2) ^ G g := Nat.le_self_pow (by nlinarith) _
  have reduction_coordinate_height_dichotomy : G g * G g ≤ (G g + 2) ^ 2 := by nlinarith
  rw [pow_add] at h2
  calc combined_degree_formula g a b ≤ 4 * (G g * G g) := h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ (G g + 2) ^ G g * (G g + 2) ^ 2 := Nat.mul_le_mul (by nlinarith) reduction_coordinate_height_dichotomy
    _ ≤ G (G g) := h2


end polynomial_height_degree_bounds

open polynomial_height_degree_bounds in
theorem main_result_teichmuller_lift_construction_2 : polynomial_height_degree_bounds := by
  intro G G' hL γ Φ B _ _ _ s 𝓜 φ _ κ l D g hM hg hκ
  refine ⟨def_structured_instance 𝓜 κ l D, ?_, ?_, ?_, ?_⟩
  · have hb : def_total_weight κ ≤ g * (g * g + g) := cardinality_bound_kappa_family (by have := hM.1; omega) (by omega) hκ
    have hle : combined_degree_formula g (l + D + 2) (def_total_weight κ) ≤ G' g :=
      Lift.le hL (i := 2) (degree_bound_dominated_by_iterated_G hL.1 (by omega) hb) (by norm_num)
    obtain ⟨h1, h2, h3, h4⟩ := degree_bound_full_construction hM κ (l := l) (D := D) (by omega) (by omega) hκ
    exact ⟨integrality_degree_monotone_polynomial_homogenization_lift hle h1, property_monotone_in_degree_mv_poly_degree_monotonicity hle h2, fun f i => property_monotone_in_degree_mv_poly_degree_monotonicity hle (h3 f i),
      fun f => property_monotone_in_degree_mv_poly_degree_monotonicity hle (h4 f)⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show ring_hom_from_pq c x (index_one_index_type_constructors_3 _ _ _) = 0
      rw [thm_eval_beta_polynomial_construction_2, h, zero_pow (by omega), zero_mul])
    have hW' : poly_eval_via_split_hom c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← thm_eval_map_compat]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * poly_eval_via_split_hom c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show poly_eval_via_split_hom c x Θ (Polynomial.derivative (𝓜.W.map extend_polynomial)) ≠ 0
    rw [Polynomial.derivative_map, thm_eval_map_compat]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW morphism_evaluation_at_points hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have h_dual_deriv_2 : IsUnit (ring_hom_from_pq c' x (def_structured_instance 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_is_unit_4 := h_dual_deriv_2
    change IsUnit (ring_hom_from_pq c' x (index_one_index_type_constructors_3 _ _ _)) at h_is_unit_4
    rw [thm_eval_beta_polynomial_construction_2, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at h_is_unit_4
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_is_unit_4
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have boolean_component_weight : ∀ f, ring_hom_from_pq c' (x ∘ Sum.inl) 𝓜.dl * v f = poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← thm_eval_map_compat]; exact hW
    have hZ' : Z = (κ f).sub_fin_succ 𝓜 v u := funext fun i => h_dual_deriv_2.mul_left_cancel ((morphism_evaluation_at_points i).trans
      (thm_eval_beta_polynomial_construction_5 𝓜 boolean_component_weight u hx (κ f) (by omega) (thm_exponent_bound κ f) i))
    have hβ' : β = (κ f).power_param 𝓜 l D v u := h_dual_deriv_2.mul_left_cancel (hβ.trans
      (thm_eval_beta 𝓜 boolean_component_weight u hx (κ f) (by omega) (thm_norm_bound κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' boolean_component_weight
  · intro F _ c t ϑ v u hdl hW boolean_component_weight x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl * v f = poly_eval_via_split_hom c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact boolean_component_weight
    have hD : ring_hom_from_pq c x (def_structured_instance 𝓜 κ l D).D ≠ 0 := by
      show ring_hom_from_pq c x (index_one_index_type_constructors_3 _ _ _) ≠ 0
      rw [thm_eval_beta_polynomial_construction_2, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show poly_eval_via_split_hom c x ϑ (𝓜.W.map extend_polynomial) = 0
      rw [thm_eval_map_compat]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact thm_eval_beta_polynomial_construction_5 𝓜 hv' u hx (κ f) (by omega) (thm_exponent_bound κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact thm_eval_beta 𝓜 hv' u hx (κ f) (by omega) (thm_norm_bound κ f)

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
