import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace evaluation_is_ring_homomorphism

open bounded_height_framework.V.extended_scheme_height_properties

variable {K : Type} [Field K] [Algebra ℂ K] {X : auxiliary_polynomial_system_height_bound_transcendence ℂ K} {P : Fin (X.M + 1) → ℂ}
  {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.local_deriv_bound b)} {ev : center_subring q →ₐ[ℂ] ℂ}

theorem evaluation_well_defined_evaluation_properties (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, maps_to_approximation_maps X r P v ↔ ∃ h : r ∈ center_subring q, ev ⟨r, h⟩ = v) {r : K}
    {u v : ℂ} (hu : maps_to_approximation_maps X r P u) (frame_derivative_formula : maps_to_approximation_maps X r P v) : u = v := by
  obtain ⟨h1, rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 hu
  obtain ⟨h2, rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 frame_derivative_formula
  rfl

theorem valuation_val_mul (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, maps_to_approximation_maps X r P v ↔ ∃ h : r ∈ center_subring q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : maps_to_approximation_maps X r P u) (hs : maps_to_approximation_maps X s P v) : maps_to_approximation_maps X (r * s) P (u * v) := by
  obtain ⟨hr', rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 hs
  exact (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨mul_mem hr' hs', by rw [← map_mul]; rfl⟩

theorem val_add_height_bound_valuation_framework (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, maps_to_approximation_maps X r P v ↔ ∃ h : r ∈ center_subring q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : maps_to_approximation_maps X r P u) (hs : maps_to_approximation_maps X s P v) : maps_to_approximation_maps X (r + s) P (u + v) := by
  obtain ⟨hr', rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 _ _).1 hs
  exact (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨add_mem hr' hs', by rw [← map_add]; rfl⟩

theorem val_preserves_finite_product (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, maps_to_approximation_maps X r P v ↔ ∃ h : r ∈ center_subring q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, maps_to_approximation_maps X (r i) P (v i)) :
    maps_to_approximation_maps X (∏ i ∈ s, r i) P (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨one_mem _, by convert map_one ev⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem val_sum_on_A (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, maps_to_approximation_maps X r P v ↔ ∃ h : r ∈ center_subring q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, maps_to_approximation_maps X (r i) P (v i)) :
    maps_to_approximation_maps X (∑ i ∈ s, r i) P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨zero_mem _, by convert map_zero ev⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact val_add_height_bound_valuation_framework homogeneous_form_eval_diophantine_approximation_main_2 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end evaluation_is_ring_homomorphism

theorem evaluation_is_ring_homomorphism : prop_implication_l_schanuel_main := by
  intro hPi h_approximation_3 h_exists_18 K _ _ X p t b D z U W ψ c y h g hC hg w hw hh hw0
  obtain ⟨hP, hb1, -⟩ := hC.point w hw
  obtain ⟨q, ev, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_approximation_3 ℂ K X (ψ w) b hP (by rw [hb1]; exact one_ne_zero)
  have homogeneous_poly_deriv_at_zero : ∀ l, maps_to_approximation_maps X (D l (wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i)) (ψ w)
      (fderiv ℂ (g l) w (Pi.single l 1)) := fun l =>
    (h_exists_18 K X (p + 1) b D z U W ψ U _ (g l) hC hC.isOpen.1 subset_rfl (hg l)).2 w hw l
  have hz : ∀ i, maps_to_approximation_maps X (z i) (ψ w) (w i) := hC.value w hw
  have hsum := evaluation_is_ring_homomorphism.val_sum_on_A homogeneous_form_eval_diophantine_approximation_main_2 Finset.univ
    (fun l => z l * D l (wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    (fun l => w l * fderiv ℂ (g l) w (Pi.single l 1))
    fun l _ => evaluation_is_ring_homomorphism.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2 (hz l) (homogeneous_poly_deriv_at_zero l)
  have H_product_rule := evaluation_is_ring_homomorphism.valuation_val_mul homogeneous_form_eval_diophantine_approximation_main_2
    (evaluation_is_ring_homomorphism.val_preserves_finite_product homogeneous_form_eval_diophantine_approximation_main_2 Finset.univ z w fun i _ => hz i) hh
  have existence_of_differentiable_determinant_function : ∀ l, D l (∏ i ∈ Finset.univ.erase l, z i) = 0 := by
    intro l
    refine Finset.prod_induction _ (fun x => D l x = 0) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [Derivation.leibniz, ha, ha', smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro i hi
      rw [hC.dual.1 l i]
      simp [(Finset.ne_of_mem_erase hi).symm]
  have fiber_product_construction : ∑ l, z l * D l (wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) =
      (∏ i, z i) * evaluated_atom D c y := by
    rw [← hPi ℂ K p t D z c y hC.dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, existence_of_differentiable_determinant_function l, smul_zero, zero_add, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ l)]
    ring
  rw [fiber_product_construction] at hsum
  have q_exists := evaluation_is_ring_homomorphism.evaluation_well_defined_evaluation_properties homogeneous_form_eval_diophantine_approximation_main_2 hsum H_product_rule
  have kernel_nonzero : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
  have key : ∀ l, fderiv ℂ (g l) w (Pi.single l 1) / proper_subtree l w =
      w l * fderiv ℂ (g l) w (Pi.single l 1) / ∏ i, w i := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ l), proper_subtree]
    have h1 := hw0 l
    have h2 : ∏ i ∈ Finset.univ.erase l, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
    field_simp
  rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.sum_div, q_exists, mul_div_cancel_left₀ _ kernel_nonzero]

end bounded_height_framework.schanuel_main
