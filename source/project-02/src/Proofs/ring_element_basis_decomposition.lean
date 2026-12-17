import Proofs.jacobian_chart_compatibility
import Proofs.hahn_series_base_change_3
import Proofs.power_series_basis_span
import Proofs.curve_point_valuation
import Proofs.affine_linear_avoidance

noncomputable section

open scoped LaurentSeries


namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.ring_element_decomposition_kernel

open coefficient_bundle curve_point_valuation_bounds affine_linear_polynomial

variable {L : Type} [Field L] {g : ℕ}

def curve_gen_to_ring (C : step_function_structure_matrix_step_filtration_foundations L g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem ring_element_decomposition_4g_plus_1 (C : step_function_structure_matrix_step_filtration_foundations L g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    (⟨curve_point_with_extra C t, poly_of_4g1_indices_in_ring t⟩ : C.ring) = curve_gen_to_ring C (4 * g + 1) + ∑ j, ((t j : ℕ) : L) • curve_gen_to_ring C j := by
  apply Subtype.ext
  simp only [curve_point_with_extra, curve_gen_to_ring, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_covering_and_lifting.smul_eq_algebraMap_mul]
  exact (Algebra.smul_def _ _).symm

theorem ring_element_decomposition_4g (C : step_function_structure_matrix_step_filtration_foundations L g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    (⟨curve_point C u, poly_of_4g_indices_in_ring u⟩ : C.ring) = curve_gen_to_ring C (4 * g) + ∑ j, ((u j : ℕ) : L) • curve_gen_to_ring C j := by
  apply Subtype.ext
  simp only [curve_point, curve_gen_to_ring, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_covering_and_lifting.smul_eq_algebraMap_mul]
  exact (Algebra.smul_def _ _).symm

theorem char_difference_in_span {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses) (χ : C.ring →ₐ[L] L) (x : C.ring) :
    x - algebraMap L C.ring (χ x) ∈ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      curve_gen_to_ring C j - algebraMap L C.ring (χ (curve_gen_to_ring C j))) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin L (C.f '' Set.Iic (4 * g + 1)) := power_series_basis_span.ring_is_adjoin_finite_set hC ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine Ideal.subset_span ⟨⟨j, by simp at hj; omega⟩, rfl⟩
  | algebraMap r =>
    have : (⟨algebraMap L L⸨X⸩ r, hx⟩ : C.ring) = algebraMap L C.ring r := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Ideal.zero_mem _
  | add x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := power_series_basis_span.ring_is_adjoin_finite_set hC ▸ hx1
    have hyr : y ∈ C.ring := power_series_basis_span.ring_is_adjoin_finite_set hC ▸ hy1
    have e : (⟨x + y, hx⟩ : C.ring) = ⟨x, hxr⟩ + ⟨y, hyr⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (ihx hxr) (ihy hyr)
  | mul x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := power_series_basis_span.ring_is_adjoin_finite_set hC ▸ hx1
    have hyr : y ∈ C.ring := power_series_basis_span.ring_is_adjoin_finite_set hC ▸ hy1
    have e : (⟨x * y, hx⟩ : C.ring) = ⟨x, hxr⟩ * ⟨y, hyr⟩ := rfl
    have key : (⟨x, hxr⟩ : C.ring) * ⟨y, hyr⟩ - algebraMap L C.ring (χ (⟨x, hxr⟩ * ⟨y, hyr⟩)) =
        (⟨x, hxr⟩ - algebraMap L C.ring (χ ⟨x, hxr⟩)) * ⟨y, hyr⟩ +
          algebraMap L C.ring (χ ⟨x, hxr⟩) * (⟨y, hyr⟩ - algebraMap L C.ring (χ ⟨y, hyr⟩)) := by
      rw [map_mul, map_mul]; ring
    rw [e, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ihx hxr)) (Ideal.mul_mem_left _ _ (ihy hyr))

theorem character_uniqueness_on_basis {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses) {χ χ' : C.ring →ₐ[L] L}
    (h : ∀ j ≤ 4 * g + 1, χ' (curve_gen_to_ring C j) = χ (curve_gen_to_ring C j)) : χ' = χ := by
  ext x
  have hx := char_difference_in_span hC χ x
  have existence_of_differentiable_determinant_function : Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      curve_gen_to_ring C j - algebraMap L C.ring (χ (curve_gen_to_ring C j))) ≤ RingHom.ker χ' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, h j (by omega)]
  have := existence_of_differentiable_determinant_function hx
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem kernel_le_span_of_differences {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses) (χ : C.ring →ₐ[L] L) :
    RingHom.ker χ ≤ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      curve_gen_to_ring C j - algebraMap L C.ring (χ (curve_gen_to_ring C j))) := by
  intro x hx
  have := char_difference_in_span hC χ x
  rwa [RingHom.mem_ker.1 hx, map_zero, sub_zero] at this

theorem kernel_element_modulus_principal {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {x : A}
    (hx : x ∈ RingHom.ker χ) : ∃ c : L, x - algebraMap L A c * y₀ ∈ RingHom.ker χ ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨χ r, ?_⟩
  have hr : r - algebraMap L A (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have e : r * y₀ + b - algebraMap L A (χ r) * y₀ = (r - algebraMap L A (χ r)) * y₀ + b := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ hb
  rw [pow_two]
  exact Ideal.mul_mem_mul hr hy₀

theorem kernel_generator_replacement {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ w : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {k : L}
    (hk : k ≠ 0) (hw : w - algebraMap L A k * y₀ ∈ RingHom.ker χ ^ 2) :
    RingHom.ker χ ≤ Ideal.span {w} ⊔ RingHom.ker χ ^ 2 := by
  intro x hx
  obtain ⟨c, hc⟩ := kernel_element_modulus_principal χ hy₀ h hx
  refine Submodule.mem_sup.2 ⟨algebraMap L A (c / k) * w,
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w), x - algebraMap L A (c / k) * w, ?_, by ring⟩
  have e : x - algebraMap L A (c / k) * w =
      (x - algebraMap L A c * y₀) - algebraMap L A (c / k) * (w - algebraMap L A k * y₀) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hk]
    ring
  rw [e]
  exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _ hw)

theorem valuation_shift_invariance_ring_element_decomposition_kernel {a : ℕ} (ha : 0 < a) {y : L⸨X⸩} (hy : leading_term_at_k a y) (r : L) :
    leading_term_at_k a (y - algebraMap L L⸨X⸩ r) := by
  rw [integral_covering_and_lifting.hahn_algebra_map_single_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.1]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.2 n hn]

theorem valuation_exact_order {a : ℕ} {y : L⸨X⸩} (hy : leading_term_at_k a y) :
    y ≠ 0 ∧ y.order = -(a : ℤ) := by
  have kernel_nonzero : y ≠ 0 := fun h => by
    have h1 := hy.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  refine ⟨kernel_nonzero, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact kernel_nonzero (HahnSeries.coeff_order_eq_zero.1 (hy.2 _ hlt))

theorem integrally_closed_iff_jacobian_nonvanishing [IsAlgClosed L] (hSR : alg_hom_smoothness)
    (h_cond_3 : ideal_integral_closure) {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses) (hg : 0 < g) {N : ℕ}
    (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (h_g_le_n : 4 * g + 1 ≤ N)
    (F : (Fin (4 * g + 1) → Fin (N + 1)) → (Fin (4 * g) → Fin (N + 1)) → MvPolynomial (Fin 2) L)
    (hF : ∀ t u, bivariate_vanishing_with_weighted_degree_bound (4 * g + 1) (4 * g) (curve_point_with_extra C t) (curve_point C u) (F t u)) :
    IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ t u,
      MvPolynomial.eval ![χ ⟨curve_point_with_extra C t, poly_of_4g1_indices_in_ring t⟩, χ ⟨curve_point C u, poly_of_4g_indices_in_ring u⟩]
        (MvPolynomial.pderiv 1 (F t u)) ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := (h_cond_3 g).1 L C hC
  have hcop : (4 * g + 1).Coprime (4 * g) := by simp
  have hSR' := fun t u => hSR L g (4 * g + 1) (4 * g) C ⟨curve_point_with_extra C t, poly_of_4g1_indices_in_ring t⟩ ⟨curve_point C u, poly_of_4g_indices_in_ring u⟩
    (F t u) hC (by omega) (by omega) hcop (poly_4g1_has_valuation_bound hC t) (poly_4g_has_valuation_bound hC u) (hF t u)
  constructor
  swap
  · intro h
    refine h1.2 fun χ => ?_
    obtain ⟨t, u, htu⟩ := h χ
    obtain ⟨-, hk⟩ := ((hSR' t u).2 χ).1 htu
    exact ⟨_, by simp [RingHom.mem_ker], hk⟩
  intro destructured_hyp χ
  obtain ⟨y₀, hy₀, existence_of_differentiable_determinant_function⟩ := h1.1 destructured_hyp χ
  set e : ℕ → C.ring := fun j => curve_gen_to_ring C j - algebraMap L C.ring (χ (curve_gen_to_ring C j)) with e_def
  have he : ∀ j, e j ∈ RingHom.ker χ := fun j => by simp [e, RingHom.mem_ker]
  choose c hc using fun j => kernel_element_modulus_principal χ hy₀ existence_of_differentiable_determinant_function (he j)
  have hc0 : ∃ j ≤ 4 * g + 1, c j ≠ 0 := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    apply h2 χ
    refine (kernel_le_span_of_differences hC χ).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hc j
    rw [cubic_diophantine_bound_for_helper_fn j (by omega), map_zero, zero_mul, sub_zero] at this
    exact this
  obtain ⟨t, ht⟩ := schwartz_lemma_style_avoidance (ι := Unit) hN {()} (by rw [Finset.card_singleton]; omega) (fun _ => c (4 * g + 1))
    (fun _ j => c j) (by
      intro _ _
      by_cases h : c (4 * g + 1) = 0
      · right
        obtain ⟨j, hj, hcj⟩ := hc0
        have hj' : j < 4 * g + 1 := lt_of_le_of_ne hj (by rintro rfl; exact hcj h)
        intro frame_derivative_formula
        exact hcj (congrFun frame_derivative_formula ⟨j, hj'⟩)
      · exact Or.inl h)
  have hk := ht () (Finset.mem_singleton_self _)
  set k := c (4 * g + 1) + ∑ j : Fin (4 * g + 1), c j * ((t j : ℕ) : L) with k_def_2
  set y : C.ring := ⟨curve_point_with_extra C t, poly_of_4g1_indices_in_ring t⟩ with h_y_def_5
  set w := y - algebraMap L C.ring (χ y) with h_w_def
  have complex_sign_to_zmod2 : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ' (curve_gen_to_ring C (4 * g + 1)) +
      ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (curve_gen_to_ring C j) := by
    intro χ'
    rw [h_y_def_5, ring_element_decomposition_4g_plus_1, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hwe : w - algebraMap L C.ring k * y₀ = (e (4 * g + 1) - algebraMap L C.ring (c (4 * g + 1)) * y₀) +
      ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) := by
    have hsum : ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) =
        ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j -
          (∑ j : Fin (4 * g + 1), algebraMap L C.ring (c j * ((t j : ℕ) : L))) * y₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hwy : w = e (4 * g + 1) + ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j := by
      rw [h_w_def, complex_sign_to_zmod2 χ, h_y_def_5, ring_element_decomposition_4g_plus_1]
      simp only [e, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hwy, k_def_2, map_add, map_sum]
    ring
  have hw : w - algebraMap L C.ring k * y₀ ∈ RingHom.ker χ ^ 2 := by
    rw [hwe]
    exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))
  have h_kernel_replacement := kernel_generator_replacement χ hy₀ existence_of_differentiable_determinant_function hk hw
  obtain ⟨hw1, exists_lift_with_decomposition⟩ := valuation_exact_order
    (valuation_shift_invariance_ring_element_decomposition_kernel (by omega) (poly_4g1_has_valuation_bound hC t) (χ y))
  have w_ne_zero : w ≠ 0 := fun h => hw1 (congrArg Subtype.val h)
  have hQ := h3 (4 * g + 1) w w_ne_zero exists_lift_with_decomposition
  have h_finite_chars : {χ' : C.ring →ₐ[L] L | χ' w = 0}.Finite := Set.finite_of_encard_le_coe hQ
  set s := h_finite_chars.toFinset.erase χ with h_s_def
  have hs : s.card ≤ N := by
    have h4 : h_finite_chars.toFinset.card ≤ 4 * g + 1 := by
      rw [h_finite_chars.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    calc s.card ≤ h_finite_chars.toFinset.card := Finset.card_erase_le
      _ ≤ N := by omega
  have h_val_ext_2 : ∀ χ' : C.ring →ₐ[L] L, χ' w = χ' y - χ y := by
    intro χ'
    rw [h_w_def, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have h_char_bound : ∀ (u : Fin (4 * g) → Fin (N + 1)) (χ' : C.ring →ₐ[L] L),
      χ' ⟨curve_point C u, poly_of_4g_indices_in_ring u⟩ = χ' (curve_gen_to_ring C (4 * g)) +
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (curve_gen_to_ring C j) := by
    intro u χ'
    rw [ring_element_decomposition_4g, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (C.ring →ₐ[L] L) → ℕ → L := fun χ' j => χ' (curve_gen_to_ring C j) - χ (curve_gen_to_ring C j) with d_finrank
  obtain ⟨u, hu⟩ := schwartz_lemma_style_avoidance hN s hs (fun χ' => d χ' (4 * g)) (fun χ' j => d χ' j) (by
    intro χ' hχ'
    by_contra! house_zero_eq_zero_house_function_and_theta_polynomials
    obtain ⟨h4, frame_derivative_formula⟩ := house_zero_eq_zero_house_function_and_theta_polynomials
    obtain ⟨kernel_nonzero, hmem⟩ := Finset.mem_erase.1 hχ'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_val_ext_2, sub_eq_zero] at hmem
    apply kernel_nonzero
    have ideal_restriction_norm_bound : ∀ j ≤ 4 * g, χ' (curve_gen_to_ring C j) = χ (curve_gen_to_ring C j) := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · have := congrFun frame_derivative_formula ⟨j, hj⟩
        simpa [d, sub_eq_zero] using this
      · simpa [d, sub_eq_zero] using h4
    apply character_uniqueness_on_basis hC
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact ideal_restriction_norm_bound j (by omega)
    · rw [complex_sign_to_zmod2 χ', complex_sign_to_zmod2 χ] at hmem
      have hsum : ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (curve_gen_to_ring C j) =
          ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ (curve_gen_to_ring C j) :=
        Finset.sum_congr rfl fun j _ => by rw [ideal_restriction_norm_bound j (by omega)]
      rw [hsum] at hmem
      exact add_right_cancel hmem)
  have huniq : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ y →
      χ' ⟨curve_point C u, poly_of_4g_indices_in_ring u⟩ = χ ⟨curve_point C u, poly_of_4g_indices_in_ring u⟩ → χ' = χ := by
    intro χ' hy' hz'
    by_contra kernel_nonzero
    have hmem : χ' ∈ s := Finset.mem_erase.2 ⟨kernel_nonzero, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_val_ext_2, hy', sub_self]⟩
    apply hu χ' hmem
    rw [h_char_bound u χ', h_char_bound u χ] at hz'
    have hsum : ∑ j : Fin (4 * g), (χ' (curve_gen_to_ring C j) - χ (curve_gen_to_ring C j)) * ((u j : ℕ) : L) =
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (curve_gen_to_ring C j) -
          ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ (curve_gen_to_ring C j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show χ' (curve_gen_to_ring C (4 * g)) - χ (curve_gen_to_ring C (4 * g)) +
      ∑ j : Fin (4 * g), (χ' (curve_gen_to_ring C j) - χ (curve_gen_to_ring C j)) * ((u j : ℕ) : L) = 0
    rw [hsum]
    linear_combination hz'
  exact ⟨t, u, ((hSR' t u).2 χ).2 ⟨huniq, h_kernel_replacement⟩⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.ring_element_decomposition_kernel
