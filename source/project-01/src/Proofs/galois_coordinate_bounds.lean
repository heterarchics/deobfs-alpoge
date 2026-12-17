import Mathlib
import Proofs.hecke_algebraicity_finiteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C

namespace polynomial_erase_product

theorem exists_n_with_property (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.j_condition_lattice_pair_exists) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : pairwise_separation_condition x i k) :
    ∃ N : ℕ, root_coefficient_relations N x i k := by
  unfold pairwise_separation_condition at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN, hm⟩ := (left_kernel_of_one_minus_eps _).1 h
    exact ⟨N, hm, fun _ => hN⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, hN, fun h' => (hik h').elim⟩

theorem set_monotone_in_radius_abc_galois_coordinate_bounds {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) {X Y : ℝ} (h : X ≤ Y) :
    bounded_separated_set p i k i' k' X ⊆ bounded_separated_set p i k i' k' Y := by
  rintro x ⟨hx, N, N', h1, h2, r1, r2⟩
  exact ⟨hx, N, N', h1.trans h, h2.trans h, r1, r2⟩

theorem galois_action_preserves_set (hG : abc_analytic_foundation.G.refinement_with_imaginary_split) {L : Type} [Field L] [Algebra L ℂ] {K : Type} [Field K]
    [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complex_affine_variety p, (fun a => σ (x a)) ∈ complex_affine_variety p) (σ : ℂ →ₐ[L] ℂ) {X : ℝ}
    {x : Fin n → ℂ} (hx : x ∈ bounded_separated_set p i k i' k' X) :
    (fun a => σ (x a)) ∈ bounded_separated_set p i k i' k' X := by
  obtain ⟨hV, N, N', h1, h2, r1, r2⟩ := hx
  exact ⟨hσ σ x hV, N, N', h1, h2, ⟨hG σ.toRingHom N _ _ r1.1, r1.2⟩,
    ⟨hG σ.toRingHom N' _ _ r2.1, r2.2⟩⟩

theorem coordinates_are_algebraic (spectrum_map_comp_4 : zero_sum_existence) (hG : abc_analytic_foundation.G.refinement_with_imaginary_split) {L : Type} [Field L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complex_affine_variety p, (fun a => σ (x a)) ∈ complex_affine_variety p) {X : ℝ}
    (hfin : (bounded_separated_set p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ bounded_separated_set p i k i' k' X)
    (a : Fin n) : IsAlgebraic L (x a) := by
  by_contra pred_trace
  choose σ sigma_a_def using fun m : ℤ => spectrum_map_comp_4 L (x a) pred_trace m
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℤ => fun b => σ m (x b)) ?_
    (fun m => galois_action_preserves_set hG hσ (σ m) hx)) hfin
  intro m m' h
  have h1 := congrFun h a
  simp only [sigma_a_def] at h1
  exact_mod_cast add_left_cancel h1

theorem nat_exp_growth_bound (h_min_spec : germ_at_zero) (hG : abc_analytic_foundation.G.refinement_with_imaginary_split) {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complex_affine_variety p, (fun a => σ (x a)) ∈ complex_affine_variety p) {X : ℝ}
    (hfin : (bounded_separated_set p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ bounded_separated_set p i k i' k' X)
    [FiniteDimensional L (IntermediateField.adjoin L (Set.range x))] :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      (bounded_separated_set p i k i' k' X).ncard := by
  set F := IntermediateField.adjoin L (Set.range x) with hF
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  haveI := hfin.to_subtype
  have hmem : ∀ a, x a ∈ F := fun a => IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
  let φ : (F →ₐ[L] ℂ) → bounded_separated_set p i k i' k' X := fun ι => ⟨fun a => ι ⟨x a, hmem a⟩, by
      obtain ⟨σ, sigma_exists_2⟩ := h_min_spec.1 L F F.val ι
      have he : (fun a => ι ⟨x a, hmem a⟩) = fun a => σ (x a) := by
        funext a
        rw [← sigma_exists_2]
        rfl
      rw [he]
      exact galois_action_preserves_set hG hσ σ hx⟩
  have hinj : Function.Injective φ := by
    intro ι ι' h
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨a, rfl⟩
    exact congrFun (congrArg Subtype.val h) a
  rw [← AlgHom.card L F ℂ, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

set_option synthInstance.maxHeartbeats 200000 in
theorem defect_le_self_pairing {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (F : IntermediateField K0 ℂ) [FiniteDimensional K0 F] (y : ℂ) (hy : y ∈ F) :
    IsAlgebraic E y ∧ (minpoly E y).natDegree ≤ Module.finrank E K0 * Module.finrank K0 F := by
  haveI : IsScalarTower E F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional E F := Module.Finite.trans K0 F
  have h1 : (minpoly E (⟨y, hy⟩ : F)).natDegree ≤ Module.finrank E F := minpoly.natDegree_le _
  have h2 : minpoly E (⟨y, hy⟩ : F) = minpoly E y :=
    (minpoly.algebraMap_eq (algebraMap F ℂ).injective _).symm
  rw [Module.finrank_mul_finrank E K0 F]
  refine ⟨?_, h2 ▸ h1⟩
  have hi : IsIntegral E (⟨y, hy⟩ : F) := IsIntegral.of_finite E _
  exact (hi.map (IsScalarTower.toAlgHom E F ℂ)).isAlgebraic

theorem rel_le_E4 {r : ℕ} {t : Fin r → ℂ} {c κ : ℝ} {m : ℕ}
    (h1 : ∀ (x y : ℂ) (N : ℕ), IsAlgebraic (nonzero_divisor_bounded_evaluation t) x → IsAlgebraic (nonzero_divisor_bounded_evaluation t) y →
      (minpoly (nonzero_divisor_bounded_evaluation t) x).natDegree ≤ m → (minpoly (nonzero_divisor_bounded_evaluation t) y).natDegree ≤ m →
        ¬ is_algebraic_conjugate x → j_related_by_hecke N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ))
    (h2 : ∀ x : ℂ, IsAlgebraic (nonzero_divisor_bounded_evaluation t) x → (minpoly (nonzero_divisor_bounded_evaluation t) x).natDegree ≤ m → is_algebraic_conjugate x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ j_related_by_hecke N x x)
    {n : ℕ} {x : Fin n → ℂ}
    (total_coeff_degree : ∀ a, IsAlgebraic (nonzero_divisor_bounded_evaluation t) (x a) ∧ (minpoly (nonzero_divisor_bounded_evaluation t) (x a)).natDegree ≤ m)
    {i k : Fin n} (h : pairwise_separation_condition x i k) : ∃ N : ℕ, (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ root_coefficient_relations N x i k := by
  unfold pairwise_separation_condition at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN2, h_factorial_bound, hm⟩ := h2 _ (total_coeff_degree i).1 (total_coeff_degree i).2 h
    exact ⟨N, h_factorial_bound, hm, fun _ => hN2⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, h1 _ _ N (total_coeff_degree i).1 (total_coeff_degree k).1 (total_coeff_degree i).2 (total_coeff_degree k).2 h.1 hN, hN,
      fun h' => (hik h').elim⟩

theorem parametric_inequality_bound_diophantine_height_inequalities {C0 c c0 κ d : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (hc0 : 1 ≤ c0) (hd : 1 ≤ d)
    (h : d ≤ C0 * (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ))) :
    d ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) ^ 2 := by
  have h_nonneg_expression : 0 < κ := by linarith
  have e1 : (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ)) =
      c ^ (1 / (4 * κ)) * (c0 ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * κ * (1 / (4 * κ)) = (1 / 2 : ℝ) by field_simp; ring,
      Real.mul_rpow (by linarith) (by linarith)]
  rw [e1] at h
  have hs : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs0 : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h' : (d ^ (1 / 2 : ℝ)) ^ 2 ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
    rw [hs]
    calc d ≤ _ := h
      _ = _ := by ring
  have h3 : d ^ (1 / 2 : ℝ) ≤ C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ) := by nlinarith
  rw [← hs]
  exact pow_le_pow_left₀ hs0.le h3 2

end polynomial_erase_product

open polynomial_erase_product in
theorem mod3_specialization_main_theorem (spectrum_map_comp_4 : zero_sum_existence) (h_min_spec : germ_at_zero) (hG : abc_analytic_foundation.G.refinement_with_imaginary_split) (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.j_condition_lattice_pair_exists) (quadratic_form_bounds_4 : countable_fields)
    (hL : uniform_degree_bound_abc_hecke_algebraicity) (hT : existence_finite_dim_field) : parametric_bounded_length := by
  intro A B hA hU K _ _ _ n p hp hdim i k i' k' kernel_nonzero h_contradiction_2
  obtain ⟨r, t, ht, K0, hK0, hσ⟩ := hT K n p
  obtain ⟨κ, hκ, h_witness_71⟩ := hL B
  obtain ⟨c, hc, hLc⟩ := h_witness_71 A hA hU
  have h_nonneg_expression : 0 < κ := by linarith
  obtain ⟨C0, valuation_compat_3⟩ := quadratic_form_bounds_4 K n p hp hdim i k i' k' kernel_nonzero h_contradiction_2 (1 / (4 * κ)) (by positivity)
  have hc0 : 1 ≤ Module.finrank (nonzero_divisor_bounded_evaluation t) K0 := Module.finrank_pos
  haveI : CharZero K0 := RingHom.charZero (algebraMap K0 ℂ)
  refine (valuation_compat_3 (max 1 (c * ((Module.finrank (nonzero_divisor_bounded_evaluation t) K0 : ℝ) *
      (C0 * c ^ (1 / (4 * κ)) * (Module.finrank (nonzero_divisor_bounded_evaluation t) K0 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ (2 * κ)))
      (le_max_left _ _)).1.subset ?_
  rintro x ⟨hx, h1, h2⟩
  obtain ⟨N, r1⟩ := exists_n_with_property left_kernel_of_one_minus_eps h1
  obtain ⟨N', r2⟩ := exists_n_with_property left_kernel_of_one_minus_eps h2
  have hx0 : x ∈ bounded_separated_set p i k i' k' (max 1 (max (N : ℝ) N')) :=
    ⟨hx, N, N', (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), r1, r2⟩
  have halg : ∀ a, IsAlgebraic K0 (x a) :=
    coordinates_are_algebraic spectrum_map_comp_4 hG hσ (valuation_compat_3 _ (le_max_left _ _)).1 hx0
  haveI h_exists_f_2 : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro y ⟨a, rfl⟩; exact (halg a).isIntegral)
  have hd : 1 ≤ Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    Module.finrank_pos
  have total_coeff_degree := fun a => defect_le_self_pairing K0 (IntermediateField.adjoin K0 (Set.range x)) (x a)
    (IntermediateField.subset_adjoin K0 _ ⟨a, rfl⟩)
  obtain ⟨complexification_tensor_lift_2, hL2⟩ := hLc r t ht (Module.finrank (nonzero_divisor_bounded_evaluation t) K0 *
    Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)))
  obtain ⟨M, hM, s1⟩ := rel_le_E4 complexification_tensor_lift_2 hL2 total_coeff_degree h1
  obtain ⟨M', hM', s2⟩ := rel_le_E4 complexification_tensor_lift_2 hL2 total_coeff_degree h2
  set c0 := Module.finrank (nonzero_divisor_bounded_evaluation t) K0 with hc0_2
  set d := Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) with h_diff_def
  have hcd : (1 : ℝ) ≤ ((c0 * d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have h_coefficient_lower_bound : 1 ≤ c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hcd (by linarith))
  have hxd : x ∈ bounded_separated_set p i k i' k' (c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ)) :=
    ⟨hx, M, M', hM, hM', s1, s2⟩
  have hcard := nat_exp_growth_bound h_min_spec hG hσ (valuation_compat_3 _ h_coefficient_lower_bound).1 hxd
  have hb : (d : ℝ) ≤ C0 * (c * ((c0 : ℝ) * d) ^ (2 * κ)) ^ (1 / (4 * κ)) := by
    have h3 := (Nat.cast_le.2 hcard).trans (valuation_compat_3 _ h_coefficient_lower_bound).2
    rwa [Nat.cast_mul] at h3
  have h_finrank_pos_5 := parametric_inequality_bound_diophantine_height_inequalities hκ hc (by exact_mod_cast hc0) (by exact_mod_cast hd) hb
  refine set_monotone_in_radius_abc_galois_coordinate_bounds p i k i' k' ?_ hxd
  refine le_trans ?_ (le_max_right _ _)
  push_cast
  gcongr

theorem chain_to_finite_intersection_abc_hecke_algebraicity_2 : chain_to_finite_intersection_abc_hecke_algebraicity_3 := fun spectrum_map_comp_4 h_min_spec hG left_kernel_of_one_minus_eps quadratic_form_bounds_4 hL hT =>
  mod3_specialization_main_theorem spectrum_map_comp_4 h_min_spec hG left_kernel_of_one_minus_eps quadratic_form_bounds_4 hL hT

end abc_analytic_foundation.C
