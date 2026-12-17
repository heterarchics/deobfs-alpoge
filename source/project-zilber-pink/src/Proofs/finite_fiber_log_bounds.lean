import Proofs.field_jacobian_criterion_3

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

namespace padic_valuation_bounds

theorem finite_fiberwise_preimage {A B : Type} (below : A → B) (last_component_5 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := last_component_5 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_bound_product_finite_places {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (lift_scale_factor : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (lift_scale_factor (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (lift_scale_factor (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have exists_orthogonal_nilpotent_element : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (exists_orthogonal_nilpotent_element a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (exists_orthogonal_nilpotent_element a).ne', Real.log_exp]

theorem log_bound_product_infinite_place {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (norm_nonneg_z : ∀ a, z a ≠ 0) (coordinate_satisfies_H : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have exists_orthogonal_nilpotent_element : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (norm_nonneg_z a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (coordinate_satisfies_H a).symm))
  have H_product_rule : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => exists_orthogonal_nilpotent_element a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (exists_orthogonal_nilpotent_element a).ne', ← Real.log_mul hc H_product_rule.ne']
  exact Real.log_le_log hy h

theorem log_factorial_pow_split (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have house_pow_le_pow_house : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) house_pow_le_pow_house, Real.log_pow]
  push_cast
  ring

end padic_valuation_bounds

theorem log_factorial_pow_split_alias : padic_valuation_bounds := by
  intro h_hyp_2 h_second_intro valuation_shift evaluate_at_onepoint h_log_inequality h_weight_le_submodule h_aux_7 h_range_membership k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 h_linear_map h_weight_component hsym
  have hyp : good_configuration_field_jacobian_criterion_main k d s e x₀ v x V := ⟨hd, hx0, hx1, h_linear_map, h_weight_component, hsym⟩
  have h_intro_b : ∀ b, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := h_weight_component (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have theorem_aux : s ≤ d := by simpa using h_linear_map.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := h_hyp_2 k F d s x₀ v hd h_linear_map h_intro_b
  have h_span_insert : ∀ C : Matrix (Fin s) (Fin s) k,
      determinant_construction_field_jacobian_criterion_main x₀ ψ (C * v) = algebraMap k L C.det * determinant_construction_field_jacobian_criterion_main x₀ ψ v := hC
  obtain ⟨S, lift_scale_factor, hS, hsum, h_join_meet_defect⟩ := valuation_shift k F d x₀ hd hx0 hx1
  have height_bound_bilinear : auxiliary_bound_condition_field_jacobian_criterion_main k d x₀ lift_scale_factor := h_join_meet_defect
  choose below m main_result_assembled_ultrametric_germ_davenport last_component_5 using fun a : Fin s => (h_second_intro F L (ψ a).toRingHom).1
  have main_result_assembled : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := main_result_assembled_ultrametric_germ_davenport
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (lift_scale_factor (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => padic_valuation_bounds.finite_fiberwise_preimage (below a)
      (fun w => (last_component_5 a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨h_pair_7, h0⟩, h1⟩ := h
    rw [hS _ h_pair_7, h0, h1, min_self, Real.log_one]
    simp
  refine h_weight_le_submodule k L (Fin s) ι x V (determinant_construction_field_jacobian_criterion_main x₀ ψ v) β β' _ hM hfin (fun C h_criterion => ?_) ?_
  · have kernel_nonzero : algebraMap k L C.det * determinant_construction_field_jacobian_criterion_main x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h_criterion) hM
    refine ⟨fun w W hW h_det_bound => ?_, fun W h_det_bound => ?_⟩
    · have h := evaluate_at_onepoint k F L ι d s e x₀ v x V ψ lift_scale_factor W w (fun a => below a W) (fun a => m a W) C hyp height_bound_bilinear hW
        (fun a z => (main_result_assembled a W).2 z) h_det_bound
      rw [h_span_insert] at h
      rw [hβ]
      exact neg_le_neg (padic_valuation_bounds.log_bound_product_finite_places x₀ hx0 hx1 lift_scale_factor _ _ (FinitePlace.pos_iff.2 kernel_nonzero) h)
    · have h := h_log_inequality k F L ι d s e x₀ v x V ψ W C hyp h_det_bound
      rw [h_span_insert] at h
      have h' := padic_valuation_bounds.log_bound_product_infinite_place W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 kernel_nonzero) h
      rw [hβ']
      linarith
  · have h_sum_bound_12 := h_aux_7 k F L s x₀ ψ lift_scale_factor S _ below m hx0 hx1 hS hsum main_result_assembled last_component_5
    have bilinear_form_sub_left : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (lift_scale_factor (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have h_nonzero_conductor : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, h_nonzero_conductor]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := h_range_membership d s theorem_aux
    have key : (s * defect_at_b x₀ - degree_factorial_bound d : ℝ) ≤
        -(s * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [padic_valuation_bounds.log_factorial_pow_split, defect_at_b]
      nlinarith
    rw [hB] at h_sum_bound_12
    rw [bilinear_form_sub_left, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end bounded_height_framework.field_jacobian_criterion_main
