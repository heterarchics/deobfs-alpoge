import Proofs.ramification_valuation_bounds

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

namespace padic_valuation_bounds

theorem finite_preimage_of_finite_set {A B : Type} (below : A → B)
    (last_component : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := last_component v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_product_bound_over_places {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0)
    (hx1 : x₀ ≠ 1)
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

theorem main_theorem_implication_holds_field_jacobian_criterion_main : padic_valuation_bounds := by
  intro h_hyp_2 h_second_intro valuation_shift evaluate_at_onepoint h_log_inequality h_weight_le_submodule h_aux_2 h_range_membership k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1
      h_linear_map_2 h_weight_component hsym
  have hyp : good_matrix_configuration k d s e x₀ v x V := ⟨hd, hx0, hx1, h_linear_map_2, h_weight_component, hsym⟩
  have h_intro_b : ∀ b, ∃ γ, power_series_initial_conditions (charpoly_coeff_vector k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := h_weight_component (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have theorem_aux : s ≤ d := by simpa using h_linear_map_2.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := h_hyp_2 k F d s x₀ v hd h_linear_map_2 h_intro_b
  have h_span_insert : ∀ C : Matrix (Fin s) (Fin s) k,
      determinant_of_evaluated_embedding_matrix x₀ ψ (C * v) = algebraMap k L C.det * determinant_of_evaluated_embedding_matrix x₀ ψ v := hC
  obtain ⟨S, lift_scale_factor, hS, hsum, h_join_meet_defect⟩ := valuation_shift k F d x₀ hd hx0 hx1
  have height_bound_bilinear : bounded_valuation_bound_property k d x₀ lift_scale_factor := h_join_meet_defect
  choose below m main_result_assembled_ultrametric_germ_davenport last_component using fun a : Fin s => (h_second_intro F L (ψ a).toRingHom).1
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
    refine (Set.finite_iUnion fun a => padic_valuation_bounds.finite_preimage_of_finite_set (below a)
      (fun w => (last_component a w).imp fun _ h => h.1) hT).subset ?_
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
    obtain ⟨⟨h_pair, h0⟩, h1⟩ := h
    rw [hS _ h_pair, h0, h1, min_self, Real.log_one]
    simp
  refine h_weight_le_submodule k L (Fin s) ι x V (determinant_of_evaluated_embedding_matrix x₀ ψ v) β β' _ hM hfin (fun C h_criterion => ?_) ?_
  · have kernel_nonzero : algebraMap k L C.det * determinant_of_evaluated_embedding_matrix x₀ ψ v ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).2 h_criterion) hM
    refine ⟨fun w W hW h_det_bound => ?_, fun W h_det_bound => ?_⟩
    · have h := evaluate_at_onepoint k F L ι d s e x₀ v x V ψ lift_scale_factor W w (fun a => below a W)
          (fun a => m a W) C hyp height_bound_bilinear hW
        (fun a z => (main_result_assembled a W).2 z) h_det_bound
      rw [h_span_insert] at h
      rw [hβ]
      exact neg_le_neg (padic_valuation_bounds.log_product_bound_over_places x₀ hx0 hx1 lift_scale_factor _ _ (FinitePlace.pos_iff.2 kernel_nonzero) h)
    · have h := h_log_inequality k F L ι d s e x₀ v x V ψ W C hyp h_det_bound
      rw [h_span_insert] at h
      have h' := padic_valuation_bounds.log_bound_product_infinite_place W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1)))
            (InfinitePlace.pos_iff.2 kernel_nonzero) h
      rw [hβ']
      linarith
  · have h_sum_bound_8 := h_aux_2 k F L s x₀ ψ lift_scale_factor S _ below m hx0 hx1 hS hsum main_result_assembled last_component
    have bilinear_form_sub_left : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (lift_scale_factor (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have h_nonzero_conductor : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a,
              Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib,
          ← Finset.sum_mul, h_nonzero_conductor]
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
    rw [hB] at h_sum_bound_8
    rw [bilinear_form_sub_left, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One

namespace log_factorial_growth_bounds

theorem log_4d_4powd_le_5d {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have moller_character_formula : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_a4_ne_zero : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 moller_character_formula.le
  linarith

theorem log_four_d_pow_d_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

theorem poly_factorial_le_factorial_pow_six {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤
    (d + 3).factorial ^ 6 := by
  have fact_lower_bound : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have term_ducgwv : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at fact_lower_bound term_ducgwv hfN ⊢
  have q_bracket_bound : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left term_ducgwv 3
  have pm_identity : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ev_negation_identity : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have four_arg_typed_product : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) ev_negation_identity
  have field_extension_rational_function_closure : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have pointwise_has_witness : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega

end log_factorial_growth_bounds

open log_factorial_growth_bounds in
theorem opaque_combinatorial_bound_holds : log_factorial_growth_bounds := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [degree_factorial_bound]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := log_4d_4powd_le_5d hd
  have hK0 := log_four_d_pow_d_nonneg hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤
      2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have h_poly_coeff_nonneg : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA h_poly_coeff_nonneg (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤
      (degree_factorial_bound d : ℝ) := by
    unfold degree_factorial_bound
    exact_mod_cast poly_factorial_le_factorial_pow_six
  push_cast at key
  linarith

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module IsDedekindDomain
open diophantine_approximation_height_bounds (normalized_varying_places_height)

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_eq_one_iff_valuation_eq_one_field_jacobian_criterion_main (P : FinitePlace F) (x : F) :
    P x = 1 ↔ P.maximalIdeal.valuation F x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _).ne'

private theorem not_both_unit_iff_valuation_ne_one (P : FinitePlace F) (x₀ : F) :
    ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1) ↔
      (P.maximalIdeal.valuation F x₀ ≠ 1 ∨ P.maximalIdeal.valuation F (x₀ - 1) ≠ 1) := by
  rw [finite_place_eq_one_iff_valuation_eq_one_field_jacobian_criterion_main, finite_place_eq_one_iff_valuation_eq_one_field_jacobian_criterion_main, Valuation.map_sub_swap]
  tauto

private theorem finite_set_valuation_not_one {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}.Finite := by
  have h1 : (1 - x₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hfin := (FinitePlace.hasFiniteMulSupport hx0).union (FinitePlace.hasFiniteMulSupport h1)
  refine (hfin.preimage (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)).subset fun v boolean_component_weight => ?_
  have := (not_both_unit_iff_valuation_ne_one (FinitePlace.mk v) x₀).2 (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [Set.mem_preimage, Set.mem_union, Function.mem_mulSupport]
  tauto

private theorem sum_log_absnorm_bound_field_jacobian_criterion_main {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (T : Finset (FinitePlace F)) :
    ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
      Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * normalized_varying_places_height x₀ := by
  classical
  have hS := finite_set_valuation_not_one hx0 hx1
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have e : (finrank ℚ F : ℝ) * normalized_varying_places_height x₀ = ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [diophantine_approximation_height_bounds.normalized_varying_places_height, mul_div_cancel₀ _ hd]
    rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hS]
  calc _ = ∑ v ∈ (T.filter fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)).image FinitePlace.maximalIdeal,
        Real.log (Ideal.absNorm v.asIdeal) :=
        (Finset.sum_image fun a _ b _ h => FinitePlace.maximalIdeal_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v boolean_component_weight => ?_) fun v _ _ =>
        Real.log_natCast_nonneg _
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  rw [Set.Finite.mem_toFinset]
  exact (not_both_unit_iff_valuation_ne_one P x₀).1 (Finset.mem_filter.1 hP).2

theorem subchain_two_dependencies_holds : subchain_two_dependencies := by
  intro hR k F _ _ _ _ _ d x₀ e s hx0 hx1 he
  classical
  set T := s.filter (fun P => P (d.factorial : F) = 1)
  have hT : ∀ P ∈ T, P (d.factorial : F) = 1 := fun P hP => (Finset.mem_filter.1 hP).2
  clear_value T
  have h1 := hR k F T e fun P _ => he P
  have h2 := sum_log_absnorm_bound_field_jacobian_criterion_main hx0 hx1 T
  have h3 : ∑ P ∈ T, local_height_contribution_field_jacobian_criterion_main_3 d x₀ e P = ∑ P ∈ T,
      ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) +
      ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
        Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    unfold local_height_contribution_field_jacobian_criterion_main_3
    split_ifs with hd hc <;> first | exact absurd (hT P hP) hd | ring
  rw [h3]
  linarith

end bounded_height_framework.field_jacobian_criterion_main

end
