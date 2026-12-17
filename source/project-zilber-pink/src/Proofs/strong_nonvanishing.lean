import Proofs.eigenvalue_minpoly_eigenspace
import Proofs.bounded_field_degree_2
import Proofs.galois_descent_valuation_3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix data_bundle_almost_complex_lattice_automorphic
open Top (filtration_structure_filtration_weight_decomposition)
open frobenius_lift_framework (rule_entry)
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)
open frobenius_lift_framework (map_int_to_rat)
theorem implies_strong_condition_instance : main_theorem_level_6 := by
  intro h_pow_le_2 h_is_separable_2 h_intro_var_41 intro_hypothesis_6 h_set_4 S special_elem_exists D generic_point_eq
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := special_elem_exists D generic_point_eq
  obtain ⟨c₁, -, hF⟩ := h_set_4 D (S.C D) g generic_point_eq
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_homogeneous_in_ideal_2, differentiability_of_matrix_determinant, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 differentiability_of_matrix_determinant
  have hX : x ∈ D.X := hm.1.1
  have pred_trace : matrix_degree_bounded.transpose_2 δ₀ x = x := fixed_element_invariant_under_map hm hfix
  have homogeneous_submodule : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_homogeneous_in_ideal_2.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := pred_trace
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have term_igydaf : D.Hom D δ₀⁻¹ :=
    (h_intro_var_41 D x hX δ₀⁻¹ homogeneous_submodule (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, iterated_deriv_eq⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_nonzero_conductor : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := scale_to_integral_integer h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose indicator_vec h_const_coeff_one generator_difference_2 using h_nonzero_conductor
  obtain ⟨P, hP, h_divides_2⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ scaling_factor_existence δ₀, ∀ b' ∈ scaling_factor_existence δ₀, indicator_vec (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, indicator_vec (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_const_coeff_one _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => indicator_vec (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, indicator_vec (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw hp_prime_exists => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_rat_between : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_q0_lt_q : c + c₁ + 1 < q := by
    by_contra hle
    exact h_rat_between _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have from_membership : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) ha)⟩
  have h_zeta_2 : w.σ ζ = ζ := unit_valuation_fixes_elements from_membership ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_surjective_family⟩ := hE q w (by omega) hw.1 h_zeta_2
  have h_nonzero_9 := hF q e h_surjective_family (by omega)
  have field_ext_intro : structure_morphism e x δ₀ := by
    obtain ⟨wt, hwt⟩ := eigenvalue_weight_existence hm hs
    refine ⟨e.cm x hX (sd_vanishes_on_special_element hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_rat_between d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_homogeneous_in_ideal_2, δ₀⁻¹, term_igydaf, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨denominator_cleared_by_multiple _ (iterated_deriv_eq i j).1, denominator_cleared_by_multiple _ (iterated_deriv_eq j i).2⟩⟩, pred_trace, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀))
          (IntermediateField.subset_adjoin ℚ (scaling_factor_existence δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_place_height : b = b'
    · rw [h_place_height]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_eq_9 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_eq_9).isAlgebraic.inv.isIntegral
      have h1 := nonarchimedean_absval_integral_bound e.v.le_add_dup (generator_difference_2 _ hint)
      have h2 := unit_valuation_on_coprime e.v (h_rat_between _ ((h_divides_2 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_place_height)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, l_maps_to_zero⟩, hαx, h_equiv_up, eventually_near_zero_2⟩ := h_nonzero_9 x δ₀ field_ext_intro x u hp_prime_exists
  refine ⟨α, ⟨l_maps_to_zero.2.1, ?_, ?_⟩, h_equiv_up, fun z k a norm_nonneg_z null_space_span_bound_bounded_integral_element hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := l_maps_to_zero
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_half_dim⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : vec_2 D.n ℤ, cast_vec_int_to_rat a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (denominator_cleared_by_multiple _ (h_half_dim i))
    have h_forall_b_y : ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a') = 0 := by
      rw [ha']; exact ad_annihilates_complement hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_pow_le_2 D (S.C D) e.v.σ x u hp_prime_exists a' h_forall_b_y
    suffices hs' : α *ᵥ cast_vec_int_to_rat a' = cast_vec_int_to_rat a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra kernel_nonzero
    have hr : (α *ᵥ cast_vec_int_to_rat a') i - cast_vec_int_to_rat a' i ≠ 0 := sub_ne_zero.2 kernel_nonzero
    have hs0 : ((α *ᵥ cast_vec_int_to_rat a') i - cast_vec_int_to_rat a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_def_3⟩ : ∃ r : ℚ, r = (α *ᵥ cast_vec_int_to_rat a') i - cast_vec_int_to_rat a' i := ⟨_, rfl⟩
    rw [← h_def_3] at hs0
    obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have := fast_growing_bounds_algebraic.Y.shift_le_x.relation_monotone_zero_level matrix_def_proof.le
    have omega1_relation : 0 < M := by rw [matrix_def_proof]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (matrix_def_proof ▸ h))))
    obtain ⟨pair_element, A, hA⟩ := h_equiv_up M omega1_relation hMq
    obtain ⟨K1, hK1⟩ := hT M i omega1_relation
    have e1 := congrFun (congrArg (· *ᵥ cast_vec_int_to_rat a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, integer_matrix_mul_commute_coe, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_poly_bound_2 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ pair_element * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ pair_element * K1) := by
      rw [h_def_3]
      have h0 : cast_vec_int_to_rat a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : cast_vec_int_to_rat (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : cast_vec_int_to_rat (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ pair_element * h_poly_bound_2
    have one_point_weighted_sum_probabilistic_independence_bounds : ((q : ℤ) ^ pair_element * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ pair_element * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ pair_element * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ pair_element * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_forall_k_j : M ∣ q ^ pair_element * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ one_point_weighted_sum_probabilistic_independence_bounds.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_dvd_num : M ∣ r.num.natAbs := (hMq.pow_right pair_element).dvd_of_dvd_mul_left h_forall_k_j
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_dvd_num
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have reduction_coordinate_height_dichotomy : r.num.natAbs < M := by rw [matrix_def_proof]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 reduction_coordinate_height_dichotomy)
  · exact eventually_near_zero_2 1 1 (Nat.coprime_one_left q) (base_case_trivial_galois_descent_and_valuation_bounds D)
      (by show (1 : sq_matrix D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a norm_nonneg_z null_space_span_bound_bounded_integral_element (by rw [Matrix.one_mul]; exact hza)
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
