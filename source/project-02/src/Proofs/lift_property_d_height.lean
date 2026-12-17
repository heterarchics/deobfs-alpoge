import Proofs.matrix_valuation_growth_bounds
import Proofs.matrix_valuation_growth
import Proofs.derivation_chain_rule_mv
import Proofs.ring_hom_linear_solution
import Proofs.prime_lift_growth_bounds
import Proofs.valuation_dot_product
import Proofs.valuation_ring_props
import Proofs.height_degree_monotonicity

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step
open bounded_height_framework.V.height_bound_framework_2.weighted_family.valuation_conductor_and_jacobian (auxiliary_mv_polynomial component_preserves_degree_bound eval_and_derivative_of_auxiliary_poly val_zero_implies_zero degree_monotone_predicate)
open bounded_height_framework.V.height_bound_framework_2.weighted_family.padic_matrix_existence (size_monotone_inductive_step_arithmetic approx_D approx_D_div evaluation_divisibility_monotone)
open Fintype (card)

theorem lift_preserves_property_d_height_conjecture_bundle_2 : lift_preserves_property_d_height_conjecture_bundle_3 := by
  classical
  intro h_mult_jacobian h_le_sup_left h_poly_comb_prop G G' hL sz twisted_sum_map h_38 hLE h_sigma_3 h_threshold_le_t X g J ι F _ _ _ x α hX hι hd hx0 hα
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨hXs, -, g', hg', height_and_eval_zero, h_last_component_15⟩ := id hX
  have left_kernel_of_one_minus_eps : (G' g' : ℝ) ≤ J := height_and_eval_zero.1
  have kernel_nonzero : ¬ bounded_algebraic_dependence (G' g) (X.z.val ∘ X.y) := fun h => h_last_component_15 (Or.inl h)
  have h_intro_hypothesis_2 : ∀ k g₀, k ≤ 96 → g ≤ g₀ → g₀ ≤ G^[k] g → X.commutator_square_condition G g₀ J := fun k g₀ hk h1 h2 =>
    h_mult_jacobian G G' X g g₀ k J hG h1 h2 (fun b _ => (hG.lift_iterate_monotone (by omega) le_rfl).trans (hL.2 b)) hX
  have h0 : g ≤ G^[0] g := le_rfl
  have l_ne_one : G g ≤ G^[1] g := hG.iterate_bound_apply_g h0
  have linear_le_tower : G (G g) ≤ G^[2] g := hG.iterate_bound_apply_g l_ne_one
  have h_witness_74 : G (G (G g)) ≤ G^[3] g := hG.iterate_bound_apply_g linear_le_tower
  have log_4_le_3 : G (G (G (G g))) ≤ G^[4] g := hG.iterate_bound_apply_g h_witness_74
  have h_g_dominates : ∀ b, b ≤ G b := fun b => (hG.lower_tail_sup b).le
  have h2g : 2 * g + 2 ≤ G g := by
    have h := hG.2 g
    have h' : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have wronskian_valuation_bounds := h_g_dominates (G g)
  have term_rlfrrq := h_g_dominates (G (G g))
  obtain ⟨A, h_im_symm, h_equivariant_perm, q_exists⟩ := h_le_sup_left X g hXs
  set Y : reduction_problem_data := A.local_deriv_bound
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ e f, bounded_dependence_with_constant e Y.y f ↔ bounded_dependence_with_constant e X.y f := fun e f => by
    simpa using (q_exists X.K id e).2 f
  have alg_dep_equiv : ∀ e, bounded_algebraic_dependence e (X.z.val ∘ Y.y) ↔ bounded_algebraic_dependence e (X.z.val ∘ X.y) := fun e => (q_exists ℚ X.z.val e).1
  have hms : X.m + X.s ≤ 2 * g := by
    have h := h_im_symm.card_le
    change _ + _ + _ + (X.m + X.s) ≤ 2 * g at h
    omega
  have h_def_11 : ∀ e, 2 * g ≤ e → Y.has_nat_size e := fun e he => size_monotone_inductive_step_arithmetic h_im_symm he
  let f : ι → MvPolynomial (Y.ι ⊕ Unit) ℤ := fun l => auxiliary_mv_polynomial (finrank ℚ F + 1) fun k => Sum.inr (α l k)
  have total_coeff_degree : ∀ l, (minpoly ℚ (x l)).natDegree < finrank ℚ F + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx : ∀ l (t : F), aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (f l) =
        Polynomial.aeval t (minpoly ℚ (x l)) ∧
      aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (pderiv (.inr ()) (f l)) =
        Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) := fun l t =>
    eval_and_derivative_of_auxiliary_poly (minpoly ℚ (x l)) (finrank ℚ F + 1) (total_coeff_degree l) (fun k => Sum.inr (α l k)) _ (fun k => by
      change ((X.z.val (X.w (α l k)) : ℚ) : F) = _
      rw [hα]) t
  have hsep : ∀ l (t : F), Polynomial.aeval t (minpoly ℚ (x l)) = 0 →
      Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) ≠ 0 := fun l t h =>
    Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l)) h
  obtain ⟨K₁, _, _, _, 𝒯, x', z, over_field, hD, hx', complex_sign_to_zmod2, hgen⟩ := h_38 Y (G g) ι F x f (h_def_11 _ (by omega))
    (fun l => degree_monotone_predicate (by omega) (component_preserves_degree_bound _ _))
    (fun l => ⟨(hfx l (x l)).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l (x l)).2]
      exact hsep l _ (minpoly.aeval ℚ (x l))⟩) (by omega)
  have h_exponent_bound_3 : ∀ e, G g ≤ e → e ≤ G^[97] g → exponent_bound_membership e (algebraMap Y.K K₁ ∘ Y.y) z := fun e h1 h2 =>
    (hgen e h1).resolve_left fun h =>
      kernel_nonzero (valuation_algebraic_properties_and_monotonicity.eval_vanishes_monotone ((alg_dep_equiv _).1 h) (hL.le (hG.iterate_bound_apply_g h2) (by norm_num)))
  have h_alg_ind_indep : AlgebraicIndependent ℚ (algebraMap Y.K K₁ ∘ Y.y) :=
    h_im_symm.indep.map' (f := (algebraMap Y.K K₁).toRatAlgHom) (algebraMap Y.K K₁).injective
  let E₁ : alg_indep_data_algebraic_independence_bounding := ⟨K₁, Fin 0 ⊕ Fin (X.m + X.s), algebraMap Y.K K₁ ∘ Y.y, h_alg_ind_indep⟩
  have h_le_add : exponent_bound_membership (G^[4] g) E₁.y z :=
    h_exponent_bound_3 _ (hG.up l_ne_one (by norm_num)) (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have k_char : ∀ p e, e ≤ G^[4] g → bounded_dependence_with_constant e E₁.y p → p ∈ z.A := fun p e he hp =>
    h_le_add p (evaluation_divisibility_monotone hp he)
  have hxA : ∀ l, x' l ∈ z.A := fun l => k_char _ _ (hG.up linear_le_tower (by norm_num)) (hx' l).1
  have h_g_le_x : exponent_bound_membership (G^[7] g) X.y X.z :=
    ((twisted_sum_map X (G^[7] g) J).1 (h_intro_hypothesis_2 7 _ (by norm_num) (hG.le_iterate_self 7 g) le_rfl)).2.2.2
  have h_pair_in_s_3 : ∀ p e, e ≤ G^[7] g → bounded_dependence_with_constant e Y.y p → p ∈ X.z.A := fun p e he hp =>
    h_g_le_x p (evaluation_divisibility_monotone ((log_height_upper_bound_height_bounds_and_monotonicity e p).1 hp) he)
  have h_bounded_dependence_12 : ∀ j, bounded_dependence_with_constant (G g) Y.y (Y.w j) := fun j => evaluation_divisibility_monotone (h_im_symm.size.2.1 j) (by omega)
  have h_shift_deriv_mem : ∀ b j, Y.D b (Y.w j) ∈ X.z.A := fun b j =>
    h_pair_in_s_3 _ _ (hG.up h_witness_74 (by norm_num)) (approx_D sz hG (h_def_11 _ (by omega)) b (h_bounded_dependence_12 j))
  obtain ⟨Φ, N, valuation_bound_submodule_2, h_factorial_bound_2, h_extra_55, phi_zero, exp_nilpotent_intertiner⟩ := hLE Y (G (G g)) K₁ 𝒯 (h_def_11 _ (by omega)) over_field
  have h_n_le_iterate : N ≤ G^[3] g := h_factorial_bound_2.trans h_witness_74
  have h_card_bound_54 : Φ.card ≤ G^[3] g := h_extra_55.1.trans h_witness_74
  have h_bounded_dependence_6 : ∀ φ : Φ, bounded_dependence_with_constant (G^[3] g) X.y φ := fun φ =>
    evaluation_divisibility_monotone ((log_height_upper_bound_height_bounds_and_monotonicity _ _).1 (h_extra_55.2 φ φ.2)) h_witness_74
  have section_bundle_quotient_2 : ∀ φ : Φ, (φ : X.K) ∈ X.z.A := fun φ =>
    h_g_le_x φ (evaluation_divisibility_monotone (h_bounded_dependence_6 φ) (hG.lift_iterate_monotone (by norm_num) le_rfl))
  have quotient_in_z_a : ∀ (φ : Φ) a, Y.D a φ / φ ∈ X.z.A := fun φ a =>
    h_pair_in_s_3 _ _ (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 4 h_witness_74) (approx_D_div sz hG (h_def_11 _ (by omega)) a (h_extra_55.2 φ φ.2))
  have h_val_compat_4 : X.valuation_compatibility_state_machine_expansion (G^[3] g) (G (G^[3] g)) J :=
    valuation_algebraic_properties_and_monotonicity.reduction_problem_data.iterate_bound_transfer X h_mult_jacobian twisted_sum_map hG (hG.le_iterate_self 3 g) le_rfl
      (fun b _ => (hG.lift_iterate_monotone (by norm_num) le_rfl).trans (hL.2 b)) hX
  have hfq : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ => ((twisted_sum_map X (G^[3] g) J).2 h_val_compat_4 φ (h_bounded_dependence_6 φ)).1 (phi_zero φ φ.2)
  set E : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime
  obtain ⟨e, det_bound_divisibility, degree_bound_eq_2⟩ := h_sigma_3 X A E Φ (G^[3] g) J (h_intro_hypothesis_2 3 _ (by norm_num) (hG.le_iterate_self 3 g) le_rfl)
    ⟨h_card_bound_54, fun φ hφ => h_bounded_dependence_6 ⟨φ, hφ⟩⟩ phi_zero
  have hv1 : ∀ φ : Φ, z.val (algebraMap Y.K K₁ φ) = ((X.z.val φ : ℚ) : F) := fun φ => (complex_sign_to_zmod2 _ (section_bundle_quotient_2 φ)).2
  have global_presentation_existence_conjecture_trivial : ∀ (φ : Φ) a, z.val (𝒯.D a (algebraMap Y.K K₁ φ) / algebraMap Y.K K₁ φ) =
      ((X.row A.shift_deriv φ a : ℚ) : F) := by
    intro φ a
    rw [hD, ← map_div₀]
    exact (complex_sign_to_zmod2 _ (quotient_in_z_a φ a)).2
  have h_exp_log_eq : ∀ l, adelic_transcendence_setup.weighted_family.compatible_extension N (x l) (fun a => z.val (𝒯.D a (x' l) / x' l))
      (fun φ : Φ => ((X.z.val φ : ℚ) : F)) fun φ a => ((X.row A.shift_deriv φ a : ℚ) : F) := fun l => by
    have h := exp_nilpotent_intertiner F z (h_exponent_bound_3 _ (wronskian_valuation_bounds.trans term_rlfrrq) (hG.up h_witness_74 (by norm_num))) (x' l) (hx' l).1
    rw [(hx' l).2] at h
    simpa only [hv1, global_presentation_existence_conjecture_trivial] using h
  have h_j_bound_5 := h_poly_comb_prop F ι Φ (Fin (X.m + X.s)) N E (top_val E + J / (G^[3] g + 1)) x
    (fun l a => z.val (𝒯.D a (x' l) / x' l)) (fun φ : Φ => X.z.val φ) (fun φ : Φ => X.row A.shift_deriv φ) e
    valuation_bound_submodule_2 hx0 hfq (fun q hq => Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd valuation_bound_submodule_2 hq))))
    degree_bound_eq_2 h_exp_log_eq
  haveI := 𝒯.integral_over_F_implies_algebraic_over_O
  haveI : FaithfulSMul Y.K K₁ :=
    (faithfulSMul_iff_algebraMap_injective Y.K K₁).2 (algebraMap Y.K K₁).injective
  have h_transcendence_basis_2 : IsTranscendenceBasis ℚ Y.y := by
    refine (isTranscendenceBasis_equiv' ((Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm)
      ?_).2 h_equivariant_perm
    funext i
    rcases i with k | b
    · exact k.elim0
    · rfl
  have h_transcendence_basis_4 : IsTranscendenceBasis ℚ E₁.y := h_transcendence_basis_2.algebraMap_comp
  let D' : E₁.τ → Derivation ℚ E₁.K E₁.K := Sum.elim (fun k => k.elim0) 𝒯.D
  have h_matrix_identity_2 : ∀ i j, D' i (E₁.y j) = if i = j then 1 else 0 := by
    rintro (i | a) (j | b)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h := 𝒯.dual a b
      rw [over_field.2] at h
      simpa [D', E₁, reduction_problem_data.y] using h
  have witness_4 : card E₁.τ ≤ G (G g) := by
    change card (Fin 0 ⊕ Fin (X.m + X.s)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨nonvanishing_log_representation, htan, h_deformation⟩ := h_threshold_le_t E₁ (G (G g)) ι F x' D' z h_transcendence_basis_4 h_matrix_identity_2
    ⟨witness_4, by omega, fun l => (hx' l).1⟩ (h_exponent_bound_3 _ (wronskian_valuation_bounds.trans term_rlfrrq) (hG.up h_witness_74 (by norm_num)))
  have hzx : z.val ∘ x' = x := funext fun l => (hx' l).2
  rw [hzx] at htan h_deformation
  have taylor_in_z : ∀ b l, 𝒯.D b (x' l) ∈ z.A := by
    intro b l
    have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ G (G g) → bounded_dependence_with_constant (G (G (G g))) E₁.y (m : K₁) := fun m hm =>
      (sz.1 E₁ (G (G g)) (x' l) (x' l) (hx' l).1 (hx' l).1).2.2.2.2.2 m hm
    have weighted_monomial_function : E₁.good_tuple_structure_truncated_gauge_approximation (G (G (G g))) fun i => 𝒯.D b (E₁.y i) := by
      refine ⟨witness_4.trans term_rlfrrq, witness_4.trans term_rlfrrq, fun i => ?_⟩
      show bounded_dependence_with_constant _ E₁.y (𝒯.D b (E₁.y i))
      have h := h_matrix_identity_2 (.inr b) i
      change 𝒯.D b (E₁.y i) = _ at h
      rw [h]
      split_ifs
      · exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])
      · exact_mod_cast hint 0 (by simp)
    exact k_char _ _ log_4_le_3 (sz.2.2.2.2.2.2.2.1 E₁ _ (𝒯.D b) (x' l) weighted_monomial_function (evaluation_divisibility_monotone (hx' l).1 term_rlfrrq))
  have hrel : ∀ b l l'', minpoly ℚ (x l'') = minpoly ℚ (x l) →
      ∑ j, aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inl j) (f l)) *
          ((X.z.val (Y.D b (Y.w j)) : ℚ) : F) +
        aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inr ()) (f l)) *
          z.val (𝒯.D b (x' l'')) = 0 := by
    intro b l l'' exists_orthogonal_nilpotent_element
    set total_variation_distance : Y.ι ⊕ Unit → F := Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l''
    let t₁ : Y.ι ⊕ Unit → K₁ := Sum.elim (fun j => algebraMap Y.K K₁ (Y.w j)) fun _ => x' l''
    have ht₁ : ∀ i, t₁ i ∈ z.A ∧ z.val (t₁ i) = total_variation_distance i := by
      rintro (j | u)
      · exact complex_sign_to_zmod2 _ (Y.mem.2.1 j)
      · exact ⟨hxA l'', (hx' l'').2⟩
    have height_one_spectrum_of_maximal : ∀ i, bounded_dependence_with_constant (G (G g)) E₁.y (t₁ i) := by
      rintro (j | u)
      · exact minpoly_height_bound_property.algebraic_independence_sum_extension (algebraMap Y.K K₁) (evaluation_divisibility_monotone (h_bounded_dependence_12 j) (h_g_dominates _))
      · exact (hx' l'').1
    have hP : bounded_dependence_with_constant (G (G (G g))) E₁.y (aeval t₁ (f l)) :=
      (sz.2.1 E₁ (G (G g)) (Y.ι ⊕ Unit)).1 t₁ _ height_one_spectrum_of_maximal
        ⟨f l, 1, degree_monotone_predicate (by omega) (component_preserves_degree_bound _ _), minpoly_height_bound_property.constant_one_genericity _, by simp, by simp⟩
    have hPi := (sz.1 E₁ _ _ _ hP hP).2.2.2.1
    have cons_le_sum_pairs := valuation_aeval_commutation.val_respects_aeval z t₁ total_variation_distance ht₁ (f l)
    have house_zero_eq_zero_house_function_and_theta_polynomials : aeval t₁ (f l) = 0 :=
      val_zero_implies_zero z cons_le_sum_pairs.1 (k_char _ _ log_4_le_3 hPi) (by
        rw [cons_le_sum_pairs.2, (hfx l (x l'')).1, ← exists_orthogonal_nilpotent_element]
        exact minpoly.aeval ℚ (x l''))
    have homogeneous_poly_deriv_at_zero := minpoly_height_bound_property.derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations (𝒯.D b) t₁ (f l)
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero] at homogeneous_poly_deriv_at_zero
    have h_val_nonneg : ∀ i, 𝒯.D b (t₁ i) ∈ z.A ∧ z.val (𝒯.D b (t₁ i)) =
        Sum.elim (fun j => ((X.z.val (Y.D b (Y.w j)) : ℚ) : F)) (fun _ => z.val (𝒯.D b (x' l''))) i := by
      rintro (j | u)
      · change 𝒯.D b (algebraMap Y.K K₁ (Y.w j)) ∈ z.A ∧ z.val (𝒯.D b (algebraMap Y.K K₁ (Y.w j))) = _
        rw [hD]
        exact complex_sign_to_zmod2 _ (h_shift_deriv_mem b j)
      · exact ⟨taylor_in_z b l'', rfl⟩
    have h0 : z.val (∑ i, aeval t₁ (pderiv i (f l)) * 𝒯.D b (t₁ i)) =
        ∑ i, z.val (aeval t₁ (pderiv i (f l))) * z.val (𝒯.D b (t₁ i)) :=
      minpoly_height_bound_property.valuation_sum_product z _ _ (fun i => (valuation_aeval_commutation.val_respects_aeval z t₁ total_variation_distance ht₁ _).1) fun i => (h_val_nonneg i).1
    rw [← homogeneous_poly_deriv_at_zero, height_bound_framework_2.weighted_family.valuation_conductor_and_jacobian.valuation_zero_at_zero_valuation_residue_field_approximation] at h0
    simp only [fun i => (valuation_aeval_commutation.val_respects_aeval z t₁ total_variation_distance ht₁ (pderiv i (f l))).2, fun i => (h_val_nonneg i).2,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, PUnit.default_eq_unit] at h0
    linear_combination -h0
  have frame_derivative_formula : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (z.val (𝒯.D b (x' l))) = z.val (𝒯.D b (x' l')) := by
    intro φ l l' h b
    have exists_orthogonal_nilpotent_element : minpoly ℚ (x l') = minpoly ℚ (x l) := by
      rw [← h]
      exact minpoly.algHom_eq φ.toRatAlgHom φ.injective (x l)
    refine minpoly_height_bound_property.ring_hom_preserves_linear_solution φ (f l) (fun j => X.z.val (Y.w j)) (fun j => X.z.val (Y.D b (Y.w j))) h
      (hrel b l l rfl) (hrel b l l' exists_orthogonal_nilpotent_element) ?_
    rw [(hfx l (x l')).2]
    exact hsep l _ (by rw [← exists_orthogonal_nilpotent_element]; exact minpoly.aeval ℚ (x l'))
  have hℓ : ∀ l b, x l * z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) := by
    intro l b
    have h := nonvanishing_log_representation (.inr b) l
    change z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) / z.val (x' l) at h
    rw [h, (hx' l).2]
    field_simp [hx0 l]
  have hu : (fun a l => (N : F) * ∑ b, (e a b : F) * (x l * z.val (𝒯.D b (x' l) / x' l))) =
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    funext a l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hℓ]
    push_cast
    ring
  have f_t_bound : MainHypothesis (top_val E + J / (G^[3] g + 1) + 2 * N + card Φ) x
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    rw [← hu]
    exact h_j_bound_5
  have hM : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)).det ≠ 0 := by
    have h : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) = (Rat.castHom F).mapMatrix ((N : ℚ) • e) := by
      ext a b
      simp
    rw [h, ← RingHom.map_det, Matrix.det_smul]
    simp [det_bound_divisibility, valuation_bound_submodule_2.ne']
  have h_card_bound_18 : card Φ ≤ G^[3] g := by rw [Fintype.card_coe]; exact h_card_bound_54
  have logHeight_nat_bound := minpoly_height_bound_property.lift_growth_bound_matrix_valuation_growth_bounds hL hg' h_n_le_iterate h_card_bound_18
  have hA : ((g + 1) * (g + 2) : ℝ) * ((N + 1) * N + 2 * N + card Φ) ≤ J := by
    have h : (((g + 1) * (g + 2) * ((N + 1) * N + 2 * N + card Φ) : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast logHeight_nat_bound
    push_cast at h
    linarith
  have sieve_card_bound := minpoly_height_bound_property.fraction_inequality_bound_matrix_valuation_growth_bounds (J := J) (A := (N + 1) * N + 2 * N + card Φ) (g₂ := G^[3] g)
    (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 3 g; omega) (by positivity) hA
  have top_val_eq : top_val E ≤ (N + 1) * N := minpoly_height_bound_property.sub_unit_bound_at_most_one N
  refine ⟨X.m + X.s, hL.le (i := 1) (by simp only [Function.iterate_one]; omega) (by norm_num),
    fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)), fun a => ?_, ?_, ?_, ?_⟩
  · exact minpoly_height_bound_property.linear_combination_matrix_valuation_growth_bounds _ fun b => minpoly_height_bound_property.monotone_lower_matrix_valuation_growth_bounds (htan (.inr b)) (by omega)
  · have h := minpoly_height_bound_property.matrix_transform_preserves_property_matrix_valuation_growth_bounds (g := g) (e := G' g) (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) hM h_deformation
      (by omega) (hL.le h_witness_74 (by norm_num))
    simpa only [Matrix.of_apply, D', Sum.elim_inr] using h
  · exact minpoly_height_bound_property.matrix_transform (fun a b => (N : ℚ) * e a b) frame_derivative_formula
  · exact minpoly_height_bound_property.property_monotone_in_b f_t_bound (by linarith)

end bounded_height_framework.height_conjecture_bundle
