module

public import Proofs.box_reindex_surjection

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.box_zmod_reindexing

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions


theorem flat_equivariant_dist_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q')
    {s s' : ℕ → ℝ → ℝ≥0} (hs : s' = s) (J : w.field_sieve_data sc q s) (J' : w.field_sieve_data sc q' s') {W : product_finite_type → ZMod q'}
    (hW : uniform_random_variable W) : dist (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => ((W o).val : ZMod q)) (J'.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y W) ≤ 20 * sc.e := by
  subst hq
  subst hs
  have hX : (fun o => ((W o).val : ZMod q)) = W := funext fun o => ZMod.natCast_zmod_val (W o)
  rw [hX]
  show dist (J.Y W) (J'.Y W) ≤ 20 * sc.e
  refine J.y_distance_bound_low_disagreement w J' hW hW ?_
  have : (fun ω => lift_vec_to_O W ω ≠ lift_vec_to_O W ω) = fun _ => False := funext fun ω => by simp
  rw [this]
  have hτ := sc.tau_positive_2
  simp [probability_x]
  positivity

theorem sqrt_coefficient_inequality (P I : ℕ) (hP : 1 ≤ P) {e t sc_inv_t_pow_a : ℝ} (he : 0 ≤ e) (ht : 0 < t) (positive_definite_lattice_reduction_holds : 54 * e ≤ sc_inv_t_pow_a) :
    (4 * e + 22 / t) * (P + I) + Real.sqrt P * (28 * e + 4 / t) + Real.sqrt I * (22 * e + 22 / t) ≤
      (2 * P + I) * (sc_inv_t_pow_a + 30 / t) := by
  set p := Real.sqrt (P : ℝ) with poly_map_exists
  set s := Real.sqrt (I : ℝ) with h_sigma_over_sqrt_m
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = I := Real.sq_sqrt hI0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rw [poly_map_exists]; exact Real.one_le_sqrt.mpr hP1
  have hpP : p ≤ P := by nlinarith
  have h_sym_in_implies : s ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp [h_sigma_over_sqrt_m]
    · have : (1 : ℝ) ≤ I := by exact_mod_cast h
      have : 1 ≤ s := by rw [h_sigma_over_sqrt_m]; exact Real.one_le_sqrt.mpr this
      nlinarith
  have h_linear_bound_2 : 22 * s ≤ 8 * I + 34 := by nlinarith [sq_nonneg (s - 11 / 8)]
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have blocks_eq : 22 / t = 22 * u := by rw [hu]; ring
  have h4 : 4 / t = 4 * u := by rw [hu]; ring
  have t_pow_bound_2 : 30 / t = 30 * u := by rw [hu]; ring
  rw [blocks_eq, h4, t_pow_bound_2]
  have ceiling_quotient_formula : p * (28 * e + 4 * u) ≤ P * (28 * e + 4 * u) := mul_le_mul_of_nonneg_right hpP (by positivity)
  have degree_formula_local_embedding_approximation : s * (22 * e) ≤ I * (22 * e) := mul_le_mul_of_nonneg_right h_sym_in_implies (by positivity)
  have unit_shift_lemma : (22 * s) * u ≤ (8 * I + 34) * u := mul_le_mul_of_nonneg_right h_linear_bound_2 hu0.le
  have pair_four_eq_neg_2 : 34 * u ≤ 34 * P * u := by nlinarith
  have pair_five_eq_inv : (2 * P + I) * (54 * e) ≤ (2 * P + I) * sc_inv_t_pow_a := mul_le_mul_of_nonneg_left positive_definite_lattice_reduction_holds (by positivity)
  have bounded_isotropic_set_cardinality : 0 ≤ e * P := by positivity
  have ackermann_7_realization : 0 ≤ e * I := by positivity
  nlinarith

theorem sqrt_weighted_cauchy_schwarz {P I A C : ℝ} (hP : 0 ≤ P) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.sqrt (P * A ^ 2 + I * C ^ 2) ≤ Real.sqrt P * A + Real.sqrt I * C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hP
  have h2 := Real.sq_sqrt hI
  have h3 : 0 ≤ Real.sqrt P * A * (Real.sqrt I * C) := by positivity
  have : (Real.sqrt P * A + Real.sqrt I * C) ^ 2 =
      Real.sqrt P ^ 2 * A ^ 2 + Real.sqrt I ^ 2 * C ^ 2 + 2 * (Real.sqrt P * A * (Real.sqrt I * C)) := by ring
  rw [this, h1, h2]
  linarith

theorem error_bound_from_energy {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) (he : sc.e ≤ (sc.T ^ 1)⁻¹) : 54 * sc.e ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
  have analytic_approx : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) analytic_approx
  have h4 : (2916 : ℝ) ≤ 10 ^ 4 := by norm_num
  have h_iterate_product_bound : (10 : ℝ) ^ 4 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have obtain_hyp : (2916 : ℝ) ≤ sc.T := le_trans (le_trans h4 h_iterate_product_bound) analytic_approx
  have not_in_t1 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) obtain_hyp
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [pow_one] at he
  have hsq : (54 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) h_t_pos_2.le]
    calc (54 : ℝ) ^ 2 = 2916 := by norm_num
      _ ≤ sc.T := obtain_hyp
  have h23 : Real.sqrt sc.T ≤ sc.T ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le not_in_t1 (by norm_num)
  have hmul : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T = sc.T ^ (2 / 3 : ℝ) := by
    have := Real.rpow_add h_t_pos_2 (-((1 / 3 : ℝ) ^ 1)) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpos : 0 < sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_pos_of_pos h_t_pos_2 _
  have h1 : 54 * sc.e ≤ 54 * sc.T⁻¹ := by linarith
  have h2 : 54 * sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_t_pos_2, hmul]; linarith
  linarith


theorem bundle_section_ext {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y; cases y'; cases h; rfl

theorem zero_of_vanishing_on_subsingleton {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Subsingleton Γ] {Z : product_finite_type → Γ} {y : w.A.M.F}
    (hf : stabilizer_of_coloring Z y) (hm : y.step_mean = 0) : y = 0 := by
  have hinv : global_stabilizer y := fun g => hf g (funext fun _ => Subsingleton.elim _ _)
  have hN : is_nonpositive_on_special_set y := zero_norm_implies_special_property hm
  have h1 : inner_product_form y y ≤ 0 := hN y hinv
  rw [norm_sq_eq_sq_norm] at h1
  have h2 : norm_from_origin y = 0 := by nlinarith [norm_nonneg_normed_cone_structure_3 y]
  exact norm_eq_zero_iff_normed_cone_structure.mp h2

theorem main_scheduling_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] [IsEmpty Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q) (hT : zmod_equidistribution_main.sieve_condition sc)
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (hk : 3 ≤ k) (wi : ℤ)
    (existence_special_eigenvector : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) (t : ℝ≥0) (ht : 1 ≤ t) (R : ℕ)
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R)
    {st st' : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i)))
    (matrix_bundle_2 : ∀ α, w.field_sieve_data sc (Q α) (st α)) (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α))
    (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ) (he : 54 * sc.e ≤ zmod_equidistribution_main.sieve_decay_power sc 1) :
    corner_distance_structure (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi)
                               (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
                                 preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (encoding_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (zmod_equidistribution_main.sieve_decay_power sc 1 + 30 / t)) := by
  classical
  set congruence_vanishing_with_moment_data : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)) := fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with h_fin_family
  have h_apply_5 : Fintype.card Pl = 0 := Fintype.card_eq_zero
  have hσ : Fintype.card σ = Fintype.card h_pl_type := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum]
  have h_approx_cond_14 : ∀ v : ℤ, ∀ X : Box Q, e.rel_update v X = X := by
    intro v X; funext α
    exact e.box_translation_fixes_unconstrained v X α (fun ⟨π, _⟩ => isEmptyElim π)
  have hz : (fun v => preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data)) = fun _ => approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data := by
    funext v
    apply bundle_section_ext
    funext X
    show (approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data).Y (fun o => e.rel_update (ν v) (X o)) = (approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data).Y X
    simp only [h_approx_cond_14]
  rw [hz]
  intro X' hX'
  have h_sqrt_eq_zero : Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) = 0 := by simp
  rw [h_sqrt_eq_zero, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card h_pl_type) with hI | hI
  ·
    have h_sigma_exists : Fintype.card σ = 0 := by rw [hσ, hI]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h_sigma_exists
    have coordinate_satisfies_H := zero_of_vanishing_on_subsingleton (Z := X')
      ((preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data)).fix X' hX')
      ((preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data)).mean X' hX')
    have hz2 := zero_of_vanishing_on_subsingleton (Z := X')
      ((encoding_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).fix X' hX')
      ((encoding_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).mean X' hX')
    rw [coordinate_satisfies_H, hz2, dist_self, h_sigma_exists]; simp
  · have transition_matrix_existence : 0 < k := by omega
    have height_of_finite_family_nonneg : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
    have log_bound_32 : (0 : ℝ) < t := by exact_mod_cast height_of_finite_family_nonneg
    have hG : 0 ≤ sc.G := le_trans (by linarith [sc.sc_T_lower_bound]) sc.t_upper_bound
    have has_fderiv_proj : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R := by
      refine le_trans ?_ hR
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have h_coeff_filter : approximable_by_ball (approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data) (R / t) (Fintype.card σ * sc.e) :=
      box_packing_bound.box_packing_covering_bound           matrix_bundle_2 (⇑(Equiv.refl (Box Q))) (matrix_word_data.equiv_is_valid _) height_of_finite_family_nonneg has_fderiv_proj
    have h_witt_cond : good_point_condition_predicate_height_bounds ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
      refine ⟨?_, fun v => ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
      · have := existence_special_eigenvector v
        intro h
        apply this
        simp only at h
        linarith
    have hX : uniform_random_variable (fun o => e.ex a wi (X' o)) := composition_preserves_property_predicate_height_bounds (e.box_lifting_is_valid ha wi) X' hX'
    have h1 := approximation_bound_single          hν h_witt_cond transition_matrix_existence height_of_finite_family_nonneg (approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data) h_coeff_filter _ hX
    have h2 : dist ((approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data).Y fun o => e.ex a wi (X' o))
        ((encoding_sum_construction e ha (fun α   => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X') ≤
        20 * sc.e * Real.sqrt   (Fintype.card h_pl_type) := by
      rw [box_eval_reindex_eq e congruence_vanishing_with_moment_data _ hX, Y_component_compatibility e ha _ _ X' hX']
      have h_val_bound_6 : uniform_random_variable fun o => box_to_family_forward e a Q (X' o) :=
        composition_preserves_property_predicate_height_bounds                 (matrix_word_data.equiv_is_valid (box_family_equiv e a Q)) X' hX'
      have hU : uniform_random_variable fun o => box_to_family e Q (e.ex a wi (X' o)) :=
        composition_preserves_property_predicate_height_bounds                 (matrix_word_data.equiv_is_valid (box_equiv_family e Q)) _ hX
      obtain ⟨h_indep_55, i_eq_map⟩ := indep_pi_iff.mp h_val_bound_6
      obtain ⟨hUc, -⟩ := indep_pi_iff.mp hU
      set dual_pair_condition_orthogonal_partial_sums_bilinear_forms := box_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) with h_extra_hypothesis_4
      have hx : ∀ β, stabilizer_of_coloring (fun o => box_to_family_forward e a Q (X' o) β)
          ((reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data β).Y fun o => box_to_family e Q (e.ex a wi (X' o)) β) ∧
          ((reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data β).Y fun o => box_to_family e Q (e.ex a wi (X' o)) β).step_mean = 0 := by
        rintro (π | i)
        · exact isEmptyElim π
        · refine ⟨((reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data (.inr i)).fix _ (hUc _)).mono fun ω ω' h => ?_, (reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data (.inr i)).mean _ (hUc _)⟩
          show box_to_family e Q (e.ex a wi (X' ω)) (.inr i) = box_to_family e Q (e.ex a wi (X' ω')) (.inr i)
          have h' : box_to_family_forward e a Q (X' ω) (.inr i) = box_to_family_forward e a Q (X' ω') (.inr i) := h
          rw [exponentiation_commutes_inr, exponentiation_commutes_inr, h']
      have hx' : ∀ β, stabilizer_of_coloring (fun o => box_to_family_forward e a Q (X' o) β) ((dual_pair_condition_orthogonal_partial_sums_bilinear_forms β).Y fun o => box_to_family_forward e a Q (X' o) β) ∧
          ((dual_pair_condition_orthogonal_partial_sums_bilinear_forms β).Y fun o => box_to_family_forward e a Q (X' o) β).step_mean = 0 :=
        fun β => ⟨(dual_pair_condition_orthogonal_partial_sums_bilinear_forms β).fix _ (h_indep_55 β), (dual_pair_condition_orthogonal_partial_sums_bilinear_forms β).mean _ (h_indep_55 β)⟩
      obtain ⟨hd, -, -⟩ := additive_combinatorics_sieve.product_dist_and_barycenter w.A i_eq_map hx hx'
      have log_height_bound : ∀ β, dist ((reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data β).Y fun o => box_to_family e Q (e.ex a wi (X' o)) β)
          ((dual_pair_condition_orthogonal_partial_sums_bilinear_forms β).Y fun o => box_to_family_forward e a Q (X' o) β) ^ 2 ≤ (20 * sc.e) ^ 2 := by
        rintro (π | i)
        · exact isEmptyElim π
        · have hq : Q (e (Sum.inr i)) = e.rescale_modulus a Q (e (Sum.inr i)) := by
            simp [root_continuity_and_factorization.rescale_modulus]
          have hW : uniform_random_variable fun o => (box_to_family_forward e a Q (X' o) (.inr i) : ZMod (e.rescale_modulus a Q (e (Sum.inr i)))) := h_indep_55 (.inr i)
          have moller_column_decomposition := flat_equivariant_dist_bound hq (hst i) (matrix_bundle_2 (e (Sum.inr i))) (J' (e (Sum.inr i))) hW
          have h_sum_elim_eq : (fun o => box_to_family e Q (e.ex a wi (X' o)) (.inr i)) =
              fun o => (((box_to_family_forward e a Q (X' o) (.inr i) : ZMod (e.rescale_modulus a Q (e (Sum.inr i))))).val :
                ZMod (Q (e (Sum.inr i)))) := funext fun o => exponentiation_commutes_inr e Q a wi (X' o) i
          have h0 := dist_nonneg (x := (reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data (.inr i)).Y fun o => box_to_family e Q (e.ex a wi (X' o)) (.inr i))
            (y := (dual_pair_condition_orthogonal_partial_sums_bilinear_forms (.inr i)).Y fun o => box_to_family_forward e a Q (X' o) (.inr i))
          have hle : dist ((reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data (.inr i)).Y fun o => box_to_family e Q (e.ex a wi (X' o)) (.inr i))
              ((dual_pair_condition_orthogonal_partial_sums_bilinear_forms (.inr i)).Y fun o => box_to_family_forward e a Q (X' o) (.inr i)) ≤ 20 * sc.e := by
            show dist ((matrix_bundle_2 (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => box_to_family e Q (e.ex a wi (X' o)) (.inr i))
              ((J' (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => box_to_family_forward e a Q (X' o) (.inr i)) ≤ 20 * sc.e
            rw [h_sum_elim_eq]
            exact moller_column_decomposition
          exact pow_le_pow_left₀ h0 hle 2
      have hsum : dist ((approximation_data_field_sieve_construction.iInf_mem_x (reindex_family_by_sum_decomposition e congruence_vanishing_with_moment_data)).Y fun o => box_to_family e Q (e.ex a wi (X' o)))
          ((approximation_data_field_sieve_construction.iInf_mem_x dual_pair_condition_orthogonal_partial_sums_bilinear_forms).Y fun o => box_to_family_forward e a Q (X' o)) ^ 2 ≤ Fintype.card h_pl_type * (20 * sc.e) ^ 2 := by
        calc _ = _ := hd
          _ ≤ ∑ _β : Pl ⊕ h_pl_type, (20 * sc.e) ^ 2 := Finset.sum_le_sum fun β _ => log_height_bound β
          _ = _ := by simp [Fintype.card_sum]
      have hnn : 0 ≤ 20 * sc.e * Real.sqrt (Fintype.card h_pl_type) := by
        have := sc.chain_edge_lengths_positive; positivity
      rw [← Real.sqrt_sq dist_nonneg (x := _), show 20 * sc.e * Real.sqrt (Fintype.card h_pl_type) =
        Real.sqrt (Fintype.card h_pl_type * (20 * sc.e) ^ 2) by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by have := sc.chain_edge_lengths_positive; positivity)]; ring]
      exact Real.sqrt_le_sqrt hsum
    have hn1 : (1 : ℝ) ≤ Fintype.card h_pl_type := by exact_mod_cast hI
    have hsn : Real.sqrt (Fintype.card h_pl_type) ≤ Fintype.card h_pl_type := by
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card h_pl_type))
      have h_coeff_eq_5 : 1 ≤ Real.sqrt (Fintype.card h_pl_type) := Real.one_le_sqrt.mpr hn1
      nlinarith
    have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
    calc dist _ _ ≤ dist ((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data).Y fun o => e.ex a wi (X' o))
            ((approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data).Y fun o => e.ex a wi (X' o)) +
          dist ((approximation_data_field_sieve_construction.iInf_mem_x congruence_vanishing_with_moment_data).Y fun o => e.ex a wi (X' o))
            ((encoding_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X') :=
          dist_triangle _ _ _
      _ ≤ (2 * (Fintype.card σ * sc.e) + 22 / t) + 20 * sc.e * Real.sqrt (Fintype.card h_pl_type) := add_le_add h1 h2
      _ ≤ Fintype.card σ * (zmod_equidistribution_main.sieve_decay_power sc 1 + 30 / t) := by
        rw [hσ]
        set n : ℝ := (Fintype.card h_pl_type : ℝ)
        have ceiling_quotient_formula : 20 * sc.e * Real.sqrt n ≤ 20 * sc.e * n := mul_le_mul_of_nonneg_left hsn (by positivity)
        have degree_formula_local_embedding_approximation : n * (54 * sc.e) ≤ n * zmod_equidistribution_main.sieve_decay_power sc 1 := mul_le_mul_of_nonneg_left he (by positivity)
        have unit_shift_lemma : 22 / (t : ℝ) ≤ n * (30 / t) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right log_bound_32]; nlinarith
        nlinarith [mul_nonneg he0 (by positivity : (0 : ℝ) ≤ n)]


end spectral_character_approximation.box_zmod_reindexing
