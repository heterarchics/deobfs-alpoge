import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace valuation_reduction_properties

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]

theorem valuation_shift_equiv (hM : valuation_multiplicative_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) {a : K} (ha : a ≠ 0) :
    Q.upper_tail_sup 1 a ↔ a ∈ Q.R ∧ a⁻¹ ∉ Q.R := by
  rw [hR k K Q a, hR k K Q a⁻¹, Q.iff_le_valuation ha, Q.iff_le_valuation ha, Q.iff_le_valuation (inv_ne_zero ha),
    Q.valuation_inv_negates hM ha]
  omega

theorem valuation_product_closure (hM : valuation_multiplicative_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Q.upper_tail_sup 0 (f i)) : Q.upper_tail_sup 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp [Q.height_one_valuation_one hM])
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have := Q.field_valuation_mul hM (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

theorem valuation_pow_multiple (hM : valuation_multiplicative_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) {n : ℤ} {a : K} (ha : Q.upper_tail_sup n a) (m : ℕ) :
    Q.upper_tail_sup (m * n) (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [Q.height_one_valuation_one hM])
  | succ m ih =>
    rw [pow_succ]
    have := Q.field_valuation_mul hM ih ha
    convert this using 1
    push_cast
    ring

theorem valuation_one_power (hM : valuation_multiplicative_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) {a : K} (ha : Q.upper_tail_sup 1 a) {m : ℕ} (hm : 0 < m) :
    Q.upper_tail_sup 1 (a ^ m) := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact Q.val_mono_valuation_algebraic_properties_3 (by linarith) (valuation_pow_multiple hM Q ha m)

theorem exists_valuation_avoiding_k (morphism_evaluation_at_points : valuation_finite_support) (hD : valuation_separation) (hP : valuation_degree_formula_reduced_basis_valuation) {a : K}
    (ha : ∀ c : k, a ≠ algebraMap k K c) : ∃ Q : valuation_subring_data_reduced_basis_valuation k K, Q.upper_tail_sup 1 a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  by_contra hno
  have hle : ∀ Q : valuation_subring_data_reduced_basis_valuation k K, Q.to_fin_conversion a ≤ 0 := fun Q => by
    by_contra hpos
    exact hno ⟨Q, (Q.iff_le_valuation ha0).2 (by omega)⟩
  obtain ⟨hfin, degree_bound_eq_2⟩ := hP k K a ha
  have total_coeff_degree := hD k K a ha0
  have h1 : (reduced_basis_valuation.property_closed_under_division k a).derivation_negativity_degree = -(reduced_basis_valuation.property_closed_under_division k a).degree_2 := by
    unfold reduced_basis_valuation.divisor_data.derivation_negativity_degree reduced_basis_valuation.divisor_data.degree_2
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [valuation_agrees_with morphism_evaluation_at_points ha0 Q]
    exact max_eq_right (by linarith [hle Q])
  have h2 : 0 < Module.finrank (IntermediateField.adjoin k {a}) K := Module.finrank_pos
  omega

theorem frame_valuation_divisibility (hC : conjecture_bundle_reduced_basis_valuation) (hV : Val.entropy_admissibility) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : tower_solution X b) {w : ℕ} (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) (l : Fin s)
    (y : valuation_subring_data_reduced_basis_valuation k K) (hy : y.upper_tail_sup 1 (X.x - algebraMap k K (b l))) : y.upper_tail_sup 1 (φ * minimal_poly_product X b ^ w) := by
  obtain ⟨pred_trace, -, -, -, hO⟩ := hV.index_indicator k K X s b hB
  obtain ⟨-, -, hK, -, h_remainder_8⟩ := (hO y).2 (b l) hy
  have cont_diff_at_two := (hC.valuation_ring_membership k K _ φ).1 hφ y
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at cont_diff_at_two
  rw [hK] at cont_diff_at_two
  have kernel_nonzero : X.x - algebraMap k K (b l) ≠ 0 := by
    intro h
    apply pred_trace
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have he : 1 ≤ y.to_fin_conversion (X.x - algebraMap k K (b l)) := (y.iff_le_valuation kernel_nonzero).1 hy
  have h_deriv_formula : minimal_poly_product X b = (X.x - algebraMap k K (b l)) *
      ∏ j ∈ Finset.univ.erase l, (X.x - algebraMap k K (b j)) :=
    (Finset.mul_prod_erase _ (fun i => X.x - algebraMap k K (b i)) (Finset.mem_univ l)).symm
  have hd : y.upper_tail_sup (y.to_fin_conversion (X.x - algebraMap k K (b l))) (minimal_poly_product X b) := by
    rw [h_deriv_formula]
    have := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr le_rfl : y.upper_tail_sup (y.to_fin_conversion (X.x - algebraMap k K (b l))) _)
      (valuation_product_closure hC.valuation_log_index_multiplicative_height_valuation_decompositio y (Finset.univ.erase l) (fun j => X.x - algebraMap k K (b j)) fun j hj =>
        Or.inr (h_remainder_8 (b j) fun h => (Finset.ne_of_mem_erase hj) (hB.inj h)).symm.le)
    rwa [add_zero] at this
  have := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio cont_diff_at_two (valuation_pow_multiple hC.valuation_log_index_multiplicative_height_valuation_decompositio y hd w)
  refine y.val_mono_valuation_algebraic_properties_3 ?_ this
  have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have mv_poly_bounded : -((w : ℤ) * (y.to_fin_conversion (X.x - algebraMap k K (b l)) - 1)) +
      (w : ℤ) * y.to_fin_conversion (X.x - algebraMap k K (b l)) = w := by ring
  omega

end valuation_reduction_properties

theorem valuation_reduction_properties : theorem_type_6 := by
  intro hC hV K _ _ _ X s b hB w i hw hi φ hφ l
  classical
  obtain ⟨pred_trace, hfd, -, -, -⟩ := hV.index_indicator dual_algebraic_closure_Q K X s b hB
  have : FiniteDimensional (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K := hfd
  have adjoin_ne_bot : IntermediateField.adjoin dual_algebraic_closure_Q {X.x} ≠ ⊥ := by
    intro h
    have hx : X.x ∈ IntermediateField.adjoin dual_algebraic_closure_Q {X.x} :=
      IntermediateField.mem_adjoin_simple_self dual_algebraic_closure_Q X.x
    rw [h, IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact pred_trace (hc ▸ isAlgebraic_algebraMap c)
  have : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) :=
    (hC.intermediate_field dual_algebraic_closure_Q K _ adjoin_ne_bot).1
  have ha0 : ∀ c : dual_algebraic_closure_Q, X.x - algebraMap dual_algebraic_closure_Q K (b l) ≠ algebraMap dual_algebraic_closure_Q K c := by
    intro c hc
    apply pred_trace
    have : X.x = algebraMap dual_algebraic_closure_Q K (c + b l) := by rw [map_add, ← hc]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hane : X.x - algebraMap dual_algebraic_closure_Q K (b l) ≠ 0 := by simpa using ha0 0
  obtain ⟨Q, hQ⟩ := valuation_reduction_properties.exists_valuation_avoiding_k hC.valuation_finite_support_3 hC.valuation_sep hC.derivation_negativity_degree ha0
  let g := IntermediateField.AdjoinSimple.gen dual_algebraic_closure_Q X.x
  let u : IntermediateField.adjoin dual_algebraic_closure_Q {X.x} := g - algebraMap dual_algebraic_closure_Q _ (b l)
  have hu : algebraMap (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K u =
      X.x - algebraMap dual_algebraic_closure_Q K (b l) := by
    simp only [u, g, map_sub, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hane hu.symm
  let P := Q.restrict_2 (IntermediateField.adjoin dual_algebraic_closure_Q {X.x})
  have h_comap_iff := (valuation_reduction_properties.valuation_shift_equiv hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.valuation_ring_char Q hane).1 hQ
  have over_field : ∀ Q' : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q'.restrict_2 (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) = P →
      Q'.upper_tail_sup 1 (X.x - algebraMap dual_algebraic_closure_Q K (b l)) := by
    intro Q' hQ'
    have hR : ∀ z : IntermediateField.adjoin dual_algebraic_closure_Q {X.x},
        algebraMap _ K z ∈ Q'.R ↔ algebraMap _ K z ∈ Q.R := by
      intro z
      have : z ∈ (Q'.restrict_2 (IntermediateField.adjoin dual_algebraic_closure_Q {X.x})).R ↔ z ∈ P.R := by rw [hQ']
      simpa [P, valuation_subring_data_reduced_basis_valuation.restrict_2, ValuationSubring.mem_comap] using this
    rw [valuation_reduction_properties.valuation_shift_equiv hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.valuation_ring_char Q' hane, ← hu, ← map_inv₀, hR, hR, map_inv₀,
      hu]
    exact h_comap_iff
  have key_witness_u : P.upper_tail_sup 1 u := by
    rw [valuation_reduction_properties.valuation_shift_equiv hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.valuation_ring_char P hu0]
    have h1 : u ∈ P.R ↔ algebraMap _ K u ∈ Q.R := by
      simp [P, valuation_subring_data_reduced_basis_valuation.restrict_2, ValuationSubring.mem_comap]
    have h2 : u⁻¹ ∈ P.R ↔ algebraMap _ K u⁻¹ ∈ Q.R := by
      simp [P, valuation_subring_data_reduced_basis_valuation.restrict_2, ValuationSubring.mem_comap]
    rw [h1, h2, map_inv₀, hu]
    exact h_comap_iff
  have hψ : ∀ Q' : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q'.restrict_2 (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) = P →
      Q'.upper_tail_sup 1 ((φ * minimal_poly_product X b ^ w) ^ i) := fun Q' h =>
    valuation_reduction_properties.valuation_one_power hC.valuation_log_index_multiplicative_height_valuation_decompositio Q'
      (valuation_reduction_properties.frame_valuation_divisibility hC hV X b hB hw hφ l Q' (over_field Q' h)) hi
  have complex_sign_to_zmod2 : ∀ Q' : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q'.restrict_2 (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) = P →
      Q'.val ((φ * minimal_poly_product X b ^ w) ^ i) = 0 := fun Q' h =>
    Q'.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
      (by rw [map_zero, sub_zero]; exact hψ Q' h)
  obtain ⟨S, hS, h_deg, H_product_rule⟩ := hC.charpoly_product_over_places dual_algebraic_closure_Q (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K P
    ((φ * minimal_poly_product X b ^ w) ^ i) (fun Q' h => Q'.val_mono_valuation_algebraic_properties_3 (by norm_num) (hψ Q' h))
  have hd : 0 < Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K := Module.finrank_pos
  have logHeight_nat_bound : (LinearMap.mulLeft (IntermediateField.adjoin dual_algebraic_closure_Q {X.x})
      ((φ * minimal_poly_product X b ^ w) ^ i)).charpoly.natDegree =
      Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K := LinearMap.charpoly_natDegree _
  have h_nat_degree_bound_3 := LinearMap.charpoly_monic (LinearMap.mulLeft (IntermediateField.adjoin dual_algebraic_closure_Q {X.x})
      ((φ * minimal_poly_product X b ^ w) ^ i))
  have hrhs : ∏ Q' ∈ S, (Polynomial.X - Polynomial.C (Q'.val ((φ * minimal_poly_product X b ^ w) ^ i))) ^
      Q'.restricted_degree (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) =
      (Polynomial.X : dual_algebraic_closure_Q[X]) ^ ∑ Q' ∈ S, Q'.restricted_degree (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q' hQ' => ?_
    rw [complex_sign_to_zmod2 Q' ((hS Q').2 hQ'), map_zero, sub_zero]
  rw [hrhs] at H_product_rule
  have co_intertwining : ∀ j, j ≤ Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K →
      P.val ((LinearMap.mulLeft (IntermediateField.adjoin dual_algebraic_closure_Q {X.x})
        ((φ * minimal_poly_product X b ^ w) ^ i)).charpoly.coeff j) =
      ((Polynomial.X : dual_algebraic_closure_Q[X]) ^
        ∑ Q' ∈ S, Q'.restricted_degree (IntermediateField.adjoin dual_algebraic_closure_Q {X.x})).coeff j := by
    intro j hj
    have := congrArg (fun p : dual_algebraic_closure_Q[X] => p.coeff j) H_product_rule
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, logHeight_nat_bound] at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have htop := co_intertwining _ le_rfl
  rw [← logHeight_nat_bound, h_nat_degree_bound_3.coeff_natDegree, logHeight_nat_bound, Polynomial.coeff_X_pow] at htop
  have house_one_le_one_house_function_and_theta_polynomials : P.val (1 : IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) = 1 := by
    have := P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (1 : dual_algebraic_closure_Q)
    rwa [map_one] at this
  rw [house_one_le_one_house_function_and_theta_polynomials] at htop
  have hm : Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K =
      ∑ Q' ∈ S, Q'.restricted_degree (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) := by
    by_contra kernel_nonzero
    rw [ite_eq_right kernel_nonzero] at htop
    exact one_ne_zero htop
  have hsub := co_intertwining (Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K - 1) (by omega)
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hsub
  have htrace : Algebra.trace (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K ((φ * minimal_poly_product X b ^ w) ^ i) =
      -(LinearMap.mulLeft (IntermediateField.adjoin dual_algebraic_closure_Q {X.x})
        ((φ * minimal_poly_product X b ^ w) ^ i)).charpoly.coeff
          (Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K - 1) := by
    have : Nonempty (Fin (Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K)) :=
      ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ (Module.finBasis _ K),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
    rfl
  have hc1 := P.val_residue_exists hC.val_residue_approx
    (h_deg (Module.finrank (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K - 1))
  rw [hsub, map_zero, sub_zero] at hc1
  have transpose_bound : P.upper_tail_sup 1 (Algebra.trace (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K
      ((φ * minimal_poly_product X b ^ w) ^ i)) := by
    rw [htrace]
    exact P.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hc1
  have h_poly_exists_3 := (hV.polynomial_X_pow_times_renamed dual_algebraic_closure_Q K X s b hB w φ hφ i).1
  obtain ⟨q, hq⟩ :=
    Polynomial.X_sub_C_dvd_sub_C_eval (a := b l) (p := sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i))
  have hrel : Polynomial.aeval g (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)) -
      algebraMap dual_algebraic_closure_Q _ ((sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)).eval (b l)) =
        u * Polynomial.aeval g q := by
    have := congrArg (Polynomial.aeval g) hq
    simpa [u, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
  have h_g_le_n_2 : g ∈ P.R := by
    have hu' : u ∈ P.R := (hC.valuation_ring_char dual_algebraic_closure_Q _ P u).2 (P.val_mono_valuation_algebraic_properties_3 (by norm_num) key_witness_u)
    have : g = u + algebraMap dual_algebraic_closure_Q _ (b l) := by simp [u]
    rw [this]
    exact add_mem hu' (P.h_algebra_map_mem_3 (b l))
  have q_ne_zero_x : Polynomial.aeval g q ∈ P.R := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (P.h_algebra_map_mem_3 _) (pow_mem h_g_le_n_2 _)
  have h_upper_tail_5 : P.upper_tail_sup 1 (u * Polynomial.aeval g q) := by
    have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio key_witness_u ((hC.valuation_ring_char dual_algebraic_closure_Q _ P _).1 q_ne_zero_x)
    rwa [add_zero] at this
  rw [← hrel] at h_upper_tail_5
  have h_aeval : Polynomial.aeval g (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)) =
      Algebra.trace (IntermediateField.adjoin dual_algebraic_closure_Q {X.x}) K ((φ * minimal_poly_product X b ^ w) ^ i) := h_poly_exists_3
  rw [h_aeval] at h_upper_tail_5
  have hfin := P.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation transpose_bound h_upper_tail_5
  rw [sub_sub_cancel] at hfin
  exact P.valuation_algebra_map_one_iff_zero hC.trivial_on_base hfin

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
