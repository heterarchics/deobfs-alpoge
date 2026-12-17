import Proofs.valuation_submodule_constructions
import Proofs.dvr_valuation_filtration
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.dvr_valuation_independence.C
open IntermediateField Set
open derivation_approximation_framework (tangent_space_structure cone_small_valuation type_g derivation_on_ideal_derivation_extension_algebraic uniform_random_variable ht height_one_le_derivation_approximation_framework valuation_le_height height_pos_derivation_approximation_framework)
open transcendence_main_conjectures.C (C_valuation_submodule_constructions_2 finite_trivializing_set_exists reduction_mod_W reduction_maps_element_into_image)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open Fintype (card)
open scoped Classical

theorem inductive_transcendence_basis_valuation_property (if_then_pick : transcendence_main_conjectures.C.transcendental_element_valuation_property) (ring_hom_sum_decomposition : transcendence_main_conjectures.C.local_ring_approximation_property) (ext : transcendence_main_conjectures.C.nonarchimedean_extension_exists) (extend_derivation_to_tensor : transcendence_main_conjectures.C.complex_finite_type_ranking) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : transcendence_main_conjectures.C.inductive_transcendence_basis_property_valuation_submodule_constructions := by
  intro d B hp k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval _ Θ b w kronecker_delta_index scale_integer_matrix cs h_theta_ne_zero kl tb
  obtain ⟨μ, mu_is_nonzero, μ1, μ2, h_mu_bound⟩ : ∃ μ : ValuationSubring K → ℕ, (∀ O, (∀ o, b o ∈ O) → 0 < μ O ∧ μ O ≤ w) ∧ (∀ O, ¬ (∀ o, b o ∈ O) → μ O = 0) ∧
      (∀ O, (∀ o, b o ∈ O) → cone_small_valuation D O 1 Θ 1 → μ O = 1) ∧ ∀ O, (∀ o, b o ∈ O) → ¬ cone_small_valuation D O 1 Θ 1 → μ O = w :=
    ⟨fun O => if ∀ o, b o ∈ O then if cone_small_valuation D O 1 Θ 1 then 1 else w else 0, fun O q => by simp only [if_pos q]; split_ifs <;> omega, fun O q => if_neg q,
      fun O q q' => (if_pos q).trans (if_pos q'), fun O q q' => (if_pos q).trans (if_neg q')⟩
  have pull_preserves_finite_type : finite_trivializing_set_exists k μ := ⟨insert Θ (Finset.univ.image b ∪ Finset.univ.image z), fun O _ h => μ2 O (fun o => h _ (by simp)) ⟨z, fun i => h _ (by simp), by
    rw [dual_derivations_evaluate_to_one teichmuller_rep_eval, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))⟩⟩
  have gb : ∀ o, b o * Θ ^ w ∈ C_valuation_submodule_constructions_2 D μ w := fun o => (((C_implies_main_result k K fg σ z D teichmuller_rep_eval).1 μ w).1 _).2 fun O height_data_distance π un => by
    by_cases q : ∀ o, b o ∈ O
    · by_cases q' : cone_small_valuation D O 1 Θ 1
      · have := (q'.pow w).smul (g' := b o) (γ' := 1) (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (q o))
        rw [mul_one] at this
        exact divisibility_power_monotone un (r := 0) (by rwa [pow_zero, mul_one]) (Nat.zero_le _)
      · rw [h_mu_bound O q q']
        exact kl o O height_data_distance π un
    · rw [μ1 O q, ceilDiv_zero]
      exact divisibility_power_monotone un (kl o O height_data_distance π un) (Nat.sub_le _ _)
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have index_three : b none ≠ 0 := (div_ne_zero_iff.1 (tb.1.ne_zero i₀)).2
  choose T T1 iterated_tower_bounds using existence_of_surjective_local_hom_adjoin_top σ valuation_extension_property_instance fg
  obtain ⟨O, u, i, A, m, t₀, m0, sigma_to_val_subring, nb, auxiliary_plus_conjecture_implies_conjecture, hμ, h_coeff, witt_vector_iterated_verschiebung⟩ := if_then_pick k K fg σ z D teichmuller_rep_eval (Option σ) b μ w w (card σ + 1) T pull_preserves_finite_type (fun O => by
      by_cases q : ∀ o, b o ∈ O
      · rw [if_pos q]; exact mu_is_nonzero O q
      · rw [if_neg q]; exact μ1 O q) ⟨kronecker_delta_index, _, b none * Θ ^ w, tb, mul_ne_zero index_three (pow_ne_zero _ h_theta_ne_zero), by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [mul_one]; exact gb none
      · rw [mul_right_comm, mul_div_cancel₀ _ index_three]; exact gb (some i)⟩ (by_contra fun q => tb.1.transcendental i₀ (mem_algebraicClosure_iff.1 (div_mem
        (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨some i₀, x⟩)) (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨none, x⟩))))) T1
  have ⟨monomial_weight, un, ⟨pi_pow_mem_A, E, lift_to_zmod_p_pow, _⟩, bounded_degree_galois_centralizer, _⟩ := nb
  obtain ⟨eisenstein_lambert_series, ch⟩ := bound_jacobian_scaling lifted_char_poly_eval teichmuller_rep_eval lift_to_zmod_p_pow
  obtain ⟨height_data_distance, valuation_subring_from_family, -, -, -, q⟩ := valuation_extension_property_instance k K fg σ O u i monomial_weight
  obtain ⟨S, _, _, φ, sj, lo, card_le_pow_self, top⟩ := iterated_tower_bounds O u i monomial_weight
  obtain ⟨element_of_S_j, tsum_power_series⟩ := q S φ (fun j => φ ⟨u j, valuation_subring_from_family j⟩) sj lo card_le_pow_self fun j => ⟨valuation_subring_from_family j, rfl⟩
  obtain ⟨Δ, lifted_char_poly_result, -⟩ := (lifted_char_poly_eval k S element_of_S_j _ _ tsum_power_series).1
  obtain ⟨t, gt, v1⟩ : ∃ t, type_g E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ (card σ + 1)) t ∧ O.valuation (u i ^ m * t) = 1 :=
    ⟨t₀ / wronskian_det_derivation_valuation_bounds_6 D u ^ m, fun U d π p => by rw [div_mul_eq_mul_div]; exact (ch U _ _ _).1 (h_coeff U d π p), by
      rw [← mul_div_assoc, mul_comm, map_div₀, witt_vector_iterated_verschiebung, map_pow, div_self (pow_pos (valuation_nonneg_of_nonzero eisenstein_lambert_series) m).ne']⟩
  have choice_I2_lower_bound : ∀ U, (ht (Subtype.val : A → K) U)⁻¹ ≤ 1 := fun U => inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ U)
  have ga : ∀ o : Option A, type_g E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    rw [mul_assoc]
    refine (gt U d π p).smul ((mul_le_mul' (show _ ≤ ht (Subtype.val : A → K) U from ?_) (pow_le_pow_right_of_le_one' (choice_I2_lower_bound U) (show 2 ≤ card σ + 1 by omega))).trans_eq ?_)
    · cases o with
      | none => exact (map_one U.valuation).trans_le (height_one_le_derivation_approximation_framework _ U)
      | some a => exact valuation_le_height (Subtype.val : A → K) U a
    · rw [pow_two, mul_inv_cancel_left₀ (height_pos_derivation_approximation_framework _ U).ne']
  choose r1 r2 real_inequality_convexity using fun o => ring_hom_sum_decomposition k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo card_le_pow_self lift_to_zmod_p_pow monomial_weight un (fun j => ⟨valuation_subring_from_family j, rfl⟩) lifted_char_poly_result A μ _ m m0 nb pull_preserves_finite_type hμ (ga o)
  obtain ⟨ν, weight_bound_mul, nu_nonzero_parabolic, h_intro_assumption_3⟩ : ∃ ν : ValuationSubring K → ℕ, ν O = 0 ∧ (∀ U, μ U = 1 → ν U = 1) ∧ ∀ U ≠ O, μ U ≠ 1 → ν U = m + 1 :=
    ⟨fun U => if μ U = 1 then 1 else if U = O then 0 else m + 1, (if_neg (by omega)).trans (if_pos rfl), fun U q => if_pos q, fun U q q' => (if_neg q').trans (if_neg q)⟩
  have h_measure_positive : ∀ U ≠ O, 0 < ν U := fun U q => (em (μ U = 1)).elim (fun x => (nu_nonzero_parabolic U x).ge) fun x => (h_intro_assumption_3 U q x).symm ▸ m.succ_pos
  have rr := fun m g => (((C_implies_main_result k K fg σ u E lift_to_zmod_p_pow).1 ν m).1 g)
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, -⟩ := nat_sub_ceil_div_one m0
  obtain ⟨four_element_fin_vector, -, shifted_cl_index, -⟩ := nat_sub_ceil_div_one m.succ_pos
  have val_polynomial_sup : ∀ o : Option A, type_g E ν m (fun _ => 1) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    have := (ga o U d π p).mono (choice_I2_lower_bound U)
    by_cases x : μ U = 1
    · rwa [nu_nonzero_parabolic U x, ← x]
    · rcases eq_or_ne U O with rfl | y
      · rwa [weight_bound_mul, ← sigma_to_val_subring]
      · rw [h_intro_assumption_3 U y x, c2, ← matrix_divisibility_implies_subspace_preservation]
        exact (r1 o U y d).1 π p
  have g1 : type_g E ν (m + 1) (fun _ => 1) (t * (u i)⁻¹) := fun U d π p => by
    rcases eq_or_ne U O with rfl | y
    · refine ⟨u, valuation_subring_from_family, ?_⟩
      rw [weight_bound_mul, ceilDiv_zero, Nat.sub_zero, dual_derivations_evaluate_to_one lift_to_zmod_p_pow, map_one, one_pow, mul_one, map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (un.2.2 π p.2.1) _)).trans_eq (Eq.trans ?_ v1)
      rw [← map_pow, ← map_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ un.1, mul_comm]
    have l : m - m ⌈/⌉ μ U ≤ m + 1 - (m + 1) ⌈/⌉ ν U ∧ m - m ⌈/⌉ ν U ≤ m + 1 - (m + 1) ⌈/⌉ ν U := by
      by_cases x : μ U = 1
      · rw [nu_nonzero_parabolic U x, x, c1, Nat.sub_self]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [h_intro_assumption_3 U y x, shifted_cl_index]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    by_cases x : ∀ a ∈ A, a ∈ U
    · have := (val_polynomial_sup none U d π p).mul ((r1 none U y d).2 x)
      rw [mul_one, mul_right_comm, Option.elim_none, one_mul] at this
      exact divisibility_power_monotone p this l.2
    · exact divisibility_power_monotone p (compose_choice lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance lift_to_zmod_p_pow pi_pow_mem_A i d p x (gt U d π p)) l.1
  obtain ⟨β, eβ⟩ : ∃ β : Option A → S, ∀ o, β o = φ ⟨_, r2 o⟩ := ⟨_, fun _ => rfl⟩
  have h_beta_3 : β none ≠ 0 := (eβ none).trans_ne ((local_hom_valuation_characterization lo _).2 ((congrArg (fun x => O.valuation (u i ^ m * x)) (one_mul t)).trans v1))
  have h_beta_le_iterate : ∀ o, β o ∈ reduction_mod_W φ (u i) E ν m := fun o => ⟨_, ⟨_, (rr _ _).2 (val_polynomial_sup o), rfl⟩, (eβ o).symm⟩
  have beta_plus_one_le_iter : β none ∈ reduction_mod_W φ (u i) E ν (m + 1) := ⟨_, ⟨_, (rr _ _).2 g1, by
    have := un.1
    change u i ^ (m + 1) * (t * (u i)⁻¹) = u i ^ m * (1 * t)
    field_simp
    ring⟩, (eβ none).symm⟩
  have eval_rename_sum_exists : ∀ o, derivation_approximation_framework.uniform_derivation_bound Δ m (β o) := fun o => (eβ o).symm ▸ real_inequality_convexity o
  have gen : ∀ X : Set S, range β ⊆ X → adjoin k {a | ∃ g ∈ X, ∃ g' ∈ X, a = g / g'} = ⊤ := fun X h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, h ⟨some ⟨a, auxiliary_plus_conjecture_implies_conjecture ha⟩, rfl⟩, _, h ⟨none, rfl⟩, eq_div_of_mul_eq h_beta_3 ?_⟩
    rw [eβ, eβ, ← map_mul]
    exact congrArg φ (Subtype.ext (show a.1 * (u i ^ m * (1 * t)) = u i ^ m * (a.1 * t) by ring)))))
  obtain ⟨large_exponent_constant, degree_formula_local_embedding_approximation, -⟩ := C_implies_main_result k S element_of_S_j _ _ Δ lifted_char_poly_result
  obtain ⟨f1, f2⟩ := degree_formula_local_embedding_approximation _ β m m0
  obtain ⟨n, exponential_growth_bounds_4, n0, y, g, ty, degree_bound_s, hg⟩ := hp k S element_of_S_j _ _ Δ lifted_char_poly_result (reduction_maps_element_into_image Δ m β) m scale_integer_matrix False.elim (card_complement_singleton_eq_d cs i) (fun U => Nat.one_pos.trans_le (le_max_left 1 _)) f1
    ((large_exponent_constant _ m).2.2.2 m0 ((Submodule.ne_bot_iff _).2 ⟨_, f2 eval_rename_sum_exists none, h_beta_3⟩)
      ⟨fun a => isAlgebraic_algebraMap (⟨a, (gen (C_valuation_submodule_constructions_2 Δ (reduction_maps_element_into_image Δ m β) m) (range_subset_iff.2 (f2 eval_rename_sum_exists))).ge mem_top⟩ : adjoin k _)⟩)
  obtain ⟨c, c0, a, hc⟩ := ext k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo card_le_pow_self lift_to_zmod_p_pow monomial_weight un (fun j => ⟨valuation_subring_from_family j, rfl⟩) lifted_char_poly_result ν _ _ β (fun o : Option {j // j ≠ i} => g * o.elim 1 y) m m0 n n0 scale_integer_matrix weight_bound_mul
    (fun e => h_beta_3 (congrFun e none)) (fun o => ⟨h_beta_le_iterate o, eval_rename_sum_exists o⟩) (gen _ subset_rfl) ⟨_, h_beta_3, beta_plus_one_le_iter⟩ fun o => hg _ (by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨j, rfl⟩)
  obtain ⟨h, h0, hh⟩ := extend_derivation_to_tensor k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo card_le_pow_self lift_to_zmod_p_pow monomial_weight un (fun j => ⟨valuation_subring_from_family j, rfl⟩) lifted_char_poly_result ν y g c a m n n0 scale_integer_matrix weight_bound_mul h_measure_positive ty degree_bound_s c0
    (fun j l => ⟨_, h_beta_3, (Nat.le_one_iff_eq_zero_or_eq_one.1 l).elim (fun e => e ▸ h_beta_le_iterate none) fun e => e ▸ beta_plus_one_le_iter⟩) fun J p q => hc J _ (span_power_commutes g y J p q)
  rw [card_complement_singleton_eq_d cs i] at hh
  obtain ⟨N, denominator_bound_bound_expression_positivity⟩ : ∃ N, (d + 3) * n + 1 = N := ⟨_, rfl⟩
  rw [denominator_bound_bound_expression_positivity] at hh
  have valuation_bound_submodule : 0 < N := denominator_bound_bound_expression_positivity ▸ Nat.succ_pos _
  have : ∀ j, ∃ (G : K) (x : O), type_g E ν N (fun _ => 1) G ∧ u i ^ N * G = x ∧ φ x = h * if q : j = i then 1 else y ⟨j, q⟩ := fun j => by
    obtain ⟨x, ⟨G, a1, a2⟩, a3⟩ := hh (if q : j = i then 1 else y ⟨j, q⟩) (by
      split_ifs with q
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    exact ⟨G, x, (rr _ _).1 a1, a2, a3⟩
  choose G x wronskian_valuation_bounds G2 valuation_power_algebraic using this
  have x1 : φ (x i) = h := by rw [valuation_power_algebraic, dif_pos rfl, mul_one]
  have C0prime_lower_bound := (local_hom_valuation_characterization lo _).1 (x1.trans_ne h0)
  have theta_nonvanishing_teichmuller_lift_congruence : (u i * (Θ / wronskian_det_derivation_valuation_bounds_6 D u)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero un.1 (div_ne_zero h_theta_ne_zero eisenstein_lambert_series))
  have fa : ∀ j U, derivation_on_ideal_derivation_extension_algebraic k U → ∀ π, uniform_random_variable U π → cone_small_valuation D U N (x j / (u i * (Θ / wronskian_det_derivation_valuation_bounds_6 D u)) ^ N * Θ ^ N * π ^ (N - N ⌈/⌉ ν U)) 1 := fun j U d π p => (ch U _ _ _).2 (by
    convert wronskian_valuation_bounds j U d π p using 1
    have := un.1
    rw [← G2, mul_pow, div_pow]
    field_simp)
  refine ⟨N, valuation_bound_submodule, by rw [← denominator_bound_bound_expression_positivity]; nlinarith, fun j => x j / (u i * (Θ / wronskian_det_derivation_valuation_bounds_6 D u)) ^ N, transcendence_basis_from_local_hom teichmuller_rep_eval.tb lo card_le_pow_self (i := i) ?_ ty.1 fun j => ?_, fun U d j l => ⟨fun π p => ?_, fun q => ?_⟩⟩
  · obtain ⟨o, q⟩ := not_forall.1 fun q => (mu_is_nonzero O q).1.ne' sigma_to_val_subring
    have := ((height_function_diameter_properties_from_analyticity k K fg σ u E lift_to_zmod_p_pow O height_data_distance).2.1 u i _ _ _ monomial_weight un).1 ((ch O _ _ _).1 (gt_degree_membership un ((nat_sub_ceil_div_one kronecker_delta_index).2.2.2 w kronecker_delta_index) (kl o O height_data_distance _ un) (not_le.1 ((O.valuation_le_one_iff _).not.2 q)).le))
    rw [dual_derivations_evaluate_to_one lift_to_zmod_p_pow, map_one, pow_one, pow_one, mul_one] at this
    rw [map_div₀, C0prime_lower_bound, one_lt_div₀ (valuation_nonneg_of_nonzero theta_nonvanishing_teichmuller_lift_congruence), map_pow, map_mul]
    exact pow_lt_one₀ zero_le ((mul_le_of_le_one_right' this).trans_lt un.2.1) valuation_bound_submodule.ne'
  · have n1 : (x i : K) ≠ 0 := fun e => by simp [e] at C0prime_lower_bound
    have e : x j / (u i * (Θ / wronskian_det_derivation_valuation_bounds_6 D u)) ^ N / (x i / (u i * (Θ / wronskian_det_derivation_valuation_bounds_6 D u)) ^ N) = x j / x i := div_div_div_cancel_right₀ theta_nonvanishing_teichmuller_lift_congruence _ _
    have q : (x j / x i : K) ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀, C0prime_lower_bound, div_one]; exact O.valuation_le_one _)
    refine ⟨e.symm ▸ q, mul_left_cancel₀ h0 ?_⟩
    have := valuation_power_algebraic j
    rw [dif_neg j.2] at this
    rw [← this, ← x1, ← map_mul]
    exact congrArg φ (Subtype.ext ((congrArg (x i * · : K → K) e).trans (mul_div_cancel₀ _ n1)))
  · exact divisibility_power_monotone p (fa j U d π p) (by rw [Pi.zero_apply, ceilDiv_zero]; exact Nat.sub_le _ _)
  · obtain ⟨π, p⟩ := pair_AD_satisfies d.1
    have := fa j U d π p
    rwa [nu_nonzero_parabolic U (μ2 U q (gt_degree_membership p ((nat_sub_ceil_div_one valuation_bound_submodule).2.2.2 _ (h_measure_positive U fun e => (mu_is_nonzero U q).1.ne' (e ▸ sigma_to_val_subring))) this l)), (nat_sub_ceil_div_one valuation_bound_submodule).1, Nat.sub_self, pow_zero, mul_one] at this
end transcendence_main_conjectures.dvr_valuation_independence.C
