module
public import Proofs.commuting_derivations_height
public import Proofs.padic_norm_ultraproduct
public import Proofs.valuation_ring_hom_properties_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois bounded_height_framework.V.main_implication_framework
open bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.modular_action_structure (valuation_nonneg_derivation_lift_properties norm_ge_prime_when_gt_one abs_or_padic_absolute_value abs_or_padic_apply)
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity (valuation_preserves_multiplication_valuation_ring_hom_and_derivations val_preserves_nat_pow)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : g ≤ g') (hX : X.size_bound_class g) : X.size_bound_class g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.1 j), fun l => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.2.1 l),
    fun i => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.2.2 i)⟩

private theorem has_derivatives_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {κ : Type} {u : κ → Derivation ℚ X.K X.K}
    (h : g ≤ g') (hu : X.vertical_independent g u) : X.vertical_independent g' u :=
  ⟨hu.1, hu.2.1, fun a i => approximation_monotone_in_degree_approximation_ring_operations h (hu.2.2 a i)⟩

private theorem ht_nonneg_derivation_lift_properties_4 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mono_exponent_x {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.valuation_compatibility_state_machine_expansion g e J) : X.valuation_compatibility_state_machine_expansion g' e' J := by
  obtain ⟨hS, hT, h_smooth_number_bound, symplectic_faithful⟩ := hX
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_smooth_number_bound.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have coroot_commutes_with_other_e : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨structure_degree_bound_monotone hg hS, ⟨fun l => ?_, fun i => ?_⟩, ⟨?_, fun k => ?_⟩,
    fun f hf => symplectic_faithful f (approximation_monotone_in_degree_approximation_ring_operations he hf)⟩
  · exact (hT.1 l).trans (mul_le_mul_of_nonneg_right hg' left_kernel_of_one_minus_eps)
  · exact (hT.2 i).trans (mul_le_mul_of_nonneg_right hg' left_kernel_of_one_minus_eps)
  · exact le_trans coroot_commutes_with_other_e h_smooth_number_bound.1
  · exact le_trans (mul_le_mul_of_nonneg_right coroot_commutes_with_other_e (ht_nonneg_derivation_lift_properties_4 _)) (h_smooth_number_bound.2 k)

private def mk_indep_data (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem derivation_linear_combination_height_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (shift_deriv : derivation_extension_and_span_characterization G)
    {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g n : ℕ} (hX : X.size_bound_class g) (u : Fin n → Derivation ℚ X.K X.K) (hu : X.vertical_independent g u)
    (f : Fin n → X.K) (hn : n ≤ g) (hf : ∀ i, bounded_dependence_with_constant g X.y (f i)) :
    bounded_dependence_with_constant (G (G (G g))) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 u f) := by
  obtain ⟨-, homogeneous_poly_deriv_at_zero, -⟩ := shift_deriv X g (Fin n) u hX hu
  have hmul := f_is_additive.1 (mk_indep_data X hX)
  have hentry : ∀ a i, bounded_dependence_with_constant (G (G g)) X.y (u a (f i) / f i) := by
    intro a i
    have h1 : bounded_dependence_with_constant (G g) X.y (u a (f i)) := homogeneous_poly_deriv_at_zero a (f i) (hf i)
    have h2 : bounded_dependence_with_constant (G g) X.y (f i)⁻¹ := (hmul g (f i) (f i) (hf i) (hf i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hmul (G g) (u a (f i)) (f i)⁻¹ h1 h2).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G g) := by
    rw [Fintype.card_fin]
    exact hn.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)
  exact (f_is_additive.2.1 (mk_indep_data X hX) (G (G g)) (Fin n)).2 (Matrix.of fun a i => u a (f i) / f i) hcard
    fun a i => hentry a i

private theorem finset_property_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g')
    (hΦ : X.fiber_data_structure g Φ) :
    X.fiber_data_structure g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => approximation_monotone_in_degree_approximation_ring_operations h (hΦ.1.2 x hx)⟩, hΦ.2.1, hΦ.2.2⟩

private theorem set_mem_self {G : ℕ → ℕ} (f_is_additive : size_bound_class.entropy_admissibility G) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) :
    X.vertical_independent (G g) X.D := by
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc j hj
    have key : ∀ u : Finset (Fin X.s),
        (∑ i ∈ u, c i • X.D i) (X.T j) = ∑ i ∈ u, c i * X.D i (X.T j) := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
    have h := key s
    rw [hc, Finset.sum_eq_single j] at h
    · simpa [X.dual] using h.symm
    · intro i _ hij
      simp [X.dual, hij]
    · intro hjs
      exact absurd hj hjs
  · have hT := hX.size.2.2 i
    have hc := (f_is_additive.1 (mk_indep_data X hX) g (X.T i) (X.T i) hT hT).2.2.2.2.2
    rw [X.dual]
    split_ifs
    · have h1 := hc 1 (by simpa using Nat.one_le_two_pow)
      simp only [Int.cast_one] at h1
      exact h1
    · have h0 := hc 0 (by simp)
      simp only [Int.cast_zero] at h0
      exact h0

private theorem positive_val_implies_membership {K : Type} [Field K] {z : valuation_data_diophantine_approximation_framework_2 K ℚ} {w : Option Nat.Primes}
    {x : K} (hx : 0 < weighted_norm_adelic_transcendence_setup w (z.val x)) : x ∈ z.A ∧ x ≠ 0 := by
  have h0 : weighted_norm_adelic_transcendence_setup w (0 : ℚ) = 0 := by
    rw [← abs_or_padic_apply]
    exact map_zero _
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_of_not_mem_eq_zero z h, h0] at hx
    exact lt_irrefl 0 hx
  · rintro rfl
    rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z, h0] at hx
    exact lt_irrefl 0 hx

private theorem log_inequality_from_product {x_value w_log_var delta_pos a tower_function_growth_tower_construction c generator_difference_2 : ℝ} (hc : x_value = c) (hcpos : 0 < c) (hΔ : 0 < delta_pos)
    (hd : 0 < generator_difference_2) (ha : 0 ≤ a) (hb : 0 ≤ tower_function_growth_tower_construction) (hR : a * tower_function_growth_tower_construction = delta_pos * c * generator_difference_2) (hle : tower_function_growth_tower_construction ≤ w_log_var) :
    Real.log x_value + Real.log delta_pos ≤ Real.log w_log_var + Real.log a - Real.log generator_difference_2 := by
  subst hc
  have hpos : 0 < a * tower_function_growth_tower_construction := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hb' : 0 < tower_function_growth_tower_construction := lt_of_le_of_ne hb fun h => by
    rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' hb'.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul hΔ.ne' hcpos.ne'] at h1
  have h2 := Real.log_le_log hb' hle
  linarith

theorem lift_preserves_property_d_derivation_lift_properties_3 : localization_implication := by
  classical
  intro G G' hGG' f_is_additive values shift_deriv volume pm_map_sigma_mul_G_identity split integral_operator X E Φ b r g t D v J h_val_compat_2 hΦ commutator_in_r ht
    h_eval_div_mono hD h_indep_embedding h_split_4 hvt
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  have hle : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.iterate_monotone_in_exponent_height_bounds_transfer hk le_rfl).trans (hGG'.2 g)
  have hX : X.size_bound_class g := h_val_compat_2.1
  have h_g_dominates : g ≤ G g := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
  have hg2 : g ≤ G (G g) := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g
  have h_ready_result : X.valuation_compatibility_state_machine_expansion (G g) (G (G g)) J := mono_exponent_x h_g_dominates (hle 2 (by norm_num)) h_val_compat_2
  have hs : X.s ≤ g := (Nat.le_add_left _ _).trans hX.card_le
  have hb : b ≤ g := by omega
  have hr : r ≤ g := by omega
  obtain ⟨Δ, hΔ, h_split_bound, hsplit⟩ := split X b r g t D v hX commutator_in_r hD h_indep_embedding h_split_4 hvt
  have h_ne_zero_right : X.z.val Δ ≠ 0 := ((values X (G g) J).2 h_ready_result Δ h_split_bound).1 hΔ
  refine ⟨X.z.val Δ, h_ne_zero_right, fun w => ?_⟩
  have field_element_property : X.fiber_data_structure (G g) Φ := finset_property_monotone h_g_dominates hΦ
  obtain ⟨volume_bound, -⟩ := volume X E Φ (G g) (Fin X.s) X.D J h_ready_result field_element_property (set_mem_self f_is_additive X hX)
  obtain ⟨witness_f, ⟨f, hf, hfne, nat_degree_eq_d⟩, -⟩ := volume_bound w
  obtain ⟨h_volume, -⟩ := volume X E Φ (G g) (Fin r) v J h_ready_result field_element_property (has_derivatives_monotone h_g_dominates h_split_4)
  obtain ⟨-, -, h_pos_zero_two⟩ := h_volume w
  have h_rational_prop : ∀ k, bounded_dependence_with_constant g X.y (f k) := fun k => hΦ.1.2 _ (hf k).1
  obtain ⟨D', pm_map_witness, pm_map_sigma_identity⟩ := (pm_map_sigma_mul_G_identity X g hX).1 f h_rational_prop hfne
  obtain ⟨τ, B, hτ, moller_column_decomposition, h_q_in_omega_set⟩ := integral_operator X (G g) b J f D' t h_ready_result pm_map_witness pm_map_sigma_identity
    (fun i => approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (h_rational_prop i)) ht (fun k => approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (h_eval_div_mono k)) w
  have grows_at_least_two : 2 ≤ G (G g) := by have := hG.frame_growth_lower_bound (G g); omega
  have pos_iterate : (0 : ℝ) < G (G g) := by exact_mod_cast (show 0 < G (G g) by omega)
  have finrank_pos_2 : 0 < weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D' ∘ B) τ)) := by
    rcases (valuation_nonneg_derivation_lift_properties w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D' ∘ B) τ))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at moller_column_decomposition
      norm_num at moller_column_decomposition
  have hdmem := positive_val_implies_membership finrank_pos_2
  have hcpos : 0 < weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D f)) := nat_degree_eq_d ▸ witness_f
  have h_not_mem_3 := positive_val_implies_membership hcpos
  have h_mul_vec_injective : Function.Injective B := by
    intro a a' h_idempotent_4
    by_contra kernel_nonzero
    apply hdmem.2
    unfold wronskian_determinant_diophantine_approximation_framework_2_2
    exact Matrix.det_zero_of_row_eq kernel_nonzero
      (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, h_idempotent_4])
  obtain ⟨B', hB'⟩ := hsplit f D' pm_map_witness B h_mul_vec_injective
  have fiber_product_construction := hB' τ (fun a => (hτ a).1)
  have h_dual_deriv : wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at fiber_product_construction
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hdmem.2) fiber_product_construction.symm
  have h_bounded_dep_16 : bounded_dependence_with_constant (G (G (G (G (G g))))) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) :=
    derivation_linear_combination_height_bound hG f_is_additive shift_deriv (structure_degree_bound_monotone hg2 hX) D (has_derivatives_monotone hg2 h_indep_embedding) τ (hb.trans hg2)
      fun k => (hτ k).2
  have h_bounded_dep_15 : bounded_dependence_with_constant (G (G (G g))) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ B')) :=
    derivation_linear_combination_height_bound hG f_is_additive shift_deriv hX v h_split_4 (f ∘ B') hr fun k => h_rational_prop (B' k)
  have h_adjoin_mem : wronskian_determinant_diophantine_approximation_framework_2_2 D τ ∈ X.z.A := h_val_compat_2.2.2.2 _ (approximation_monotone_in_degree_approximation_ring_operations (hle 5 (by norm_num)) h_bounded_dep_16)
  have h_monomial_exists : wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ B') ∈ X.z.A :=
    h_val_compat_2.2.2.2 _ (approximation_monotone_in_degree_approximation_ring_operations (hle 3 (by norm_num)) h_bounded_dep_15)
  have h_delta_mem : Δ ∈ X.z.A := h_val_compat_2.2.2.2 _ (approximation_monotone_in_degree_approximation_ring_operations (hle 1 (by norm_num)) h_split_bound)
  have complex_sign_to_zmod2 := congrArg X.z.val fiber_product_construction
  have h_extra_5 := X.z.A.mul_mem h_delta_mem h_not_mem_3.1
  rw [val_preserves_nat_pow X.z (X.z.A.mul_mem h_adjoin_mem h_monomial_exists), val_preserves_nat_pow X.z (X.z.A.mul_mem h_extra_5 hdmem.1),
    valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z h_adjoin_mem h_monomial_exists, valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z h_extra_5 hdmem.1, valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z h_delta_mem h_not_mem_3.1] at complex_sign_to_zmod2
  have hR := congrArg (abs_or_padic_absolute_value w) complex_sign_to_zmod2
  simp only [map_pow, map_mul, abs_or_padic_apply] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg (valuation_nonneg_derivation_lift_properties _ _) (valuation_nonneg_derivation_lift_properties _ _))
    (mul_nonneg (mul_nonneg (valuation_nonneg_derivation_lift_properties _ _) (valuation_nonneg_derivation_lift_properties _ _)) (valuation_nonneg_derivation_lift_properties _ _))).1 hR
  have h_delta_abs_pos : 0 < weighted_norm_adelic_transcendence_setup w (X.z.val Δ) := by simpa using (abs_or_padic_absolute_value w).pos h_ne_zero_right
  have log_bound := log_inequality_from_product nat_degree_eq_d hcpos h_delta_abs_pos finrank_pos_2 (valuation_nonneg_derivation_lift_properties _ _) (valuation_nonneg_derivation_lift_properties _ _) hR'
    (h_pos_zero_two (f ∘ B') fun k => hf (B' k))
  refine ⟨τ, h_dual_deriv, fun k => ⟨(hτ k).1, approximation_monotone_in_degree_approximation_ring_operations (hle 2 (by norm_num)) (hτ k).2⟩, ?_⟩
  have log_le_id : -Real.log (weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D' ∘ B) τ))) ≤ Real.log (G (G g) : ℝ) := by
    have h := Real.log_nonneg moller_column_decomposition
    rw [Real.log_mul pos_iterate.ne' finrank_pos_2.ne'] at h
    linarith
  have h_log_bound_28 : Real.log (G (G g) : ℝ) ≤ G (G g) :=
    (Real.log_le_sub_one_of_pos pos_iterate).trans (by linarith)
  have double_g_le_gprime : (G (G g) : ℝ) + G (G g) ≤ G' g := by
    exact_mod_cast (hG.c_plus_8_le_C (i := 2) (b := g) le_rfl le_rfl).trans (hle 3 (by norm_num))
  unfold local_height_correction_term
  rcases w with _ | q
  · simp only [Option.elim]
    linarith
  · simp only [Option.elim]
    have integral_valued_implies_bounded_denominator : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hI : (if ∃ k, weighted_norm_adelic_transcendence_setup (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) ≤
        Real.log (q : ℕ) := by
      split_ifs <;> linarith
    have h_e_eq_zero : 0 ≤ (if q ∈ E then Real.log (q : ℕ) else 0) := by split_ifs <;> linarith
    have h_min_spec : 0 ≤ (if (q : ℕ) ≤ G' g then (G' g : ℝ) else 0) := by split_ifs <;> positivity
    by_cases hqs : (q : ℕ) ≤ G (G g)
    · simp only [hqs.trans (hle 2 (by norm_num)), ↓reduceIte]
      have : Real.log (q : ℕ) ≤ Real.log (G (G g) : ℝ) :=
        Real.log_le_log (by exact_mod_cast q.2.pos) (by exact_mod_cast hqs)
      linarith
    · obtain ⟨unit_witness, hunit⟩ := h_q_in_omega_set q rfl (by omega)
      have h_log_nonneg_7 : 0 ≤ Real.log (weighted_norm_adelic_transcendence_setup (some q) (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D' ∘ B) τ))) := Real.log_nonneg unit_witness
      by_cases h_q_exists_5 : q ∈ E
      · have : (if q ∈ E then Real.log (q : ℕ) else 0) = Real.log (q : ℕ) := by simp [h_q_exists_5]
        linarith
      · have hfu : ∀ i, weighted_norm_adelic_transcendence_setup (some q) (X.z.val (f i)) = 1 := fun i => (hf i).2 q rfl h_q_exists_5
        rcases hunit hfu with h | h
        · have h' := Real.log_le_log (by exact_mod_cast q.2.pos) (norm_ge_prime_when_gt_one h)
          linarith
        · have : (if ∃ k, weighted_norm_adelic_transcendence_setup (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) = 0 :=
            by simp [h]
          linarith

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
