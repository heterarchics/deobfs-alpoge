import Proofs.logheight_subadditivity
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def co_valuation_minimality (M : ℕ) (T : triplet_structure (g + r)) (O : ValuationSubring ℂ) (c : optional_ordered_pair r → separating_model_data g M) : Prop :=
  ∀ o c', O.valuation (co M T (o, c')) ≤ O.valuation (co M T (o, c o))
def bounded_integrality_implies_subring {M : ℕ} (c : optional_ordered_pair r → separating_model_data g M) (m : algebraic_structure_data_centralizer_adjoin_approximation r) : coefficient_sum_type g r M × coefficient_sum_type g r M := ((some m, c (some m)), (none, c none))
def expressible_by_small_shifted_circuit (M : ℕ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) (c : optional_ordered_pair r → separating_model_data g M) (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) (O : ValuationSubring ℂ) : Prop :=
  O.valuation (M : ℂ) = 1 ∧ divisibility_and_valuation_minimization M T O ∧ co_valuation_minimality M T O c ∧ a ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧
    ∀ m, O.valuation (scaling_factor_existence (co M T) (bounded_integrality_implies_subring c m)) = O.valuation (π : ℂ) ^ a m
def ceil_t_pow (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) : neighborhood_structure r ℚ := (symmetric_matrix_from_quadratic_form a).map Int.cast

theorem pow_eq_one_implies_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {a : ℤ} (a0 : a ≠ 0) (h : x ^ a = 1) : x = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 ((zpow_natCast x n).symm.trans h)
  · exact (pow_eq_one_iff_of_nonneg (n := n) zero_le (by omega)).1 (inv_eq_one.1 (by rwa [_root_.zpow_neg, zpow_natCast] at h))
theorem complex_pow_sum_to_prod {Γ ι : Type} [CommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem valuation_power_negation {M : ℕ} {T : triplet_structure (g + r)} {O : ValuationSubring ℂ} {c : optional_ordered_pair r → separating_model_data g M} (b : co_valuation_minimality M T O c) {a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ}
    {γ : O.ValueGroup} (h_gamma_nonneg : γ ≠ 0) (h : ∀ m, O.valuation (scaling_factor_existence (co M T) (bounded_integrality_implies_subring c m)) = γ ^ a m) {𝔲 : Sub r} {κ : neighborhood_structure r ℚ}
    (hκ : κ ∈ 𝔲) (e : ∀ m, mod_p_map κ m = a m) : ¬ toroidal_decomposition_data M 𝔲 T O := by
  rintro ⟨χ, c', h1, h2, h3⟩
  have v : ∀ o, O.valuation (co M T (o, c' o)) = O.valuation (co M T (o, c o)) := fun o => le_antisymm (b _ _) (h2 _ _)
  have z : ∑ m, a m * χ m = 0 := by
    have := h1 κ hκ
    simp only [e, mul_comm (χ _ : ℚ)] at this
    exact_mod_cast this
  refine h3 ?_
  rw [map_prod, ← zpow_zero γ, ← z, ← complex_pow_sum_to_prod h_gamma_nonneg]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_zpow₀, map_div₀, v, v, ← map_div₀, _root_.zpow_mul, ← h]
  rfl
theorem discrete_valuation_uniformizer_exists (k : vector_field_and_frame_conditions) [NumberField k] {O : ValuationSubring ℂ} {p : ℕ} (p0 : p ≠ 0) (h : O.valuation (p : ℂ) < 1) :
    ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧ ∀ x : k, x ≠ 0 → ∃ a : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := by
  obtain ⟨π, a, b, -, c⟩ := number_theoretic_transfer.height_bound_thue_siegel.equiv_extension_preserves_injectivity (O.comap (algebraMap k ℂ)) (Nat.cast_ne_zero.2 p0)
    ((number_theoretic_transfer.height_bound_thue_siegel.valuation_lt_one_comap_iff _ O _).2 (by rwa [map_natCast]))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ n : ℕ,
      O.valuation (algebraMap k ℂ x) = O.valuation (algebraMap k ℂ π) ^ n := fun x m x0 => (c x m x0).imp fun n e => by
    rw [← map_pow] at e
    rw [← map_pow, ← map_pow]
    exact le_antisymm ((number_theoretic_transfer.height_bound_thue_siegel.valuation_le_comap_iff _ O _ _).1 e.le) ((number_theoretic_transfer.height_bound_thue_siegel.valuation_le_comap_iff _ O _ _).1 e.ge)
  refine ⟨π, (number_theoretic_transfer.height_bound_thue_siegel.valuation_lt_one_comap_iff _ O _).1 b, a, fun x x0 => ((O.comap (algebraMap k ℂ)).mem_or_inv_mem x).elim (fun m => ?_)
    fun m => ?_⟩
  · obtain ⟨n, e⟩ := key x m x0
    exact ⟨n, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨n, e⟩ := key _ m (inv_ne_zero x0)
    rw [map_inv₀, map_inv₀, inv_eq_iff_eq_inv] at e
    exact ⟨-n, e.trans (by rw [_root_.zpow_neg, zpow_natCast]; rfl)⟩
theorem half_rational_eval_gives_a (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) (m : algebraic_structure_data_centralizer_adjoin_approximation r) : mod_p_map ((2 : ℚ)⁻¹ • ceil_t_pow a) m = a m := by
  have : ceil_t_pow a = symmetric_matrix_from_quadratic_form fun m => (a m : ℚ) := by ext i j; simp [ceil_t_pow, symmetric_matrix_from_quadratic_form, apply_ite (Int.cast : ℤ → ℚ)]
  rw [mod_p_map, smul_mulVec, dotProduct_smul, this, quadratic_form_matrix_dot_product, smul_eq_mul]
  ring
theorem span_satisfies_symplectic_condition (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) : automorphic_data_structure_automorphic_equivariance_bounds (Submodule.span ℚ {ceil_t_pow a}) := fun S h => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ((symmetric_matrix_from_quadratic_form_is_symm a).map _).smul c
theorem span_bounded_rank {a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ} {n : ℕ} (h : ∀ m, |a m| ≤ n) : bounded_rational_submodule (Submodule.span ℚ {ceil_t_pow a}) (3 * n) :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, symmetric_matrix_from_quadratic_form a, fun i j => by
    have x := abs_le.1 (h ⟨(i, i), le_rfl⟩)
    have y := abs_le.1 (h ⟨(j, j), le_rfl⟩)
    have z := abs_le.1 (h ⟨(min i j, max i j), min_le_max⟩)
    simp only [symmetric_matrix_from_quadratic_form, of_apply, abs_le]
    split_ifs <;> omega, rfl⟩)
theorem bounded_degree_leq {𝔩 : Lie (g + r)} {N : ℕ} (h : bounded_rational_submodule 𝔩.toSubmodule N) : spectral_gap_data 𝔩 N := ⟨1, height_bounds_and_theta_series_approximation.G.identity_satisfies_galois_action_height_bounds, le_trans h
  (Submodule.span_mono fun _ x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, y.2.trans (by simp [omega_is_good])⟩⟩)⟩
theorem co_scaling_by_eta_power (E : Ext) (M : ℕ) (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) {X : triplet_structure (g + r)} (hX : X ∈ extended_siegel_domain g r) {η : ℂ} (h : η ≠ 0) :
    ∃ X₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (Submodule.span ℚ {ceil_t_pow a})) X, (∀ i, co M X₁ i = co M X i * η ^ (i.1.elim 0 a : ℤ)) ∧
      ∀ i, scaling_factor_existence (co M X₁) i = scaling_factor_existence (co M X) i * η ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a) := by
  obtain ⟨w, rfl⟩ := exp_surjective_x h
  have e : matrix_map_K_to_C ℂ (ceil_t_pow a) = symmetric_matrix_from_quadratic_form fun m => (a m : ℂ) := by ext i j; simp [ceil_t_pow, symmetric_matrix_from_quadratic_form, apply_ite (Rat.cast : ℚ → ℂ)]
  have c : ∀ i, co M (X + corner_pair g (w • matrix_map_K_to_C ℂ (ceil_t_pow a))) i = co M X i * ex w ^ (i.1.elim 0 a : ℤ) := fun ⟨o, c⟩ => by
    rw [e, co_add_symmetric_offset E M hX ((symmetric_matrix_from_quadratic_form_is_symm _).smul w), evaluate_symmetric_form_smul, ← exp_mul_int]
    congr 2
    cases o
    · simp [evaluate_symmetric_form_none_zero]
    · rw [evaluate_quadratic_form_matrix_at_some]; simp; ring
  refine ⟨_, ?_, c, fun i => by rw [scaling_factor_existence, scaling_factor_existence, c, c, zpow_sub₀ h, div_mul_div_comm]⟩
  rw [(((E.weight_div_mul_left.2.2.2.2.1 g r).2.2 X hX).2.2.2.2.2 _ (span_satisfies_symplectic_condition a)).2.2.2]
  exact ⟨_, Submodule.smul_mem _ w (map_mem_extension (Submodule.mem_span_singleton_self _)), rfl⟩

theorem counting_bound_with_heights (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (wt : flat_instance_indexed_norm_entropy_fiber) {M n q : ℕ} {A W : ℝ} (mem_A_zero_iff : 0 < A) (vanishing_propagation : 0 ≤ W)
    (hq : Fintype.card (coefficient_sum_type g r M) ^ 2 ≤ q) {T T' : triplet_structure (g + r)} {k : vector_field_and_frame_conditions} [NumberField k] {y y'} (hT : family_of_points M T k y)
    (hT' : family_of_points M T' k y') (c : optional_ordered_pair r → separating_model_data g M) {a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ} (ha : ∀ m, |a m| ≤ n)
    (H : ∀ T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (Submodule.span ℚ {ceil_t_pow a})) T, ∀ T₁' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (Submodule.span ℚ {ceil_t_pow a})) T',
      ∀ (K : vector_field_and_frame_conditions) [NumberField K] z z', family_of_points M T₁ K z → family_of_points M T₁' K z' →
      p_adic_condition K (fun O => inner_derivation_mod (scaling_factor_existence (co M T₁)) (scaling_factor_existence (co M T₁')) O ∧ divisibility_and_valuation_minimization M T₁' O ∧ ¬ toroidal_decomposition_data M ⊥ T₁' O) (ht z / A + W)) :
    p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧ expressible_by_small_shifted_circuit M T' k c a O)
      (n * (n * n * ((1 + q * (2 * n)) * (ht y / A + W)))) := by
  have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
  refine wt_vanishes_off_diagonal (by positivity) ?_
  rintro O₁ ⟨-, -, -, -, a0, π₁, -, pi_ne_zero_3, v₁⟩
  obtain ⟨m₁, a1⟩ := Function.ne_iff.1 a0
  have analytic : ∀ m, (a m).natAbs ≤ n := fun m => by have := abs_le.1 (ha m); omega
  have z0 : scaling_factor_existence (co M T') (bounded_integrality_implies_subring c m₁) ≠ 0 := fun e => by
    have := v₁ m₁
    rw [e, map_zero] at this
    exact zpow_ne_zero _ ((map_ne_zero _).2 fun x => pi_ne_zero_3 (Subtype.ext x)) this.symm
  obtain ⟨η, eta_pos, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ η ^ a m₁ = (scaling_factor_existence (co M T') (bounded_integrality_implies_subring c m₁))⁻¹ := by
    obtain ⟨w, e⟩ := exp_surjective_x (inv_ne_zero z0)
    exact ⟨ex (w / a m₁), complex_exp_ne_zero_torus_fourier_theta_series _, by rw [← exp_mul_int, mul_div_cancel₀ _ (Int.cast_ne_zero.2 a1), e]⟩
  obtain ⟨T₁', w', c', r'⟩ := co_scaling_by_eta_power E M a hT'.1 eta_pos
  obtain ⟨S, cS, nonconstant_ideal⟩ := cons_zero_extend a1 (scaling_factor_existence (co M T) (bounded_integrality_implies_subring c m₁))⁻¹
  have compose_algebraic_relations : ∀ (σ : ℂ ≃+* ℂ) x, (scaling_factor_existence (co M T') = fun i => σ (scaling_factor_existence (co M T) i)) → σ x = η →
      x ^ a m₁ = (scaling_factor_existence (co M T) (bounded_integrality_implies_subring c m₁))⁻¹ := fun σ x e h => σ.injective (by rw [map_zpow₀, h, hη, e, map_inv₀])
  refine wt_monotone (sufficient_condition_multiplicative wt S (fun x O => expressible_by_small_shifted_circuit M T' k c a O ∧ ∃ σ, valuation_ring_contraction O σ ∧
    (scaling_factor_existence (co M T') = fun i => σ (scaling_factor_existence (co M T) i)) ∧ σ x = η) (fun x _ => wt_vanishes_off_diagonal (by positivity) ?_)
    fun O _ ⟨⟨σ, i, e⟩, b⟩ => ⟨σ.symm η, nonconstant_ideal _ (compose_algebraic_relations σ _ e (σ.apply_symm_apply η)), b, σ, i, e, σ.apply_symm_apply η⟩)
    (fun _ => id) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cS.trans (analytic m₁))) (by positivity))
  rintro O₂ ⟨-, σ₂, -, e₂, x₂⟩
  have hx := compose_algebraic_relations σ₂ x e₂ x₂
  have mk : ∀ i, scaling_factor_existence (co M T) i ∈ k := fun i => hT.2.2 i ▸ (y i).2
  have mk' : ∀ i, scaling_factor_existence (co M T') i ∈ k := fun i => hT'.2.2 i ▸ (y' i).2
  obtain ⟨K₁, _, l₁, d₁, n₁⟩ := exists_field_extension_for_power k a1 (hη ▸ inv_mem (mk' _))
  obtain ⟨K, _, l₂, d₂, n₂⟩ := exists_field_extension_for_power K₁ a1 (hx ▸ l₁ (inv_mem (mk _)))
  have := product_sum_eval K
  have le := l₁.trans l₂
  obtain ⟨T₁, w, -, r₁⟩ := co_scaling_by_eta_power E M a hT.1 (η := x) fun e => eta_pos (by rw [← x₂, e, map_zero])
  have w_of_EE_identity := H T₁ w T₁' w' K (fun i => ⟨_, mul_mem (le (mk i)) (zpow_mem n₂ _)⟩)
    (fun i => ⟨_, mul_mem (le (mk' i)) (zpow_mem (l₂ n₁) _)⟩) ⟨w.1, le hT.2.1, fun i => (r₁ i).symm⟩
    ⟨w'.1, le hT.2.1, fun i => (r' i).symm⟩
  refine wt_monotone (((wt k).2.2.2 K _ _ (n * n) le).2 (d₂.trans ((Nat.mul_le_mul (d₁.trans
    (Nat.mul_le_mul_left _ (analytic m₁))) (analytic m₁)).trans_eq (by ring))) w_of_EE_identity) ?_ ?_
  · rintro O ⟨⟨-, h_mu_property, b, -, π, -, -, v⟩, σ, i, e, h⟩
    have one : O.valuation (π : ℂ) * O.valuation η = 1 := pow_eq_one_implies_eq_one a1 (by
      rw [mul_zpow, ← v, ← map_zpow₀, hη, ← map_mul, mul_inv_cancel₀ z0, map_one])
    refine ⟨⟨σ, i, funext fun j => by rw [r', r₁, map_mul, map_zpow₀, h, e]⟩, fun s => by simpa [c'] using h_mu_property s,
      valuation_power_negation (c := c) (a := 0) (fun o s => ?_) one_ne_zero (fun m => ?_) (zero_mem _) fun m => by simp [mod_p_map]⟩
    · rw [c', c', map_mul, map_mul]
      exact mul_le_mul_left (b o s) _
    · rw [r', map_mul, map_zpow₀, v]
      simp [bounded_integrality_implies_subring, ← mul_zpow, one]
  · have hx' : integer_bounded_by_99 x ≤ ht y := (root_bound h0 K n₂ a1).trans (by
      rw [hx, ← _root_.zpow_neg_one, pow_structure_compatibility_and_submodule_decomposition h0 k (mk _), ← hT.2.2]; simpa using le_ht_structure_compatibility_and_submodule_decomposition h0 y _)
    have ad_orthogonality : ∀ o : optional_ordered_pair r, (o.elim 0 a : ℤ).natAbs ≤ n := by rintro (_ | m); exacts [Nat.zero_le n, analytic m]
    have s : ∑ i : coefficient_sum_type g r M × coefficient_sum_type g r M, integer_bounded_by_99 (scaling_factor_existence (co M T) i * x ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a)) ≤
        ∑ i, (integer_bounded_by_99 (y i) + 2 * n * ht y) := Finset.sum_le_sum fun i _ => (height_mul_le_sum h0 K (le (mk i)) (zpow_mem n₂ _)).trans (by
      rw [pow_structure_compatibility_and_submodule_decomposition h0 K n₂, hT.2.2]
      refine add_le_add_right (mul_le_mul ?_ hx' (nonneg_structure_compatibility_and_submodule_decomposition h0 K n₂) (by positivity)) _
      exact_mod_cast (Int.natAbs_sub_le _ _).trans ((add_le_add (ad_orthogonality _) (ad_orthogonality _)).trans_eq (two_mul n).symm))
    rw [Finset.sum_add_distrib, ← ht_eq_sum h0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul] at s
    rw [ht_eq_sum h0, Nat.cast_mul, mul_add (1 + _), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (s.trans ?_) mem_A_zero_iff.le)
      (le_mul_of_one_le_left vanishing_propagation (le_add_of_nonneg_right (by positivity)))) (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (show 0 ≤ 2 * n * ht y by positivity)
    linarith

theorem real_inequality_chain_structure_compatibility_and_submodule_decomposition {h h' A Z W q n t : ℝ} (h0 : 0 ≤ h) (mem_A_zero_iff : 0 < A) (bounded_height_and_index : 1 ≤ Z) (q0 : 0 ≤ q) (n0 : 0 < n)
    (hn : 3 * q ^ 2 * A ≤ n) (e : h' ≤ q * h) (ht : t ≤ Z * (h / (3 * A * Z) + W)) :
    h / (3 * A * Z) + W + (q * (h' / n) + t) ≤ h / A + (W + Z * W) := by
  have a : h / (3 * A * Z) ≤ h / (3 * A) := div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  have b : Z * (h / (3 * A * Z) + W) = h / (3 * A) + Z * W := by field_simp
  have c : q * (h' / n) ≤ h / (3 * A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn h0, mul_le_mul_of_nonneg_left e (mul_nonneg q0 mem_A_zero_iff.le)]
  have d : h / A = 3 * (h / (3 * A)) := by field_simp
  linarith

set_option maxHeartbeats 400000 in
theorem ext_implies_property (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) : height_bounds_and_theta_series_approximation.conjecture_variant_a_twelve_hypotheses := by
  intro lw wt entropy_bound_function _ graded_alg_hom_iterated _ _ _ card_bound_2 _ rc g
  refine subset_of_null_is_null (and_of_null_sets (lw g) (rc g)) fun M M0 ⟨l, rc⟩ r => ?_
  obtain ⟨cc, rc⟩ := rc r
  obtain ⟨_, _, h_mu_property, -⟩ := l.2.1 g (.inl rfl)
  replace graded_alg_hom_iterated := graded_alg_hom_iterated g r M _ _ h_mu_property
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (coefficient_sum_type g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have F_j_maps_into_G := (((e7_structure.const 3).mul ((e7_structure.const q).pow 2)).mul e7_structure.identity_is_polynomial_growth).add e7_structure.iterate_R_ge_two
  have h_orthogonal_family_z := (((e7_structure.const (Fintype.card (optional_ordered_pair r → separating_model_data g M))).mul (((e7_structure.iterate_R_ge_two.mul F_j_maps_into_G).add e7_structure.one_2).pow (Fintype.card (algebraic_structure_data_centralizer_adjoin_approximation r)))).mul
    (F_j_maps_into_G.mul ((F_j_maps_into_G.mul F_j_maps_into_G).mul (e7_structure.one_2.add ((e7_structure.const q).mul (e7_structure.iterate_R_ge_two.mul F_j_maps_into_G)))))).add e7_structure.one_2
  have w_is := (((e7_structure.const 3).mul e7_structure.identity_is_polynomial_growth).mul h_orthogonal_family_z).pow cc
  obtain ⟨c, hc⟩ := ((w_is.add (h_orthogonal_family_z.mul w_is)).add (e7_structure.const M)).add ((e7_structure.const 3).mul F_j_maps_into_G)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, shift_two⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc shift_two
  have ackermann_13 : 0 ≤ F := (Nat.cast_nonneg n).trans shift_two
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℝ, Fintype.card (optional_ordered_pair r → separating_model_data g M) * (2 * F + 1) ^ Fintype.card (algebraic_structure_data_centralizer_adjoin_approximation r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [one_point_weighted_sum_probabilistic_independence_bounds] at hc
  have bounded_height_and_index : 1 ≤ Z := one_point_weighted_sum_probabilistic_independence_bounds ▸ le_add_of_nonneg_left (by positivity)
  have coeff_map_ideal_image : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, rc⟩ := rc _ coeff_map_ideal_image
  have vanishing_propagation : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc vanishing_propagation
  have root_finset : 0 ≤ Z * W := by positivity
  have existential_witness : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧
      (divisibility_and_valuation_minimization M T' O ∧ ¬ toroidal_decomposition_data M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ) O, (∀ m, |a m| ≤ n) → expressible_by_small_shifted_circuit M T' k c a O → Q O → pair_well_formed g (Submodule.span ℚ {ceil_t_pow a}) ≤ combined_lie_algebra 𝔲 T' →
        ∀ T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (Submodule.span ℚ {ceil_t_pow a})) T, ∀ T₁' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (Submodule.span ℚ {ceil_t_pow a})) T',
        ∀ (K : vector_field_and_frame_conditions) [NumberField K] z z', family_of_points M T₁ K z → family_of_points M T₁' K z' → p_adic_condition K (fun O => inner_derivation_mod (scaling_factor_existence (co M T₁))
          (scaling_factor_existence (co M T₁')) O ∧ divisibility_and_valuation_minimization M T₁' O ∧ ¬ toroidal_decomposition_data M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧ divisibility_and_valuation_minimization M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q w_of_EE_identity H
    refine wt_vanishes_off_diagonal (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := height_bound_under_sigma h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have w_of_WEx_identity := sufficient_condition_multiplicative (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => wt_monotone ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (logheight_eq_finrank_ratio h0 k (y' i) ▸ le_ht_structure_compatibility_and_submodule_decomposition h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have W_cubed_zero := sufficient_condition_multiplicative (Q := fun O => ∃ c, ∃ a : algebraic_structure_data_centralizer_adjoin_approximation r → ℤ, (∀ m, |a m| ≤ n) ∧ inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧ expressible_by_small_shifted_circuit M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : algebraic_structure_data_centralizer_adjoin_approximation r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => inner_derivation_mod (scaling_factor_existence (co M T)) (scaling_factor_existence (co M T')) O ∧ expressible_by_small_shifted_circuit M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => wt_vanishes_off_diagonal (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine wt_monotone (counting_bound_with_heights E h0 wt (by linarith) vanishing_propagation hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -, π, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := b
        obtain ⟨_, s, rfl⟩ := (isunit_equiv_mod_p E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (theta_series_lie_algebra.minimal_sub_object T').smul_mem (t * 2) (entropy_bound_function g M l r T' k y' O π p.1 _ p.2 hT' bound_iterated k_leq_R_bound block_matrix_assembly le_two_pow_T
          (((symmetric_matrix_from_quadratic_form_is_symm p.2).map _).smul _) card_le_two_pow_T fun o => ⟨half_rational_eval_gives_a p.2 o, poly_struct_invariance o⟩)
        rw [tuple_smul _ _ _ _ _ E.weight_div_mul_left.1, smul_smul] at this
        exact le_sup_left (b := pair_well_formed g 𝔲) (by simpa [ceil_t_pow] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine wt_monotone (sufficient_condition_with_valuation wt M0 (valuation_subring_additive wt w_of_EE_identity (valuation_subring_additive wt (wt_monotone w_of_WEx_identity (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (ht_nonneg_height_degree_bounds_3 y') (Nat.cast_nonneg n)))) W_cubed_zero fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (real_inequality_chain_structure_compatibility_and_submodule_decomposition y0_in_domain_X (by linarith) bounded_height_and_index q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, combined_gauge_map, hQ⟩, unit_divisor⟩
      refine or_iff_not_imp_left.2 fun twisted_coeval_term => or_iff_not_imp_left.2 fun lie_subalgebra_construction => ?_
      obtain ⟨π, h_valuation_lt_one, pi_ne_zero_3, col_defect_vanishes⟩ := discrete_valuation_uniformizer_exists k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => pi_ne_zero_3 (Subtype.ext x)
      have quarter_min : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (graded_alg_hom_iterated.off T' hT'.1).2 o
          have : Nonempty (separating_model_data g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using quarter_min
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => col_defect_vanishes (y' (bounded_integrality_implies_subring s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => lie_subalgebra_construction ⟨_, ne none (some m), π, h_valuation_lt_one, ?_⟩,
        le_of_not_gt fun x => lie_subalgebra_construction ⟨_, ne (some m) none, π, h_valuation_lt_one, ?_⟩⟩, mv, ⟨unit_divisor, combined_gauge_map, hs, fun z => twisted_coeval_term ⟨mv, ⟨combined_gauge_map,
          valuation_power_negation hs v0 ha' (zero_mem _) fun m => by simp [mod_p_map, z]⟩, hQ⟩, π, h_valuation_lt_one, pi_ne_zero_3, ha'⟩, hQ⟩
      · rw [hT'.2.2, scaling_factor_existence, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_valuation_lt_one.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_valuation_lt_one.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← one_point_weighted_sum_probabilistic_independence_bounds]
      push_cast
      calc _ ≤ Fintype.card (optional_ordered_pair r → separating_model_data g M) * (2 * F + 1) ^ Fintype.card (algebraic_structure_data_centralizer_adjoin_approximation r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => wt_monotone (key (fun _ => True) (wt_monotone (r1.resolve_right fun x => nb
      (count_monotonicity x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun upper_triangular_forces_zero_column => key _ (r2.resolve_right fun x => upper_triangular_forces_zero_column
      (nat_relation_monotone_in_bound x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (property_closed_under_sup hu (span_satisfies_symplectic_condition a)) p p').1.resolve_right fun x => nb (count_monotonicity
      (bound_under_join_structure_compatibility_and_submodule_decomposition_3 E card_bound_2 hu (span_satisfies_symplectic_condition a) (span_bounded_rank ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : ceil_t_pow a ∈ 𝔲 := by_contra fun noetherian_implies_factorization_opaque => upper_triangular_forces_zero_column ⟨_, (((E.weight_div_mul_left.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (span_satisfies_symplectic_condition a)).2.1,
    fun X x => ⟨x.1, orthogonal_antitone le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := exists_shift_adjusting E hT'.1 (S := matrix_map_K_to_C ℂ (ceil_t_pow a)) (((symmetric_matrix_from_quadratic_form_is_symm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).1 (sub ⟨x, (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).2 ⟨_, map_mem_extension (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, tuple_eq_iff _ _ _ _ _ _ _ _ E.weight_div_mul_left.1] at e'
      exact noetherian_implies_factorization_opaque (mem_extension_implies_mem (e'.2.2.2 ▸ s)),
    bounded_degree_leq ((preserves_properties E (span_satisfies_symplectic_condition a)).2 _ (bound_matrix_monotone (span_bounded_rank ha) (Nat.le_add_right _ _)))⟩
  have choice_q_H_pi_bound := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, card_le_two_pow_T, -, π, -, le_two_pow_T, poly_struct_invariance⟩ := b
  have no := hQ.resolve_right (valuation_power_negation card_le_two_pow_T ((map_ne_zero _).2 fun x => le_two_pow_T (Subtype.ext x)) poly_struct_invariance (𝔲.smul_mem _ hk) (half_rational_eval_gives_a a))
  exact wt_monotone ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => upper_triangular_forces_zero_column (bound_additivity_under_extension E hu choice_q_H_pi_bound (span_bounded_rank ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (orbit_membership_transfer E (fun γ h => ((graded_alg_hom_iterated.mem γ).1 h).1) hT'.1
      ⟨w.1, orthogonal_antitone (property_monotone_finset E choice_q_H_pi_bound) w.2⟩ ⟨w'.1, orthogonal_antitone (property_monotone_finset E choice_q_H_pi_bound) w'.2⟩ o)⟩) le_rfl
end theta_series_lie_algebra.derivation_eval_structure
