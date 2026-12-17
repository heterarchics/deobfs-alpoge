import Proofs.free_torsion_projection

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two zeta_measure_structure complex_exponential_at_rational unit_coefficient_in_valuation_ring)
variable {g r : ℕ}

section conjunction_2
variable {M : ℕ} {c₀ : separating_model_data g M} {T : triplet_structure (g + r)}
abbrev coefficient_evaluation_trace_identities_and_valuation_bounds (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (c : coefficient_sum_type g r M) : ℂ := F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c
lemma co_nonvanishing_power (H : theta_function_existence_statement) {L : ℕ} (h_zero_smul : L ≠ 0) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) :
    theta_function_properties_trace_identities_and_valuation_bounds (2 * L) (complex_exponential_at_rational (2 * L)) (units_map_matrix L c₀ T) ∧ nondegenerate_shift (2 * L) (units_map_matrix L c₀ T) := by
  have S := H g r (2 * L) (by omega) T hT
  rw [show ((2 * L : ℕ) : ℤ) = 2 * L by push_cast; rfl] at S
  have e : units_map_matrix L c₀ T = fun a => (theta_series_lie_algebra.co M T (none, c₀))⁻¹ * filtration_matroid T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    ext a; rw [units_map_matrix, div_eq_inv_mul]; congr 2; ext i; push_cast; ring
  rw [e]
  exact ⟨(finSuccEquiv_degree_bounded S).smul _, fun a => (S.nz a).imp fun m hm => mul_ne_zero (inv_ne_zero h0) hm⟩
lemma co_scalar_multiple_invariance {k : ℕ} (kappa_injective : k ≠ 0) (L : ℕ) (y : lie_algebra_basis_structure (g + r)) : units_map_matrix (k * L) c₀ T ((k : ℤ) • y) = units_map_matrix L c₀ T y := by
  rw [units_map_matrix, units_map_matrix]; congr 2; ext i
  have : (k : ℚ) ≠ 0 := by exact_mod_cast kappa_injective
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]
lemma co_reduction_formula {k L : ℕ} (hM : M = 4 * k) (h_zero_smul : L ≠ 0) (o : optional_ordered_pair r) (c : separating_model_data g M) (kappa_injective : k ≠ 0) :
    units_map_matrix (k * L) c₀ T ((L : ℤ) • p_is_unit (fun i => ((c i : ℕ) : ℤ)) + (4 * (k * L) : ℤ) • -embed_torsion g (indicator_index o)) = coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c) := by
  rw [units_map_matrix, coefficient_evaluation_trace_identities_and_valuation_bounds, F.proportional_entries_from]; congr 1
  rw [theta_series_lie_algebra.co]; congr 1; ext i
  have h1 : (L : ℚ) ≠ 0 := by exact_mod_cast h_zero_smul
  have h2 : (k : ℚ) ≠ 0 := by exact_mod_cast kappa_injective
  have h3 : (M : ℚ) = 4 * k := by exact_mod_cast hM
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, p_is_unit, embed_torsion, Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | j | j
  · simp [g_inverse_lipschitz, h3]; field_simp
  · simp [g_inverse_lipschitz, h3]; field_simp
  · simp [g_inverse_lipschitz]
  · rcases o with _ | p
    · simp [g_inverse_lipschitz, indicator_index]
    · by_cases c : j = p.1.1 ∨ j = p.1.2
      · simp [g_inverse_lipschitz, indicator_index, c]; field_simp
      · simp [g_inverse_lipschitz, indicator_index, c]
lemma co_power_equality_kL (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_zero_smul : L ≠ 0)
    (kappa_injective : k ≠ 0) (o : optional_ordered_pair r) (c : lie_algebra_basis_structure g) : ∃ (c' : separating_model_data g M) (n : ℕ), n ≠ 0 ∧
      units_map_matrix (k * L) c₀ T ((L : ℤ) • p_is_unit c + (4 * (k * L) : ℤ) • -embed_torsion g (indicator_index o)) ^ n = coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c') ^ n := by
  have S := (co_nonvanishing_power H (mul_ne_zero kappa_injective h_zero_smul) hT h0).1
  have M0 : (0 : ℤ) < M := by omega
  let c' : separating_model_data g M := fun i => ⟨(c i % M).toNat, by
    have := Int.emod_lt_of_pos (c i) M0
    have := Int.emod_nonneg (c i) M0.ne'
    omega⟩
  have e : c = (fun i => ((c' i : ℕ) : ℤ)) + (4 * k : ℤ) • fun i => c i / M := by
    ext i
    simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg (c i) M0.ne')]
    rw [show (4 * k : ℤ) = M by omega, Int.emod_add_mul_ediv]
  refine ⟨c', 8 * (2 * ((k * L : ℕ) : ℤ)).natAbs ^ 2, ?_, ?_⟩
  · have : 0 < (2 * ((k * L : ℕ) : ℤ)).natAbs := by have := mul_ne_zero kappa_injective h_zero_smul; omega
    positivity
  · have : (L : ℤ) • p_is_unit c + (4 * (k * L) : ℤ) • -embed_torsion g (indicator_index o) = (L : ℤ) • p_is_unit (fun i => ((c' i : ℕ) : ℤ)) +
        (4 * (k * L) : ℤ) • -embed_torsion g (indicator_index o) + (2 * (2 * ((k * L : ℕ) : ℤ))) • p_is_unit fun i => c i / M := by
      conv_lhs => rw [e]
      push_cast; (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
    rw [this, S.affine_transform, mul_pow, power_eight_h_sq_is_one S.pure, one_mul, co_reduction_formula hM h_zero_smul o c' kappa_injective]
lemma co_power_equality_L (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_zero_smul : L ≠ 0)
    (kappa_injective : k ≠ 0) (o : optional_ordered_pair r) (c : lie_algebra_basis_structure g) : ∃ (c' : separating_model_data g M) (n : ℕ), n ≠ 0 ∧
      units_map_matrix L c₀ T ((L : ℤ) • p_is_unit c + (L : ℤ) • (4 : ℤ) • -embed_torsion g (indicator_index o)) ^ n = coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c') ^ n := by
  have := co_power_equality_kL H hT h0 hM h_zero_smul kappa_injective o ((k : ℤ) • c)
  rwa [show (L : ℤ) • p_is_unit ((k : ℤ) • c) + (4 * (k * L) : ℤ) • -embed_torsion g (indicator_index o) =
    (k : ℤ) • ((L : ℤ) • p_is_unit c + (L : ℤ) • (4 : ℤ) • -embed_torsion g (indicator_index o)) by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module, co_scalar_multiple_invariance kappa_injective] at this
lemma map_none_is_zero : embed_torsion g (indicator_index (none : optional_ordered_pair r)) = 0 := end_ext (by simp) (by simp) (by rw [torsion2_of_embed_id, map_zero]; rfl)
lemma valuation_equal_powers {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F} {n : ℕ}
    (n0 : n ≠ 0) (e : a ^ n = b ^ n) : v a = v b :=
  (pow_left_inj₀ zero_le' zero_le' n0).1 (by rw [← map_pow, ← map_pow, e])

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
def automorphism_preserving_B (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) : Prop := ∀ L : ℕ, L ≠ 0 → matrix_quadratic_form_bounds.number_theoretic_transfer.good_function_structure_probabilistic_independence_bounds v L fun a => units_map_matrix L c₀ T (p_is_unit a)
lemma exists_equiv_coefficient (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_zero_smul : L ≠ 0)
    (kappa_injective : k ≠ 0) (c : lie_algebra_basis_structure g) : ∃ c', v (units_map_matrix L c₀ T (p_is_unit ((L : ℤ) • c))) = v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (none, c')) := by
  obtain ⟨c', n, n0, e⟩ := co_power_equality_L H hT h0 hM h_zero_smul kappa_injective none c
  rw [map_none_is_zero, neg_zero, smul_zero, smul_zero, add_zero, ← inclusion_smul] at e
  exact ⟨c', valuation_equal_powers v n0 e⟩
lemma val_condition_from_bounds (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (kappa_injective : k ≠ 0)
    (h1 : ∀ c, v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (none, c)) ≤ 1) (h2 : ∀ a, ∃ c, matrix_quadratic_form_bounds.number_theoretic_transfer.local_data_structure_local_embedding_approximation_2 a c ∧ v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (none, c)) = 1) :
    automorphism_preserving_B v c₀ T := fun L h_zero_smul a => by
  refine ⟨by obtain ⟨c', e⟩ := exists_equiv_coefficient v H hT h0 hM h_zero_smul kappa_injective a; exact e.trans_le (h1 c'), ?_⟩
  obtain ⟨c, hc, e⟩ := h2 a
  choose m hm using hc
  refine ⟨m, ?_⟩
  have : (fun i => ((c i : ℕ) : ℤ)) = (k : ℤ) • (a + (2 : ℤ) • m) := by
    ext i
    have := hm i
    rw [show (M : ℤ) = 4 * k by omega] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine Eq.trans ?_ e
  beta_reduce
  rw [← co_reduction_formula hM h_zero_smul none c kappa_injective, this, map_none_is_zero, ← co_scalar_multiple_invariance kappa_injective L]
  congr 2; (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
lemma character_trivial_on_embedding (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) (h2 : v 2 = 1) (G : automorphism_preserving_B v c₀ T) {L : ℕ}
    (h_zero_smul : L ≠ 0) {ψ : lie_algebra_basis_structure (g + r) → Γ} (t : bounded_degree_condition_witness_weighted_valuation (2 * L) (fun a => v (units_map_matrix L c₀ T a)) ψ) (a : lie_algebra_basis_structure g) : ψ (p_is_unit a) = 1 := by
  obtain ⟨S, N⟩ := co_nonvanishing_power H h_zero_smul hT h0
  have k := ratio_bound_implies_condition v S.pure N.nondegenerate_implies_pure (by omega) h2 (G L h_zero_smul)
  obtain ⟨m, hm⟩ := t.ex (p_is_unit a)
  obtain ⟨m', hm'⟩ := (k a).2
  refine le_antisymm ?_ (hm'.symm.le.trans (t.r_le_f_r (p_is_unit a) (p_is_unit (a + (2 * L : ℤ) • m')) m' (by rw [inclusion_additive, inclusion_smul])))
  rw [← hm, ← inclusion_smul, ← inclusion_additive]; exact (k _).1
lemma character_power_equals_valuation (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (kappa_injective : k ≠ 0)
    (h2 : v 2 = 1) (G : automorphism_preserving_B v c₀ T) {L : ℕ} (h_zero_smul : L ≠ 0) {ψ : lie_algebra_basis_structure (g + r) → Γ}
    (t : bounded_degree_condition_witness_weighted_valuation (2 * L) (fun a => v (units_map_matrix L c₀ T a)) ψ) (o : optional_ordered_pair r) (c : separating_model_data g M)
    (hc : ∀ c', v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c')) ≤ v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c))) :
    ψ ((4 : ℤ) • embed_torsion g (indicator_index o)) ^ L ^ 2 = v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c)) := by
  have lqlam_eq_j := mul_ne_zero kappa_injective h_zero_smul
  obtain ⟨S, N⟩ := co_nonvanishing_power H lqlam_eq_j hT h0
  obtain ⟨ψ', t'⟩ := S.witt_vector_twist v N (by omega) h2
  rw [← t.pow (by omega) (character_trivial_on_embedding v H hT h0 h2 G h_zero_smul t), ← t.neg_2]
  apply le_antisymm
  · obtain ⟨m, hm⟩ := t.ex (-((L : ℤ) • (4 : ℤ) • embed_torsion g (indicator_index o)))
    obtain ⟨c', n, n0, e⟩ := co_power_equality_L H hT h0 hM h_zero_smul kappa_injective o ((2 : ℤ) • m)
    rw [← hm]
    refine le_trans (le_of_eq ?_) ((valuation_equal_powers v n0 e).trans_le (hc c'))
    congr 2; (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
  · rw [← co_reduction_formula hM h_zero_smul o c kappa_injective]
    refine (t'.r_le_f_r ((4 * (k * L) : ℤ) • -embed_torsion g (indicator_index o) + p_is_unit ((L : ℤ) • fun i => ((c i : ℕ) : ℤ))) _ 0 (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)).trans ?_
    rw [t'.shift (by omega) (character_trivial_on_embedding v H hT h0 h2 G lqlam_eq_j t')]
    obtain ⟨m, hm⟩ := t'.ex ((4 * (k * L) : ℤ) • -embed_torsion g (indicator_index o))
    rw [← hm]
    refine le_trans (le_of_eq ?_) (t.le _ m)
    beta_reduce
    rw [← co_scalar_multiple_invariance kappa_injective L]
    congr 2; push_cast; module
lemma valuation_bound_and_attainment_trace_identities_and_valuation_bounds (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (kappa_injective : k ≠ 0)
    (h2 : v 2 = 1) (G : automorphism_preserving_B v c₀ T) (h1 : ∀ o c, (∀ c', v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c')) ≤ v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c))) →
      v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c)) ≠ 0 → v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c)) = 1) {L : ℕ} (h_zero_smul : L ≠ 0) (a : lie_algebra_basis_structure (g + r)) :
    v (units_map_matrix L c₀ T a) ≤ 1 ∧ ∃ m, v (units_map_matrix L c₀ T (a + (2 * L : ℤ) • p_is_unit m)) = 1 := by
  obtain ⟨S, N⟩ := co_nonvanishing_power H h_zero_smul hT h0
  obtain ⟨ψ, t⟩ := S.witt_vector_twist v N (by omega) h2
  have p := character_trivial_on_embedding v H hT h0 h2 G h_zero_smul t
  have := t.all (by omega) p (fun o => by
    have : Nonempty (separating_model_data g M) := ⟨c₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T (o, c))
    have e := character_power_equals_valuation v H hT h0 hM kappa_injective h2 G h_zero_smul t o c hc
    rw [h1 o c hc (e ▸ pow_ne_zero _ (t.ne _)), show (4 : ℤ) = (4 : ℕ) from rfl, t.pow (by omega) p, ← pow_mul] at e
    exact (pow_eq_one_iff_of_nonneg zero_le' (by positivity)).1 e) a
  exact ⟨this ▸ t.r_le_f_r a a 0 (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module), this ▸ t.ex a⟩
lemma algebraicity_of (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (kappa_injective : k ≠ 0)
    (ha : ∀ c, IsAlgebraic ℚ (coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T c)) {L : ℕ} (h_zero_smul : L ≠ 0) (a : lie_algebra_basis_structure (g + r)) : IsAlgebraic ℚ (units_map_matrix L c₀ T a) := by
  have : IsIntegral (algebraicClosure ℚ ℂ) (units_map_matrix L c₀ T a) :=
    (linear_recurrence_and_polynomial_bounds.den_one_iff_int_mul (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO => by
      have le : ∀ x, IsAlgebraic ℚ x → O.valuation x ≤ 1 := fun x hx =>
        (O.valuation_le_one_iff x).2 (hO ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      have one : ∀ x, IsAlgebraic ℚ x → O.valuation x ≠ 0 → O.valuation x = 1 := fun x hx x0 =>
        le_antisymm (le x hx) ((inv_le_one₀ (zero_lt_iff.2 x0)).1 (map_inv₀ O.valuation x ▸ le _ hx.inv))
      refine (O.valuation_le_one_iff _).1 (valuation_bound_and_attainment_trace_identities_and_valuation_bounds O.valuation H hT h0 hM kappa_injective (one 2 (isAlgebraic_nat 2) (by simp))
        (fun L h_zero_smul c => ⟨?_, ?_⟩) (fun o c _ => one _ (ha _)) h_zero_smul a).1
      · obtain ⟨c', e⟩ := exists_equiv_coefficient O.valuation H hT h0 hM h_zero_smul kappa_injective c
        exact e.trans_le (le _ (ha _))
      · obtain ⟨m, hm⟩ := (co_nonvanishing_power H h_zero_smul hT h0).2.nondegenerate_implies_pure ((L : ℤ) • c)
        obtain ⟨c', e⟩ := exists_equiv_coefficient O.valuation H hT h0 hM h_zero_smul kappa_injective (c + (2 : ℤ) • m)
        rw [show (L : ℤ) • (c + (2 : ℤ) • m) = (L : ℤ) • c + (2 * L : ℤ) • m by module] at e
        exact ⟨m, e.trans (one _ (ha _) (by rw [← e]; exact (Valuation.ne_zero_iff _).2 hm))⟩
  exact this.isAlgebraic.restrictScalars ℚ
lemma coefficient_nonzero_from_G {O : ValuationSubring ℂ} (G : hypothesis_structure_nonzero_weights c₀ T O) : theta_series_lie_algebra.co M T (none, c₀) ≠ 0 := fun e => by
  obtain ⟨-, U, hU, h⟩ := G
  obtain ⟨c, hc⟩ := hU.2 none
  simpa [F.proportional_entries_from, e] using h _ hc
lemma valuation_bound_under_O (H : theta_function_existence_statement) (hT : T ∈ extended_siegel_domain g r) {k : ℕ} (hM : M = 4 * k) (kappa_injective : k ≠ 0) {O : ValuationSubring ℂ}
    (h2 : O.valuation 2 = 1) (G : hypothesis_structure_nonzero_weights c₀ T O) {L : ℕ} (h_zero_smul : L ≠ 0) (a : lie_algebra_basis_structure (g + r)) :
    O.valuation (units_map_matrix L c₀ T a) ≤ 1 ∧ ∃ m, O.valuation (units_map_matrix L c₀ T (a + (2 * L : ℤ) • p_is_unit m)) = 1 := by
  have h0 := coefficient_nonzero_from_G G
  obtain ⟨h1, U, ⟨⟨U₀, q, hq⟩, hU⟩, h⟩ := G
  have le := fun c => (O.valuation_le_one_iff _).2 (h1 c)
  refine valuation_bound_and_attainment_trace_identities_and_valuation_bounds _ H hT h0 hM kappa_injective h2 (val_condition_from_bounds _ H hT h0 hM kappa_injective (fun c => le _) fun a => ?_) (fun o c hc _ => ?_) h_zero_smul a
  · obtain ⟨c, h1, h2⟩ := q.2 a
    exact ⟨c, h2, h _ (hq c h1)⟩
  · obtain ⟨c', h1⟩ := hU o
    exact le_antisymm (le _) ((h _ h1).symm.le.trans (hc c'))
end conjunction_2

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F}
def structure_jordan_hom_data (ζ : ℤ → F) (u : lie_algebra_basis_structure (g + r) → F) (x : lie_algebra_basis_structure (g + r)) (c : lie_algebra_basis_structure g) : F := ζ (closure_transfer_across_spans x (p_is_unit c)) * u (p_is_unit c + x)
lemma quadratic_identity_expansion (S : theta_function_properties_trace_identities_and_valuation_bounds (2 * l) ζ u) (x y : lie_algebra_basis_structure (g + r)) (a b c s : lie_algebra_basis_structure g) :
    2 ^ g * (structure_jordan_hom_data ζ u (x + y) (l • a) * structure_jordan_hom_data ζ u (x - y) (l • b) * u (p_is_unit (l • c)) *
      u (p_is_unit (l • ((2 : ℤ) • s - a - b - c)))) =
      ∑ m : fin_g_coproduct g → Fin 2, ζ (16 * l ^ 2 * S.base_case_trivial_2.choose m - 4 * l ^ 2 * closure_transfer_across_spans (p_is_unit s : lie_algebra_basis_structure (g + r)) (p_is_unit (unit_factor_of_two m))) *
        (structure_jordan_hom_data ζ u y (l • (a - s + (2 : ℤ) • unit_factor_of_two m)) * structure_jordan_hom_data ζ u y (l • (s - b - (2 : ℤ) • unit_factor_of_two m)) *
          structure_jordan_hom_data ζ u x (l • (s - c - (2 : ℤ) • unit_factor_of_two m)) * structure_jordan_hom_data ζ u x (l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m))) := by
  have R := S.base_case_trivial_2.choose_spec (p_is_unit (l • a) + (x + y)) (p_is_unit (l • b) + (x - y)) (p_is_unit (l • c))
    (p_is_unit (l • ((2 : ℤ) • s - a - b - c))) (-(l • p_is_unit s) - x) (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  have R' := congrArg (fun t => ζ (closure_transfer_across_spans (x + y) (p_is_unit (l • a))) * ζ (closure_transfer_across_spans (x - y) (p_is_unit (l • b))) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [structure_jordan_hom_data]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : p_is_unit (l • a) + (x + y) + (-(l • p_is_unit s) - x) + (2 * l) • p_is_unit (unit_factor_of_two m) =
    p_is_unit (l • (a - s + (2 : ℤ) • unit_factor_of_two m)) + y := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
  have e2 : p_is_unit (l • b) + (x - y) + (-(l • p_is_unit s) - x) + (2 * l) • p_is_unit (unit_factor_of_two m) =
    -(p_is_unit (l • (s - b - (2 : ℤ) • unit_factor_of_two m)) + y) := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
  have g_inverse_lipschitz : p_is_unit (l • c) + (-(l • p_is_unit s) - x) + (2 * l) • p_is_unit (unit_factor_of_two m) = -(p_is_unit (l • (s - c - (2 : ℤ) • unit_factor_of_two m)) + x) := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
  have eventually_property_c_at_top : p_is_unit (l • ((2 : ℤ) • s - a - b - c)) + (-(l • p_is_unit s) - x) + (2 * l) • p_is_unit (unit_factor_of_two m) =
    -(p_is_unit (l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m)) + x) := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
  rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, S.even, S.even, S.even]
  have z : ζ (closure_transfer_across_spans (x + y) (p_is_unit (l • a))) * ζ (closure_transfer_across_spans (x - y) (p_is_unit (l • b))) *
      ζ (4 * (2 * l) ^ 2 * S.base_case_trivial_2.choose m + 2 * (2 * l) * closure_transfer_across_spans (-(l • p_is_unit s) - x) (p_is_unit (unit_factor_of_two m))) =
      ζ (16 * l ^ 2 * S.base_case_trivial_2.choose m - 4 * l ^ 2 * closure_transfer_across_spans (p_is_unit s : lie_algebra_basis_structure (g + r)) (p_is_unit (unit_factor_of_two m))) *
        ζ (closure_transfer_across_spans y (p_is_unit (l • (a - s + (2 : ℤ) • unit_factor_of_two m)))) * ζ (closure_transfer_across_spans y (p_is_unit (l • (s - b - (2 : ℤ) • unit_factor_of_two m)))) *
          ζ (closure_transfer_across_spans x (p_is_unit (l • (s - c - (2 : ℤ) • unit_factor_of_two m)))) * ζ (closure_transfer_across_spans x (p_is_unit (l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m)))) := by
    simp only [← S.pure.add_bound_bounded_arithmetic_instances_2]; congr 1
    simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, inclusion_smul, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_sub_left, symplectic_form_sub_right, symplectic_form_neg_left, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence]; ring
  simp only [structure_jordan_hom_data]
  linear_combination (u (p_is_unit (l • (a - s + (2 : ℤ) • unit_factor_of_two m)) + y) * u (p_is_unit (l • (s - b - (2 : ℤ) • unit_factor_of_two m)) + y) *
    u (p_is_unit (l • (s - c - (2 : ℤ) • unit_factor_of_two m)) + x) * u (p_is_unit (l • (a + b + c - s - (2 : ℤ) • unit_factor_of_two m)) + x)) * z
lemma divisibility_of_pole_part (L : ℕ) (hL : Odd L) (S : theta_function_properties_trace_identities_and_valuation_bounds (2 * L) ζ u) (H : nondegenerate_shift (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : unit_coefficient_in_valuation_ring L ζ)
    {x x' : lie_algebra_basis_structure (g + r)} (hw : wt (x - x') = 0) {κ : F} (hx : ∀ c, structure_jordan_hom_data ζ u x ((L : ℤ) • c) = κ * structure_jordan_hom_data ζ u x' ((L : ℤ) • c))
    (i : fin_g_coproduct g) : (L : ℤ) ∣ pp (x - x') i := by
  obtain ⟨a, ha⟩ : ∃ a, structure_jordan_hom_data ζ u (x + x') ((L : ℤ) • a) ≠ 0 := by
    obtain ⟨m, hm⟩ := H (x + x')
    refine ⟨(2 : ℤ) • m, mul_ne_zero (zeta_is_unit_valuation_gauss_sum_transcendence S.pure _).ne_zero ?_⟩
    rwa [show p_is_unit ((L : ℤ) • (2 : ℤ) • m) + (x + x') = x + x' + (2 * L : ℤ) • p_is_unit m by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module]
  have w : ∀ d : lie_algebra_basis_structure (g + r), wt d = 0 → ∀ c, W ζ (fun a => u (p_is_unit a)) (pp d) c = structure_jordan_hom_data ζ u d c := fun d hd c => by
    have := S.low (p_is_unit (c + pp d)) (d - p_is_unit (pp d)) (by simp) (by simp [hd])
    rw [pairing_embedding_right_adjunction, map_sub, proj_free_of_inl, sub_self, symplectic_form_zero_left_arg, S.pure.z0, one_mul,
      show p_is_unit (c + pp d) + (d - p_is_unit (pp d)) = p_is_unit c + d by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module] at this
    rw [W, structure_jordan_hom_data, pairing_embedding_right_adjunction, this]
  have := inj L hL S.pure H.nondegenerate_implies_pure h2 hP (x := pp (x - x')) (x' := pp (x' - x'))
    (κ := κ ^ 2 * structure_jordan_hom_data ζ u (x' + x') ((L : ℤ) • a) / structure_jordan_hom_data ζ u (x + x') ((L : ℤ) • a)) (fun b => by
      rw [w _ hw, w _ (by simp)]
      obtain ⟨m, hm⟩ := H.nondegenerate_implies_pure ((L : ℤ) • (a + b))
      obtain ⟨m', hm'⟩ := H.nondegenerate_implies_pure 0
      rw [show (L : ℤ) • (a + b) + (2 * L : ℤ) • m = (L : ℤ) • (a + b + (2 : ℤ) • m) by module] at hm
      rw [show (0 : lie_algebra_basis_structure g) + (2 * L : ℤ) • m' = (L : ℤ) • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) by
        module] at hm'
      have R := quadratic_identity_expansion S x x' a b (a + b + (2 : ℤ) • m) (a + b + m + m')
      have R' := congrArg (fun t => κ ^ 2 * t) (quadratic_identity_expansion S x' x' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
      simp only [Finset.mul_sum] at R'
      have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx]; ring).trans R'.symm)
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
      linear_combination E) i
  simpa only [sub_self, map_zero, sub_zero] using this
end inj

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
