import Proofs.hypothesis_implication_chain_2
import Proofs.hahn_series_base_change_3

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open Cone adelic_structure integral_covering_and_lifting bounded_height_framework.main_multivariable_approximation

section Points
variable {K : Type} [Field K] [CharZero K]

private abbrev embedding_to_complex_hahn_series_coefficients_and_embeddings {R : Subalgebra ℚ K} (φ : complex_points_of_subalgebra R) : R →ₐ[ℚ] ℂ := φ

private def restrict_embedding_to_smaller_subalgebra {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : complex_points_of_subalgebra R') : R →+* ℂ :=
  ((embedding_to_complex_hahn_series_coefficients_and_embeddings φ).comp (Subalgebra.inclusion hle)).toRingHom

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 {R : Subalgebra ℚ K} (φ : complex_points_of_subalgebra R) {a : K} (h : a ∈ R) : φ.val a = embedding_to_complex_hahn_series_coefficients_and_embeddings φ ⟨a, h⟩ := by
  simp only [complex_points_of_subalgebra.val, h, ↓reduceDIte]

private lemma restrict_embedding_eval_eq_val {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : complex_points_of_subalgebra R') (a : R) :
    restrict_embedding_to_smaller_subalgebra hle φ a = φ.val (a : K) := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 φ (hle a.2)]
  rfl

private lemma ring_hom_invertible_nonzero {R : Subalgebra ℚ K} (φ : complex_points_of_subalgebra R) {a : K} (ha : a ≠ 0) (hR : a ∈ R) (hR' : a⁻¹ ∈ R) :
    φ.val a ≠ 0 := by
  intro h0
  have e : (⟨a, hR⟩ : R) * ⟨a⁻¹, hR'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have := congrArg (embedding_to_complex_hahn_series_coefficients_and_embeddings φ) e
  rw [map_mul, map_one, ← val_agrees_with_phi_height_bound_roth_theorem_2 φ hR, h0, zero_mul] at this
  exact zero_ne_one this

private lemma embedding_commutes_with_rational_function {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ : complex_points_of_subalgebra R) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      MvPolynomial.aeval (fun p => φ.val (x p)) r / MvPolynomial.aeval (fun p => φ.val (x p)) s := by
  let y : Fin N → R := fun p => ⟨x p, hx p⟩
  have hφ : (fun p => φ.val (x p)) = fun p => embedding_to_complex_hahn_series_coefficients_and_embeddings φ (y p) := funext fun p => val_agrees_with_phi_height_bound_roth_theorem_2 φ (hx p)
  have complex_sign_to_zmod2 : ∀ t : MvPolynomial (Fin N) ℚ, MvPolynomial.aeval x t = (MvPolynomial.aeval y t : K) := fun t => by
    rw [show (MvPolynomial.aeval y t : K) = R.val (MvPolynomial.aeval y t) from rfl, MvPolynomial.comp_aeval_apply]
    rfl
  rw [hφ, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [complex_sign_to_zmod2 s] at hs
  have hmem : (MvPolynomial.aeval x r) * (MvPolynomial.aeval x s)⁻¹ ∈ R := by
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2]; exact R.mul_mem (MvPolynomial.aeval y r).2 hs
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 φ hmem]
  have e : (⟨_, hmem⟩ : R) = MvPolynomial.aeval y r * ⟨_, hs⟩ := Subtype.ext (by simp [complex_sign_to_zmod2])
  rw [e, map_mul]
  congr 1
  by_cases h0 : (MvPolynomial.aeval y s : K) = 0
  · have h1 : MvPolynomial.aeval y s = 0 := Subtype.ext h0
    have h2 : (⟨_, hs⟩ : R) = 0 := Subtype.ext (by simp [h0])
    rw [h2, h1, map_zero, inv_zero]
  · have e' : MvPolynomial.aeval y s * ⟨_, hs⟩ = 1 := Subtype.ext (by simp [h0])
    have := congrArg (embedding_to_complex_hahn_series_coefficients_and_embeddings φ) e'
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this

private lemma embedding_agrees_on_generators_implies_equal_on_rational_functions {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ φ' : complex_points_of_subalgebra R)
    (h : ∀ p, φ.val (x p) = φ'.val (x p)) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      φ'.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) := by
  rw [embedding_commutes_with_rational_function x hx r s hs, embedding_commutes_with_rational_function x hx r s hs, funext h]

end Points

private lemma finitely_generated_subalgebra_is_countable {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (h : R.FG) : Countable R := by
  obtain ⟨G, rfl⟩ := h
  rw [Algebra.adjoin_eq_range]
  exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval Subtype.val))

private lemma bound_monotone_increasing_hahn_series_coefficients_and_embeddings {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {β β' : X → ℝ} (h : U.algebraic_independence_bounding β)
    (hle : U.Le β β') : U.algebraic_independence_bounding β' := by
  obtain ⟨k, hk, f, ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, hC⟩, hf⟩ := h
  obtain ⟨B, hB⟩ := hle
  refine ⟨k, hk, f, ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, max C 0 * Real.exp (k * B), fun x hx => ?_⟩, hf⟩
  have h1 : ((k : ℝ) • β) x ≤ k * B + ((k : ℝ) • β') x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hB x hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (((k : ℝ) • β) x) := hC x hx
    _ ≤ max C 0 * Real.exp (((k : ℝ) • β) x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (k * B + ((k : ℝ) • β') x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (le_max_right _ _)
    _ = max C 0 * Real.exp (k * B) * Real.exp (((k : ℝ) • β') x) := by rw [Real.exp_add, mul_assoc]

private lemma system_positive_at_index {Q : System} (hQ : Q.entropy_admissibility) (c : ℕ) : 0 < Q.step_three c :=
  Nat.mul_pos hQ.weights.1 (Nat.factorial_pos _)

private lemma small_element_is_unit_in_char_zero {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K) (g : ℕ) : IsUnit (small g : R) := by
  have h0 : (small g : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · simpa using R.algebraMap_mem ((small g : ℚ)⁻¹)
  · simp [h0]


private lemma map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : extended_curve_data R g n) (ρ : R →+* R')
    (q : index_type_resolution_approximation_system n) : (M.map ρ).indicator_map q = ρ (M.indicator_map q) := by
  rcases q with q | q <;> rfl

private lemma matrix_map_preserves_support (f_is_additive : matrix_completeness_property) {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} {M : extended_curve_data R g n}
    {S : Finset ℕ} (hg : 0 < g) (h : M.period_matrix_structure S) (ρ : R →+* R') : (M.map ρ).period_matrix_structure S := by
  refine ⟨⟨BaseChange.map_preserves_surjectivity ρ h.1.1, fun j w hw => ?_, BaseChange.differential_operator_property_preserved ρ h.1.2.2.1, h.1.2.2.2⟩,
    ((f_is_additive R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩
  show ρ (M.c j w) = 0
  rw [h.1.2.1 j w hw, map_zero]

private lemma exists_matrix_interpolating_system (f_is_additive : matrix_completeness_property) (table : pairing_pattern_structure) {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → index_type_resolution_approximation_system n}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : system_compatibility g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.is_cone_point x) (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (hx' : ∀ p, (x' p : K) = x p) :
    ∃ M : extended_curve_data R g n, M.period_matrix_structure S₀ ∧ M.indicator_map ∘ co = x' := by
  obtain ⟨M, hM, h_eval_eq_zero⟩ := (hD.point K x).1 hx.1
  have hu : IsUnit (small g : R.toSubring) := by
    obtain ⟨⟨a, b, hab, hba⟩, ha⟩ := small_element_is_unit_in_char_zero R g
    exact ⟨⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, Subtype.ext (congrArg Subtype.val hab),
      Subtype.ext (congrArg Subtype.val hba)⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  obtain ⟨M₀, h_continuous_bound, is_unit_preserved_under_ring_map⟩ := ((table g n S₀ Q co cell hg hD K).1 M hM).2.1 R.toSubring hu
    fun p => by rw [show M.indicator_map (co p) = (M.indicator_map ∘ co) p from rfl, h_eval_eq_zero, ← hx' p]; exact (x' p).2
  let e : R.toSubring →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨M₀.map e, ?_, funext fun p => Subtype.ext ?_⟩
  · exact matrix_map_preserves_support f_is_additive hg h_continuous_bound e
  · have := congrArg (fun E : extended_curve_data K g n => E.indicator_map (co p)) is_unit_preserved_under_ring_map
    simp only [map_coeff_composition] at this
    rw [show M.indicator_map (co p) = (M.indicator_map ∘ co) p from rfl, h_eval_eq_zero, ← hx' p] at this
    rw [Function.comp_apply, map_coeff_composition]
    exact this

section existence_of_subalgebra_and_chart_discriminant_height_main
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {R : Subalgebra ℚ K} {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n} {ξ : Fin n → K}
  {D : Fin n → Derivation ℚ K K}

private lemma valuation_of_unit_vector_positive (φ : complex_points_of_subalgebra R) {len : ℕ} (v : Fin len → K) (frame_derivative_formula : ∀ l, v l ∈ R ∧ (v l)⁻¹ ∈ R)
    (kernel_nonzero : ∃ l, v l ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag v) := by
  obtain ⟨l, hl⟩ := kernel_nonzero
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (ring_hom_invertible_nonzero φ hl (frame_derivative_formula l).1 (frame_derivative_formula l).2)) 2⟩

private lemma unit_valuation_bound (hU : main_hypotheses_bundle_discriminant_height_main U ξ D) (P : cone_data_cone_fundamental_theory K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (kernel_nonzero : ∀ i, ∃ l, P.w i l ≠ 0) (i : Fin 5) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (P.image_of_e_as_finset i) :=
  ⟨P.len, fun l => complex_points_of_subalgebra.val (P.w i l), fun l => hU.weakly_differentiable_of_norm_bounded _ (hw i l).1,
    fun φ _ => ⟨valuation_of_unit_vector_positive φ (P.w i) (hw i) (kernel_nonzero i), rfl⟩⟩

private lemma log_inequality_for_polynomial (hU : main_hypotheses_bundle_discriminant_height_main U ξ D) (P : cone_data_cone_fundamental_theory K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (kernel_nonzero : ∀ i, ∃ l, P.w i l ≠ 0) (hdom : ∀ l, valuation_dominance_condition_main_multivariable_approximation ℚ (P.w 2) (P.w 3 l)) : U.Le 0 P.θ := by
  choose B hB using fun l => hU.height_one_set (Fin P.len) (P.w 2) (P.w 3 l) (fun j => (hw 2 j).1) (hw 3 l).1 (hdom l)
  refine ⟨|Real.log (∑ l, B l)|, fun φ _ => ?_⟩
  have h2 := valuation_of_unit_vector_positive φ (P.w 2) (hw 2) (kernel_nonzero 2)
  have h3 := valuation_of_unit_vector_positive φ (P.w 3) (hw 3) (kernel_nonzero 3)
  have hle : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 3)) ≤ (∑ l, B l) * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hB l φ
  have hS : 0 < ∑ l, B l := pos_of_mul_pos_left (h3.trans_le hle) h2.le
  have := Real.log_le_log h3 hle
  rw [Real.log_mul hS.ne' h2.ne'] at this
  simp only [Pi.zero_apply, cone_data_cone_fundamental_theory.θ, Pi.sub_apply, cone_data_cone_fundamental_theory.image_of_e_as_finset]
  linarith [le_abs_self (Real.log (∑ l, B l))]

end existence_of_subalgebra_and_chart_discriminant_height_main

private lemma valuation_zero_at_zero_valuation_residue_field_approximation {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : complex_points_of_subalgebra R) : φ.val (0 : K) = 0 := by
  unfold complex_points_of_subalgebra.val
  split_ifs
  · exact map_zero (embedding_to_complex_hahn_series_coefficients_and_embeddings φ)
  · rfl

private lemma ring_hom_preserves_pow_discriminant_height_main {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : complex_points_of_subalgebra R) {a : K} (ha : a ∈ R)
    (k : ℕ) : φ.val (a ^ k) = φ.val a ^ k := by
  simp only [complex_points_of_subalgebra.val, ha, pow_mem ha k, ↓reduceDIte]
  exact map_pow (embedding_to_complex_hahn_series_coefficients_and_embeddings φ) ⟨a, ha⟩ k

private lemma matrix_map_satisfies_property {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → index_type_resolution_approximation_system n}
    {cell : Fin Q.r → Finset ℕ} (hD : system_compatibility g n S₀ Q co cell) {R : Type} [CommRing R] {M : extended_curve_data R g n}
    (hM : M.period_matrix_structure S₀) (hu : IsUnit (small g : R)) {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L)
    (existence_special_eigenvector : Q.is_cone_point (ρ ∘ M.indicator_map ∘ co)) : (M.map ρ).eventually_proj_converges := by
  have hd := hD.discr R M Q.base hu hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
  refine (hd L ρ).1 ?_
  obtain ⟨l, hl⟩ := existence_special_eigenvector.2
  refine ⟨l, ?_⟩
  have key : ρ (MvPolynomial.aeval (M.indicator_map ∘ co) (Q.δ Q.base l)) =
      MvPolynomial.aeval (ρ ∘ M.indicator_map ∘ co) (Q.δ Q.base l) :=
    congrArg (fun F => F (Q.δ Q.base l)) (MvPolynomial.comp_aeval (R := ℤ) (f := M.indicator_map ∘ co) ρ.toIntAlgHom)
  rw [key]
  exact hl

private lemma log_bounded_by_matrix_valuation {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → index_type_resolution_approximation_system n}
    {cell : Fin Q.r → Finset ℕ} (hD : system_compatibility g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    {R R' : Subalgebra ℚ K} (hle : R ≤ R') (M : extended_curve_data R g n) (x : Fin Q.N → K)
    (hC : ∀ p, (M.indicator_map (co p) : K) = x p) {len : ℕ} (v : Fin len → K)
    (frame_derivative_formula : insert 0 (Set.range v) = insert 0 (Set.range (Q.pow x)))
    (eval_eq_value : ∀ l, v l ∈ R' ∧ (v l)⁻¹ ∈ R') (kernel_nonzero : ∃ l, v l ≠ 0) :
    ∃ B, ∀ φ : complex_points_of_subalgebra R', Real.log (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag v)) ≤ Real.log (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).top_val + B := by
  classical
  refine ⟨Real.log len, fun φ => ?_⟩
  have hnn : ∀ q ∈ (full_index_range g n).filter (fun q => 0 < q.masked_perturbed_ratio_flat_main_constructions),
      0 ≤ ‖(M.map (restrict_embedding_to_smaller_subalgebra hle φ)).indicator_map q‖ ^ (2 * (small g / q.masked_perturbed_ratio_flat_main_constructions.toNat)) := fun _ _ => by positivity
  have log_height_bound : ∀ l, ‖φ.val (v l)‖ ^ 2 ≤ (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).top_val := by
    intro l
    by_cases h0 : v l = 0
    · rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    have hmem : v l ∈ insert 0 (Set.range (Q.pow x)) := frame_derivative_formula ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
    rcases hmem with h | ⟨p, hp⟩
    · exact absurd h h0
    have hwt : 0 < Q.wt p := by
      by_contra hw
      apply h0
      simp only [← hp, System.pow, hw, ↓reduceIte]
    have hq : co p ∈ (full_index_range g n).filter (fun q => 0 < q.masked_perturbed_ratio_flat_main_constructions) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have : co p ∈ (full_index_range g n : Set (index_type_resolution_approximation_system n)) := hD.box.1 ▸ Set.mem_range_self p
        exact this
      · rw [← hD.box.2.1 p]; exact hwt
    have hc : (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).indicator_map (co p) = φ.val (x p) := by
      rw [map_coeff_composition, ← hC p, ← restrict_embedding_eval_eq_val hle]
    have hxR : x p ∈ R' := hC p ▸ hle (M.indicator_map (co p)).2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
    simp only [hc, ← hp, System.pow, hwt, ↓reduceIte]
    rw [ring_hom_preserves_pow_discriminant_height_main φ hxR, norm_pow, ← pow_mul, ← hD.box.2.1 p, hD.degree_constraints.1, mul_comm]
  obtain ⟨l₀, hl₀⟩ := kernel_nonzero
  have hpos : 0 < ‖φ.val (v l₀)‖ ^ 2 := by
    have := ring_hom_invertible_nonzero φ hl₀ (eval_eq_value l₀).1 (eval_eq_value l₀).2
    positivity
  have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag v) = ∑ l, ‖φ.val (v l)‖ ^ 2 := rfl
  have padic_val_bound : ‖φ.val (v l₀)‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag v) := by
    rw [analytic_at_squared_norm]
    exact Finset.single_le_sum (f := fun l => ‖φ.val (v l)‖ ^ 2) (fun l _ => by positivity)
      (Finset.mem_univ l₀)
  have h_card_sum_2 : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag v) ≤ len * (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).top_val := by
    rw [analytic_at_squared_norm]
    calc ∑ l, ‖φ.val (v l)‖ ^ 2 ≤ ∑ _l : Fin len, (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).top_val :=
          Finset.sum_le_sum fun l _ => log_height_bound l
      _ = len * (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).top_val := by simp
  have hM : 0 < (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).top_val := lt_of_lt_of_le hpos (log_height_bound l₀)
  have hlen : (0 : ℝ) < len := Nat.cast_pos.2 (Fin.pos l₀)
  rw [add_comm, ← Real.log_mul hlen.ne' hM.ne']
  exact Real.log_le_log (lt_of_lt_of_le hpos padic_val_bound) h_card_sum_2

theorem main_pairwise_implication_result : pairwise_implication_sieve_to_system_property_transfer := by
  intro main_hypothesis_bundle_assembled f_is_additive table h_subfield_closure pullback_finite valuation_scaling_existence_valuation_ring_core sub_fin_succ padic_valuation_approximation g n S₀ Q co cell hg hD K L _ _ _ _ c x hx
    hgen hsplit hc
  have hQ : Q.entropy_admissibility := h_subfield_closure g n S₀ Q co cell hg hD
  obtain ⟨R, x', len, w, h_witness_107, hx', h_pullback_3, h_lift_decomposition⟩ := pullback_finite Q K L c x hQ hx hsplit hc
  obtain ⟨M, hMf, h_matrix⟩ := exists_matrix_interpolating_system f_is_additive table hg hD x hx R x' hx'
  have hm := system_positive_at_index hQ c
  let P : cone_data_cone_fundamental_theory K := ⟨len, fun i l => (w i l : K), Q.step_three c⟩
  have hRK := h_pullback_3 K R.val.toRingHom
  have kernel_nonzero : ∀ i, ∃ l, P.w i l ≠ 0 := fun i => by
    obtain ⟨l, hl⟩ := hRK.2.1 i
    exact ⟨l, hl⟩
  have hdom : ∀ l, valuation_dominance_condition_main_multivariable_approximation ℚ (P.w 2) (P.w 3 l) := fun l O _ => (hRK.2.2 O).1 l
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcomp : (((algebraMap K L).comp R.val.toRingHom) ∘ x') = algebraMap K L ∘ x := by
    funext p; simp [hx']
  refine ⟨P, dvd_rfl, ?_, h_lift_decomposition, fun O _ => ?_⟩
  swap
  · have hr_applied := ((h_pullback_3 L ((algebraMap K L).comp R.val.toRingHom)).2.2 O).2 (hcomp ▸ hsplit)
    rw [hcomp] at hr_applied
    exact ⟨fun a ha => (hr_applied.1 a).1 ha, fun hg => hr_applied.2.1 hg⟩
  classical
  have hu := small_element_is_unit_in_char_zero R g
  have : Countable R := finitely_generated_subalgebra_is_countable h_witness_107
  have valid_encoding_pair : Val_valid_encoding_pair Q (M.indicator_map ∘ co) w (Q.step_three c) := h_matrix ▸ h_pullback_3
  have hsmooth : M.smooth_homogeneous := fun L _ _ ρ hρ => by
    have : CharZero L := charZero_of_injective_ringHom hρ
    exact (matrix_map_satisfies_property hD hMf hu ρ (valid_encoding_pair L ρ).1).1
  have hinj : Function.Injective M.val := by
    let ρ : R →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp R.val.toRingHom
    have hA := (matrix_map_satisfies_property hD hMf hu ρ (valid_encoding_pair _ ρ).1).2
    exact fun i j hij => hA (congrArg (fun v => ρ ∘ v) hij)
  obtain ⟨h, height_bound_with_discriminant_height_and_lattice_definitions, h_fiber_product⟩ := sub_fin_succ g n R M hg hMf.2 hsmooth hinj
  obtain ⟨G, hG⟩ := h_witness_107
  refine ⟨hm, kernel_nonzero, hdom, fun k ξ => ?_⟩
  have hξ : ∀ i, ∃ r s : MvPolynomial (Fin Q.N) ℚ,
      ξ i = MvPolynomial.aeval x r / MvPolynomial.aeval x s := fun i =>
    (IntermediateField.mem_adjoin_range_iff ℚ x (ξ i)).1 (show ξ i ∈ V.algebraic_independence_bounding.gen x from hgen ▸ IntermediateField.mem_top)
  choose r s hrs using hξ
  refine ⟨G ∪ insert (h : K)⁻¹ (Finset.univ.image fun i => (MvPolynomial.aeval x (s i))⁻¹),
    fun D R' U hU _ hTR h_partial_choice => ?_⟩
  have hle : R ≤ R' := hG ▸ Algebra.adjoin_le fun a ha => hTR a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have complex_sign_to_zmod2 : ∀ a : R, (fun φ => restrict_embedding_to_smaller_subalgebra hle φ a) = complex_points_of_subalgebra.val (a : K) :=
    fun a => funext fun φ => restrict_embedding_eval_eq_val hle φ a
  have infimum_related_value : ∀ a : R, U.polynomial_growth_holomorphic fun φ => restrict_embedding_to_smaller_subalgebra hle φ a := fun a => by
    rw [complex_sign_to_zmod2]; exact hU.weakly_differentiable_of_norm_bounded _ (hle a.2)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 ⟨G, hG⟩
  have generic_point_result := valuation_scaling_existence_valuation_ring_core g n S₀ Q co cell hg hD R M len (Q.step_three c) k w (complex_points_of_subalgebra R') U (restrict_embedding_to_smaller_subalgebra hle) hMf hm
    valid_encoding_pair hU.prime_homogeneous_ideal_from_evaluation.1 infimum_related_value
  have hwt : ∀ i, masked_perturbed_ratio_flat_main_constructions (restrict_embedding_to_smaller_subalgebra hle) (w i) = P.image_of_e_as_finset i := fun i => funext fun φ => by
    simp only [masked_perturbed_ratio_flat_main_constructions, cone_data_cone_fundamental_theory.image_of_e_as_finset, restrict_embedding_eval_eq_val]
    rfl
  have hψ : ((Q.step_three c : ℝ)⁻¹ • (masked_perturbed_ratio_flat_main_constructions (restrict_embedding_to_smaller_subalgebra hle) (w 0) - masked_perturbed_ratio_flat_main_constructions (restrict_embedding_to_smaller_subalgebra hle) (w 1))) = P.ψ := by
    rw [hwt, hwt]; rfl
  have hθ : masked_perturbed_ratio_flat_main_constructions (restrict_embedding_to_smaller_subalgebra hle) (w 2) - masked_perturbed_ratio_flat_main_constructions (restrict_embedding_to_smaller_subalgebra hle) (w 3) = P.θ := by
    rw [hwt, hwt]; rfl
  rw [hψ, hθ] at generic_point_result
  have hcont : ∀ a : R, Continuous fun φ => restrict_embedding_to_smaller_subalgebra hle φ a := fun a => by
    rw [complex_sign_to_zmod2]
    exact (continuous_apply (a : K)).comp (continuous_induced_dom (f := fun (φ : complex_points_of_subalgebra R') (s : K) => φ.val s))
  have hh : ∀ φ, restrict_embedding_to_smaller_subalgebra hle φ h ≠ 0 := fun φ => by
    rw [restrict_embedding_eval_eq_val]
    exact ring_hom_invertible_nonzero φ (fun h' => height_bound_with_discriminant_height_and_lattice_definitions (Subtype.ext h')) (hle h.2) (hTR _ (by simp))
  obtain ⟨A, h_rotation_invariant, det_bound_divisibility⟩ := h_fiber_product k (complex_points_of_subalgebra R') U (restrict_embedding_to_smaller_subalgebra hle) P.ψ P.θ hcont hh hU.prime_homogeneous_ideal_from_evaluation infimum_related_value generic_point_result
  have vanishing_pair : ∀ i l, P.w i l ∈ R' ∧ (P.w i l)⁻¹ ∈ R' := h_partial_choice
  have h_generic := unit_valuation_bound hU P vanishing_pair kernel_nonzero
  have h_has_good_limit_4 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation P.ψ := Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span (h_generic 0)) (Submodule.subset_span (h_generic 1)))
  have has_good_limit_12 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation P.θ :=
    Submodule.sub_mem _ (Submodule.subset_span (h_generic 2)) (Submodule.subset_span (h_generic 3))
  have group_convolution_form : ∀ φ, (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).period_matrix_structure S₀ ∧ IsIntegrallyClosed (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).ring :=
    fun φ => ⟨matrix_map_preserves_support f_is_additive hg hMf _, (matrix_map_satisfies_property hD hMf hu _ (valid_encoding_pair ℂ (restrict_embedding_to_smaller_subalgebra hle φ)).1).1⟩
  have h_deg : ∀ q, U.polynomial_growth_holomorphic fun φ => (M.map (restrict_embedding_to_smaller_subalgebra hle φ)).indicator_map q := fun q => by
    simp only [map_coeff_composition]; exact infimum_related_value (M.indicator_map q)
  refine ⟨⟨A, h_rotation_invariant, det_bound_divisibility⟩, ?_, ?_⟩
  · intro Y _ V ι hV h_extra_82 card_le_m hypothesis_3 h_choose_13
    have hb := main_hypothesis_bundle_assembled.bounded k (complex_points_of_subalgebra R') Y U V ι A P.ψ P.θ hU.prime_homogeneous_ideal_from_evaluation.1 hV.1 h_extra_82 card_le_m hypothesis_3 h_has_good_limit_4 has_good_limit_12
      (log_inequality_for_polynomial hU P vanishing_pair kernel_nonzero hdom) h_rotation_invariant det_bound_divisibility h_choose_13
    have h_intro_b := (main_hypothesis_bundle_assembled.curve_decomposition_on_zero_set k (complex_points_of_subalgebra R') U hU.prime_homogeneous_ideal_from_evaluation.1).2 1 Y V ι hV.1 h_extra_82 card_le_m hypothesis_3
    obtain ⟨E, hE⟩ := (padic_valuation_approximation g n 1 S₀ Y V (fun y => M.map (restrict_embedding_to_smaller_subalgebra hle (ι y))) (P.ψ ∘ ι) hg hV
      (h_intro_b.2.2.2 _ h_has_good_limit_4) (fun q => h_intro_b.2.1 _ (h_deg q)) (fun y _ => group_convolution_form (ι y))
      (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, add_order_eq_n, -⟩ := (generic_point_result (ι ∘ σ) (h_intro_b.1 σ hσ)).1
        exact ⟨N, e, C', hC', add_order_eq_n⟩)).2 rfl hb.1 hb.2
    have h_mem_ring : ∀ p, x p ∈ R' := fun p => hx' p ▸ hle (x' p).2
    have h_analytic_at_2 : ∀ y ∈ V.Ω, ∀ p, (ι y).val (x p) = E.indicator_map (co p) := fun y hy p => by
      rw [← hE y hy, map_coeff_composition, restrict_embedding_eval_eq_val, ← hx' p, ← h_matrix]; rfl
    by_cases hV0 : V.Ω.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hV0
      refine ⟨U.p (ι y₀), fun y hy => ?_⟩
      rw [hU.proj]
      funext i
      simp only [complex_points_of_subalgebra.evaluate_tag, hrs]
      exact embedding_agrees_on_generators_implies_equal_on_rational_functions x h_mem_ring (r i) (s i) (hTR _ (by simp)) _ _ fun p => by
        rw [h_analytic_at_2 y hy, h_analytic_at_2 y₀ hy₀]
    · exact ⟨0, fun y hy => (hV0 ⟨y, hy⟩).elim⟩
  · intro ε hε
    have hW := (padic_valuation_approximation g n k S₀ (complex_points_of_subalgebra R') U (fun φ => M.map (restrict_embedding_to_smaller_subalgebra hle φ)) P.ψ hg hU.prime_homogeneous_ideal_from_evaluation h_has_good_limit_4 h_deg
      (fun φ _ => group_convolution_form φ) (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, add_order_eq_n, -⟩ := (generic_point_result σ hσ).1
        exact ⟨N, e, C', hC', add_order_eq_n⟩)).1 ε hε
    obtain ⟨B, hB⟩ := log_bounded_by_matrix_valuation hD hle M x (fun p => by rw [← hx' p, ← h_matrix]; rfl) (P.w 4) h_lift_decomposition (vanishing_pair 4)
      (kernel_nonzero 4)
    refine bound_monotone_increasing_hahn_series_coefficients_and_embeddings hW ⟨B, fun φ _ => ?_⟩
    have := hB φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hD.degree_constraints.2, cone_data_cone_fundamental_theory.image_of_e_as_finset]
    push_cast
    linarith

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
