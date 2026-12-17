import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple)

private theorem linear_map_matrix_factorization {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : surjective_pair_condition φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have ratio_le_sum_cross : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [ratio_le_sum_cross]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem weight_transfer_via_matrix {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : compatible_weight_transfer φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [eval_2, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem rank_one_factor_left {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (witt_vector_over_Zp p)) (N : Matrix 𝒜 𝒜' (witt_vector_over_Zp p)) (h : matrix_submodule_retraction (M * N)) : matrix_submodule_retraction M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold matrix_submodule_retraction at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem matrix_inverse_preserved_under_cast {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, h]
  simp

private def matrix_mod_hom (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem matrix_mod_hom_surjective (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (matrix_mod_hom q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, matrix_inverse_preserved_under_cast h, Matrix.one_mulVec]

private theorem matrix_mod_commutes_with_reduction (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    matrix_mod_hom q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [matrix_mod_hom, Matrix.mulVec, dotProduct]

private theorem matrix_mod_hom_expanded (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : matrix_mod_hom q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [matrix_mod_hom, Matrix.mulVec, dotProduct]

private theorem weight_matrix_factorization_in_algebra {A : masking_structure} (P : A.homogeneous_prime_annihilator) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.computable_with_exp_bound} {w' : σ → 𝒜' → A.computable_with_exp_bound} (h : compatible_weight_transfer φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → witt_vector_over_Zp P.1) := by
  ext α l'
  simp [Matrix.mul_apply, weight_transfer_via_matrix h hL α l', map_sum]

theorem approximation_data_implies_structure_sieve_bilinear_intersection_axioms_2 : approximation_implies_structure_alias := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_fiber_component, -, -, -, -, -, -, eval_linear_fiber_at_infinity, h_eval_property, h_homogeneous_in_ideal_2, -, -, h_remaining_13,
    h_axioms_conj, -, h_approx_monotone, -, -, -, -⟩ := bounded_height_framework_2.E.all_axioms_conjunction_holds
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have h_main_bound_3 : ∀ (g : exists_renaming_subgroup) (x : A.M.F), A.fiber_map_x P (g • x) = g • A.fiber_map_x P x :=
    fun g x => masking_structure.equivariant_under_to P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (h_approx_monotone _ Z E p' p hE hp')
    have h2 : dist (A.fiber_map_x P y') (A.fiber_map_x P y) ≤ dist y' y := by
      simpa using (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y' y
    linarith [dist_triangle (A.fiber_map_x P y') (A.fiber_map_x P y) (S.scaled_y0 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.fiber_map_x P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.fiber_map_x P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [masking_structure.proj_smul_x, hc.construct_jacket_instance.smul _ _ _ _ hE.1 hF, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.fiber_map_x P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.fiber_map_x P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.fiber_map_x P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.construct_jacket_instance.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := shift_isometry (A.fiber_map_x P y) (A.fiber_map_x P y') u v
    linarith [dist_triangle (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' morphism_evaluation_at_points hoff pullback_pos_def_instance
    obtain ⟨L, R, factorization_eq, hL⟩ := linear_map_matrix_factorization pullback_pos_def_instance.1
    have hW := weight_matrix_factorization_in_algebra P pullback_pos_def_instance hL
    have hF' : matrix_nonsingularity_mod_p P w' := by
      refine rank_one_factor_left _ (R.map (Int.cast : ℤ → witt_vector_over_Zp P.1)) ?_
      rw [hW, Matrix.mul_assoc, matrix_inverse_preserved_under_cast factorization_eq, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' h_k_exists_2 => ?_⟩
    have hq : ∀ ω, matrix_mod_hom _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (primrec_fst_of_tuple φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [matrix_mod_commutes_with_reduction]
      ext β
      simp [primrec_fst_of_tuple, hL]
    have h1 := h_homogeneous_in_ideal_2 _ Z' E' (p - p') (primrec_fst_of_tuple φ Z') (matrix_mod_hom _ L) h_k_exists_2 (matrix_mod_hom_surjective _ factorization_eq) hq
    have h2 := eval_linear_fiber_at_infinity _ _ _ _ _ _ h1 (h_axioms_conj _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := h_eval_property _ _ _ _ h2 (fun α => (morphism_evaluation_at_points α).loc_rename g) g⁻¹
    have h_transform_inv_cancel : transformed_process g⁻¹ (transformed_process g Z) = Z := by
      rw [← h_fiber_component, inv_mul_cancel]
      rfl
    rw [h_transform_inv_cancel] at h3
    have h4 : dist (A.fiber_map_x P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => matrix_mod_hom _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact matrix_mod_hom_expanded _ L _ α
    have h_rk_apply : (fun α => probabilistic_independence_bounds.loc_rename g (probabilistic_independence_bounds.loc_rename g⁻¹
        (fun ω => matrix_mod_hom ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => matrix_mod_hom _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => matrix_mod_hom ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : probabilistic_independence_bounds.proper_analytic_action_data fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [matrix_mod_hom_expanded] using h1.1
    change dist (A.fiber_map_x P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.construct_jacket_instance.pull E' L _ a h_k_exists_2.1 hU hF, ← hΦ, ← h_rk_apply, ← hc.construct_jacket_instance.r_equivariance_under_sl2z _ _ a g h3.1 hF,
      h_main_bound_3, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' morphism_evaluation_at_points ⟨E₀, h_disjoint_surj_2⟩ hoff pullback_pos_def_instance hs
    obtain ⟨L, R, factorization_eq, hL⟩ := linear_map_matrix_factorization pullback_pos_def_instance.1
    have hW := weight_matrix_factorization_in_algebra P pullback_pos_def_instance hL
    have hF' : matrix_nonsingularity_mod_p P w' := rank_one_factor_left _ (L.map (Int.cast : ℤ → witt_vector_over_Zp P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' h_k_exists_2 => ?_⟩
    have hq : ∀ ω, matrix_mod_hom _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (primrec_fst_of_tuple φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [matrix_mod_commutes_with_reduction]
      ext β
      simp [primrec_fst_of_tuple, hL]
    have h1 := h_homogeneous_in_ideal_2 _ Z E₀ p (primrec_fst_of_tuple φ Z) (matrix_mod_hom _ L) h_disjoint_surj_2 (matrix_mod_hom_surjective _ factorization_eq) hq
    have h2 := h_eval_property _ _ _ _ h1 (fun β => (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp fun v => φ v β) g
    have h3 := eval_linear_fiber_at_infinity _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => matrix_mod_hom _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact matrix_mod_hom_expanded _ L _ α
    have hU : probabilistic_independence_bounds.proper_analytic_action_data fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [matrix_mod_hom_expanded] using h1.1
    have first_map_eq : dist (A.fiber_map_x P (g • y))
        (S.ξ P.1 (fun α => probabilistic_independence_bounds.loc_rename g fun ω => matrix_mod_hom _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.construct_jacket_instance.r_equivariance_under_sl2z _ _ a g h1.1 hF', hΦ, hc.construct_jacket_instance.pull E₀ L _ a h_disjoint_surj_2.1 hU hF', ← hW, h_main_bound_3,
        _root_.dist_smul]
      exact hR E₀ h_disjoint_surj_2
    have infimum_related_value := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 h_k_exists_2.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg h_k_exists_2.2
    have nonvanishing_log_representation : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.linear_poly_t := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(probabilistic_independence_bounds.H fun ω =>
        probabilistic_independence_bounds.loc_rename g (fun ω => matrix_mod_hom _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.linear_poly_t)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := h_remaining_13 _ Z' _ E' (p + p') p'' h3 h_k_exists_2 hs α
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left nonvanishing_log_representation (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have h_second_in_k0 := infimum_related_value.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.fiber_map_x P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add first_map_eq h_second_in_k0
      _ = _ := by
        rw [algebraic_cocycle_data.entropy_bound_expression]
        ring

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
