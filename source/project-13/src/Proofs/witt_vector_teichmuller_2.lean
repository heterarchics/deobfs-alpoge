import Proofs.witt_vector_functional_properties

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace analytic_bounds_and_unit_det

variable {p : ℕ} [Fact p.Prime]

theorem identity_matrix_nonvanishing (σ : Type) [Fintype σ] [DecidableEq σ] : matrix_submodule_retraction (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (witt_vector_over_Zp p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold matrix_submodule_retraction
  rw [key]
  convert (Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem t_leq_linear_quadratic_implies_nonpositive {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem inner_product_form_continuity_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |inner_product_form x y - inner_product_form x' y'| ≤ norm_from_origin x * ε + (norm_from_origin y + ε) * ε := by
  have first : |inner_product_form x y - inner_product_form x y'| ≤ norm_from_origin x * ε :=
    (bregman_abs_lipschitz x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (norm_nonneg_normed_cone_structure_2 x))
  have hny : norm_from_origin y' ≤ norm_from_origin y + ε := by
    have := dist_triangle y' y 0
    simp only [normed_smul_metric_space.norm_from_origin] at *
    linarith
  have second : |inner_product_form x y' - inner_product_form x' y'| ≤ (norm_from_origin y + ε) * ε := by
    rw [dist_symm_normed_cone_structure x y', dist_symm_normed_cone_structure x' y']
    exact (bregman_abs_lipschitz y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((norm_nonneg_normed_cone_structure_2 y').trans hny))
  calc |inner_product_form x y - inner_product_form x' y'| = |(inner_product_form x y - inner_product_form x y') + (inner_product_form x y' - inner_product_form x' y')| := by ring_nf
    _ ≤ |inner_product_form x y - inner_product_form x y'| + |inner_product_form x y' - inner_product_form x' y'| := abs_add_le _ _
    _ ≤ norm_from_origin x * ε + (norm_from_origin y + ε) * ε := add_le_add first second

end analytic_bounds_and_unit_det

open analytic_bounds_and_unit_det in
theorem witt_vector_teichmuller_main_result : analytic_bounds_and_unit_det := by
  intro h_intro_6 p _ _ W n ζ ξ κ _ _ hex h_sum_filter pred_trace A σ _ _ _ _ Z w a b morphism_evaluation_at_points hw
  obtain ⟨κ₁, l, h_zeta⟩ := hex.zeta
  obtain ⟨E, hE, box_extension_bound⟩ := pred_trace (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (witt_vector_over_Zp p)))
    (fun i => if i then a else b) morphism_evaluation_at_points hw fun _ => identity_matrix_nonvanishing σ
  have hG := h_zeta.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |inner_product_form (ξ Z w a) (ξ Z w b) - G| ≤
      (norm_from_origin (ξ Z w a) + norm_from_origin (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := box_extension_bound ε hε
    have h_witt_congruence_2 : ∀ c : σ × Fin n → ℝ≥0, witt_congruence_pair (map_field_element hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (map_field_element hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_sum_filter.base E c hE] at h
      exact (h_intro_6 p W.M fun _ => map_field_element hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden := h_witt_congruence_2 a (by simpa using hN true)
    have fourier_transform_sum_b_identity := h_witt_congruence_2 b (by simpa using hN false)
    have hip : inner_product_form (map_field_element hΦ (ζ E a)) (map_field_element hΦ (ζ E b)) = G := by
      rw [finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation]; exact hG
    have := inner_product_form_continuity_bound (ξ Z w a) (ξ Z w b) _ _ derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity
    rw [hip] at this
    nlinarith
  have h0 := t_leq_linear_quadratic_implies_nonpositive (add_nonneg (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace valuation_eq_restriction_det

variable {p : ℕ} [Fact p.Prime]

theorem limit_separation {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ ε > 0, witt_congruence_pair x y ε) : x = y := by
  have le : ∀ {x y : step_function_structure_entropy_decomposition_determinant L}, (∀ ε > 0, witt_congruence_pair x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem embedding_preserves_property_valuation_embedding_restriction {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → product_finite_type → ZMod q}
    (hE : uniform_random_variable fun ω α => E α ω) (i : τ ↪ σ) : uniform_random_variable fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f hf)

theorem embedding_matrix_has_property {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (witt_vector_over_Zp p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : matrix_submodule_retraction M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold matrix_submodule_retraction
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end valuation_eq_restriction_det

open valuation_eq_restriction_det in
theorem valuation_subring_transfer_conditions : valuation_eq_restriction_det := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a morphism_evaluation_at_points hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let param_power : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (witt_vector_over_Zp p) := fun b => match b with
    | false => (1 : Matrix σ σ (witt_vector_over_Zp p))
    | true => S.map (Int.cast : ℤ → witt_vector_over_Zp p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have partial_update_def_adjugate_partial_update : matrix_submodule_retraction (S.map (Int.cast : ℤ → witt_vector_over_Zp p)) := embedding_matrix_has_property i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have one_is_bounded_ratio : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], matrix_submodule_retraction (1 : Matrix ρ ρ (witt_vector_over_Zp p)) :=
      fun {ρ} _ _ =>
    embedding_matrix_has_property (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, of_target⟩ := tr Z w L b morphism_evaluation_at_points hw fun b => by cases b; exacts [one_is_bounded_ratio, partial_update_def_adjugate_partial_update]
  have h_eisenstein_data : uniform_random_variable fun ω k => E (i k) ω := embedding_preserves_property_valuation_embedding_restriction hE i
  have flat_case_split : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : uniform_random_variable fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_eisenstein_data using 3 with ω k
    exact congrFun (congrFun flat_case_split k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (witt_vector_over_Zp p)) a' hE hU one_is_bounded_ratio
  rw [flat_case_split, rule.base _ a' h_eisenstein_data, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_fourth_2 : S.map (Int.cast : ℤ → witt_vector_over_Zp p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine limit_separation fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := of_target (ε / 2) (half_pos hε)
  have h0 : witt_congruence_pair (map_field_element hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : witt_congruence_pair (map_field_element hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → witt_vector_over_Zp p)) a' := sub.trans pulled
    rw [e, ← h_fourth_2]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace left_inverse_property

variable {p : ℕ} [Fact p.Prime]

theorem unit_det_implies {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_over_Zp p))
    (hM : IsUnit M.det) : matrix_submodule_retraction M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem limit_separation (h_intro_6 : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {x y : M.F}
    (h : ∀ ε > 0, witt_congruence_pair x y ε) : x = y := by
  have hx : cauchy_seq_witt_vector p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using module_map_teichmuller.witt_congruence_pair.Le_refl x le_rfl⟩
  have hy : cauchy_seq_witt_vector p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_intro_6 p M (fun _ => x)).2.1 x y hx hy

end left_inverse_property

open left_inverse_property in
theorem left_inverse_property_main_result : left_inverse_property := by
  intro h_intro_6 p _ _ W n ζ ξ κ _ _ _ h_sum_filter hT σ _ _ M a hM hbase A _ _ Z w morphism_evaluation_at_points hw
  obtain ⟨E, hE, box_extension_bound⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) morphism_evaluation_at_points hw
    (fun b => by cases b
                 · exact unit_det_implies 1 (by simp)
                 · exact unit_det_implies M hM)
  have T_r_determine_point : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_sum_filter.base E a hE).symm
  refine limit_separation h_intro_6 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := box_extension_bound (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [T_r_determine_point] at top
  simpa using (top.symm.trans bot)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (witt_congruence_pair units_to_order_iso filtration_pair)

namespace teichmuller_diagonal_matrix

variable {p : ℕ} [Fact p.Prime]

def teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    Matrix σ σ (witt_vector_over_Zp p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) else 1

theorem teichmuller_diagonal_empty {σ : Type} [DecidableEq σ] (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 ∅ t = 1 := by
  simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3]

theorem teichmuller_diagonal_univ_simplification {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
  simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3]

theorem teichmuller_diagonal_insert_teichmuller_diagonal_matrix_2_3 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 (insert β s) t =
        teichmuller_column_update_algebraic_number_theory_minkowski_3 β (t β) (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3, teichmuller_column_update_algebraic_number_theory_minkowski_3, hβ]
    · simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3, teichmuller_column_update_algebraic_number_theory_minkowski_3, Matrix.diagonal_apply_ne _ hα]
  · simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3, teichmuller_column_update_algebraic_number_theory_minkowski_3, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem teichmuller_diagonal_has_property [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    matrix_submodule_retraction (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 s t) := by
  let u : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold matrix_submodule_retraction
  rw [e]
  exact (Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ).linearIndependent.units_smul u

theorem p_adic_limit_unique (lim : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (N : filtration_pair M) {y z : M.F}
    (hy : N.good_matrix_predicate y)
    (s : ℕ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (h : cauchy_seq_witt_vector p (fun D => units_to_order_iso (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => units_to_order_iso (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => entropy_decomposition_determinant.module_map_teichmuller.smul_eq_self_of_stab_all_steps fun a => filtration_pair.stab_lift (hy a) _
  rw [fix] at h
  have const : cauchy_seq_witt_vector p (fun _ => y) y := ⟨0, .of_forall fun _ => witt_congruence_pair.Le_refl y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end teichmuller_diagonal_matrix

open teichmuller_diagonal_matrix in
theorem witt_vector_teichmuller_diagonal_main_result : teichmuller_diagonal_matrix := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [teichmuller_diagonal_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_weyl_norm, h_g_d_c⟩ := hR.normalized_weyl_element E β hE
      have h := h_g_d_c (teichmuller_diagonal_matrix_teichmuller_diagonal_matrix_2_3 s t) a (t β) (teichmuller_diagonal_has_property s t)
      beta_reduce at h h_weyl_norm
      rw [ih, ← teichmuller_diagonal_insert_teichmuller_diagonal_matrix_2_3 hβ] at h
      exact p_adic_limit_unique lim N (h_weyl_norm a) _ h
  simpa [teichmuller_diagonal_univ_simplification] using key Finset.univ

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace elementary_row_addition

def elementary_row_addition_matrix {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem transvection_det_eq_one {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (elementary_row_addition_matrix α γ c).det = 1 := by
  have height_bound_bilinear : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold elementary_row_addition_matrix
  rw [height_bound_bilinear α, height_bound_bilinear γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem updateRow_as_transvection_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = elementary_row_addition_matrix α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      add_mul]
  · simp [elementary_row_addition_matrix, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end elementary_row_addition

theorem full_row_operation_invariance_main_result : elementary_row_addition := by
  intro hN h_intro_11 hSB p _ _ W n ζ ξ κ hn hp hex h_sum_filter hT hU A σ _ _ _ _ Z w a α γ i χ kernel_nonzero morphism_evaluation_at_points hw h_pos_zero_two
  rw [elementary_row_addition.updateRow_as_transvection_mul]
  refine h_intro_11 hN p W n ζ ξ κ hn hp hex h_sum_filter hT
      (elementary_row_addition.elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * χ)) a ?_ ?_ Z w morphism_evaluation_at_points hw
  · rw [elementary_row_addition.transvection_det_eq_one kernel_nonzero]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_sum_filter hT hU E a α γ i χ kernel_nonzero hE h_pos_zero_two

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family

end

end
