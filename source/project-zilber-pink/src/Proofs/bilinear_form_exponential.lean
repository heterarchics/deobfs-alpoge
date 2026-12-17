import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma add_mul_single_index_vector_analyticity (a b : ℝ) : exp_decay_factor (a + b) = exp_decay_factor a * exp_decay_factor b := by
  unfold exp_decay_factor; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma theta_zero_x : exp_decay_factor 0 = 1 := by simp [exp_decay_factor]

private lemma exponential_nat_mul (n : ℕ) (t : ℝ) : exp_decay_factor (n * t) = exp_decay_factor t ^ n := by
  unfold exp_decay_factor; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exponential_eq_one_implies_integer {t : ℝ} (h : exp_decay_factor t = 1) : ∃ n : ℤ, t = n := by
  unfold exp_decay_factor at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma bilinear_form_add_left_first (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E (x + y) z = alternating_bilinear_form_siegel_parabolic_covering E x z + alternating_bilinear_form_siegel_parabolic_covering E y z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, add_dotProduct]

private lemma bilinear_form_add_right_second (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E x (y + z) = alternating_bilinear_form_siegel_parabolic_covering E x y + alternating_bilinear_form_siegel_parabolic_covering E x z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, dotProduct_add]

private lemma bilinear_form_neg_first_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (x z : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E (-x) z = -alternating_bilinear_form_siegel_parabolic_covering E x z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering]

private lemma antisymmetry_of_J_dot_product {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E x y = -alternating_bilinear_form_siegel_parabolic_covering E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold alternating_bilinear_form_siegel_parabolic_covering
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma bilinear_form_self_zero_bilinear_form_shift_operator {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E x x = 0 := by
  have := antisymmetry_of_J_dot_product hE x x; linarith

private lemma dual_add_closed {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [bilinear_form_add_left_first, hm, hn]; push_cast; ring⟩

private lemma dual_neg_closed {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [bilinear_form_neg_first_bilinear_form_shift_operator, hm]; push_cast; ring⟩

private def twisted_gl_map (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma shift_operator_composition_rule {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (twisted_gl_map E W w).comp (twisted_gl_map E W w') = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w' w) • (twisted_gl_map E W w').comp (twisted_gl_map E W w) := by
  ext F p
  simp only [twisted_gl_map, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w p / 2) * exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w' (p + w) / 2) =
      exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w' w) * (exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w' p / 2) * exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w (p + w') / 2)) := by
    rw [← add_mul_single_index_vector_analyticity, ← add_mul_single_index_vector_analyticity, ← add_mul_single_index_vector_analyticity]
    congr 1
    rw [bilinear_form_add_right_second, bilinear_form_add_right_second, antisymmetry_of_J_dot_product hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma shift_operator_inverse {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (twisted_gl_map E W w).comp (twisted_gl_map E W (-w)) = LinearMap.id := by
  ext F p
  simp only [twisted_gl_map, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← add_mul_single_index_vector_analyticity, bilinear_form_neg_first_bilinear_form_shift_operator, bilinear_form_add_right_second, bilinear_form_self_zero_bilinear_form_shift_operator hE]
  have : alternating_bilinear_form_siegel_parabolic_covering E w p / 2 + -(alternating_bilinear_form_siegel_parabolic_covering E w p + 0) / 2 = 0 := by ring
  rw [this, theta_zero_x, one_mul]

private lemma shift_operator_intertwines_translation {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (h_symplectic_invariance : ∀ y z (f : (ι → ℝ) → ℂ), structure_morphism_data E y (structure_morphism_data E z f) = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E z y / 2) • structure_morphism_data E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    twisted_gl_map E W w (fun x : W => structure_morphism_data E y θ x) = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E y w / 2) • fun x : W => structure_morphism_data E (w + y) θ x := by
  funext p
  have h := congrFun (h_symplectic_invariance w y θ) p
  simp only [twisted_gl_map, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem valuation_subspace_containment_implication : tree_edge → functor_preserves_fn := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ not_indep_x
  have h_symplectic_invariance := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => structure_morphism_data E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, h_lin_ind_b, h_li, lin_indep_witness⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => h_lin_ind_b (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := not_indep_x (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (lin_indep_witness.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← h_li, rank_span_set lin_indep_witness]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, structure_morphism_data, alternating_bilinear_form_siegel_parabolic_covering, exp_decay_factor] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' diagonal_neg_3 h_witness_65
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, twisted_gl_map E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (twisted_gl_map E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, shift_operator_intertwines_translation h_symplectic_invariance]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, dual_add_closed hu y.2⟩, rfl⟩)
    exact hle hF
  have differentiability_of_matrix_determinant : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((twisted_gl_map E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have norm_sq_eq_4 : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact dual_neg_closed hu
    have h : ((twisted_gl_map E W u).restrict (hmaps u hu)).comp ((twisted_gl_map E W (-u)).restrict (hmaps (-u) norm_sq_eq_4))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (shift_operator_inverse hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((twisted_gl_map E W a).restrict (hmaps a diagonal_neg_3)).comp ((twisted_gl_map E W a').restrict (hmaps a' h_witness_65))
      = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w' w) • ((twisted_gl_map E W a').restrict (hmaps a' h_witness_65)).comp
        ((twisted_gl_map E W a).restrict (hmaps a diagonal_neg_3)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (shift_operator_composition_rule hE a a') F
  have house_pow_le_pow_house : exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have kernel_nonzero := mul_ne_zero (differentiability_of_matrix_determinant a diagonal_neg_3) (differentiability_of_matrix_determinant a' h_witness_65)
    refine mul_right_cancel₀ kernel_nonzero ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := exponential_eq_one_implies_integer ((exponential_nat_mul _ _).trans house_pow_le_pow_house)
  refine ⟨-n, ?_⟩
  rw [antisymmetry_of_J_dot_product hE w w', mul_neg, hn]
  push_cast
  ring

end bilinear_form_shift_operator
