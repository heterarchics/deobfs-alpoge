import Proofs.theta_function_products

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : covering_data_structure_matrix_quadratic_forms g q m C Γ} {Y' : covering_data_structure_matrix_quadratic_forms g q m' C' Γ}
  {S : Set (C × C')} {G : Fin m' → MvPolynomial (Fin m) ℂ}

private theorem eval_aeval_commute_matrix_quadratic_forms {ι κ : Type} (x : κ → ℂ) (H : ι →
    MvPolynomial κ ℂ) (Q : MvPolynomial ι ℂ) :
    eval x (aeval H Q) = eval (fun i => eval x (H i)) Q := by
  induction Q using MvPolynomial.induction_on <;> simp_all

private theorem differentiable_eval_mvpolynomial {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι →
    ℂ} (h : Differentiable ℂ f)
    (Q : MvPolynomial ι ℂ) : Differentiable ℂ fun z => eval (f z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' a b => simpa only [map_add] using a.fun_add b
  | mul_X p i a => simpa only [map_mul, eval_X] using a.fun_mul (differentiable_pi.1 h i)

private theorem covering_data_structure_matrix_quadratic_forms.good_set_structure_dense_set_cover_map.eval_zero_of_aeval_zero (h : Y.good_set_structure_dense_set_cover_map Y' d S) {r : ℕ}
    (hr : r ≤ degree_bound_formula_matrix_quadratic_forms_3 g q d)
    {Q : MvPolynomial (Fin m) ℂ} (hQ : Q.IsHomogeneous r)
    (z : ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → eval (Y.psi_eval_dense_set_cover_map a) Q = 0)
      (a : phase_space_pair (Fin g)) :
    eval (Y.psi_eval_dense_set_cover_map a) Q = 0 := by
  refine h.dense r hr Q hQ (fun a ⟨p, hp, e⟩ => ?_) a
  obtain ⟨a', e'⟩ := Y'.cover.surjective p.2
  exact z a a' (by rwa [← e, e'])

private theorem covering_data_structure_matrix_quadratic_forms.good_set_structure_dense_set_cover_map.proportional_evaluation_exists (h : Y.good_set_structure_dense_set_cover_map Y' d S) (hG : Y.homogeneous_polynomial_relation Y' d S G)
    (a : phase_space_pair (Fin g)) :
    ∃ a', ∃ c : ℂ, (fun i => eval (Y.psi_eval_dense_set_cover_map a) (G i)) = c • Y'.psi_eval_dense_set_cover_map a' := by
  by_contra! k
  obtain ⟨f, Λ, M⟩ := Y'.span_implies_invariant.existence_of_independence_data
  obtain ⟨P, hP⟩ := Y'.cover.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨Q, Q₁, Q₂, Q₃⟩ := M.zmodq_module_extension Y'.span_implies_invariant (y := fun i => eval (Y.psi_eval_dense_set_cover_map a) (G i))
    (fun e => k 0 0 (e.trans (zero_smul _ _).symm)) fun z c e => by
      obtain ⟨a', rfl⟩ := P.surjective z
      obtain ⟨u, -, hu⟩ := M.value a'
      rw [hP, hu, smul_smul] at e
      exact k a' _ e
  refine Q₃ ((eval_aeval_commute_matrix_quadratic_forms _ G Q).symm.trans (h.eval_zero_of_aeval_zero ?_ (Q₁.aeval G hG.1) (fun b b' hb =>
    ?_) a))
  · rw [degree_bound_formula_matrix_quadratic_forms_3, mul_comm d]
    omega
  · obtain ⟨c, hc⟩ := hG.2.2 b b' hb
    rw [eval_aeval_commute_matrix_quadratic_forms, funext hc, homogeneous_eval_scaling_matrix_quadratic_forms_3 Q₁]
    exact mul_eq_zero_of_right _ (Q₂ _)

private theorem covering_data_structure_matrix_quadratic_forms.coordinate_polynomials_exist (Y : covering_data_structure_matrix_quadratic_forms g q m C Γ) :
    ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    (∀ i, (D i).IsHomogeneous 4) ∧ ∀ a i,
      eval (Y.psi_eval_dense_set_cover_map a) (D i) = Y.psi_eval_dense_set_cover_map (2 • a) i := by
  obtain ⟨D, hD⟩ := Y.span_implies_invariant.coordinate_polynomials_exist
  exact ⟨D, fun i => (hD i).1, fun a i => ((hD i).2 _).symm.trans (congrArg _ (smul_comm _ _ _))⟩

private theorem covering_data_structure_matrix_quadratic_forms.good_set_structure_dense_set_cover_map.coordinate_polynomials_exist (h : Y.good_set_structure_dense_set_cover_map Y' d S) (hG : Y.homogeneous_polynomial_relation Y' d S G)
    {a a' : phase_space_pair (Fin g)}
    {c : ℂ} (c₀ : c ≠ 0) (e : ∀ i, eval (Y.psi_eval_dense_set_cover_map a) (G i) = c * Y'.psi_eval_dense_set_cover_map a' i) :
    ∃ c' : ℂ, ∀ i, eval (Y.psi_eval_dense_set_cover_map (2 • a)) (G i) = c' * Y'.psi_eval_dense_set_cover_map (2 • a') i := by
  obtain ⟨D, D₁, D₂⟩ := Y.coordinate_polynomials_exist
  obtain ⟨D', D₃, D₄⟩ := Y'.coordinate_polynomials_exist
  have v : ∀ {b b'} {u : ℂ}, (∀ i, eval (Y.psi_eval_dense_set_cover_map b) (G i) = u * Y'.psi_eval_dense_set_cover_map b' i) → ∀ i j,
      eval (Y.psi_eval_dense_set_cover_map b) (aeval D (G i) * aeval G (D' j)) =
        eval (Y.psi_eval_dense_set_cover_map (2 • b)) (G i) * (u ^ 4 * Y'.psi_eval_dense_set_cover_map (2 • b') j) := fun hb i j => by
    rw [map_mul, eval_aeval_commute_matrix_quadratic_forms, eval_aeval_commute_matrix_quadratic_forms, funext (D₂ _), funext hb, homogeneous_eval_scaling_matrix_quadratic_forms_3 (D₃ j),
      D₄]
  have w : ∀ i j, (aeval D (G i) * aeval G (D' j)).IsHomogeneous (4 * d + d * 4) := fun i j =>
    ((hG.1 i).aeval D D₁).mul ((D₃ j).aeval G hG.1)
  refine (proportional_iff_cross_product_zero (covering_data_structure_matrix_quadratic_forms.coordinate_nonzero _)).2 fun i j => ?_
  have := h.eval_zero_of_aeval_zero (by rw [degree_bound_formula_matrix_quadratic_forms_3]; omega) ((w i j).sub (w j i)) (fun b b' hb => by
    obtain ⟨u, hu⟩ := hG.2.2 b b' hb
    obtain ⟨u', hu'⟩ :=
      hG.2.2 (2 • b) (2 • b') (by simpa only [map_nsmul, Prod.smul_mk] using h.double _ hb)
    rw [map_sub, v hu, v hu, hu', hu']
    ring) a
  rw [map_sub, v e, v e] at this
  exact mul_left_cancel₀ (pow_ne_zero 4 c₀) (by linear_combination this)

private theorem covering_data_structure_matrix_quadratic_forms.good_set_structure_dense_set_cover_map.ring_hom_factorization_derivation_valuation_restriction_tools_dup (h : Y.good_set_structure_dense_set_cover_map Y' d S) (hG : Y.homogeneous_polynomial_relation Y' d S G) :
    ∃ U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
      shifted_momentum Y'.cover.Ω (U a) = T *ᵥ shifted_momentum Y.cover.Ω a) ∧
      ∀ a, ∃ c : ℂ, ∀ i, eval (Y.psi_eval_dense_set_cover_map a) (G i) = c * Y'.psi_eval_dense_set_cover_map (U a) i := by
  obtain ⟨f, Λ, M⟩ := Y.span_implies_invariant.existence_of_independence_data
  obtain ⟨f', Λ', M'⟩ := Y'.span_implies_invariant.existence_of_independence_data
  obtain ⟨P, hP⟩ := Y.cover.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨P', hP'⟩ := Y'.cover.symmetric_implies.hermitian_positive_definite_diagonalization
  choose u u₀ hu using M.value
  choose u' h_u_prime hu' using M'.value
  rw [← hP] at hu
  rw [← hP'] at hu'
  have e : ∀ a i, eval (f (P a)) (G i) = u a ^ d * eval (Y.psi_eval_dense_set_cover_map a) (G i) := fun a i => by
    rw [hu]
    exact homogeneous_eval_scaling_matrix_quadratic_forms_3 (hG.1 i) _ _
  have up : ∀ {a a'} {c : ℂ}, (∀ i, eval (Y.psi_eval_dense_set_cover_map a) (G i) = c * Y'.psi_eval_dense_set_cover_map a' i) →
      (fun i => eval (f (P a)) (G i)) = (u a ^ d * c / u' a') • f' (P' a') :=
        fun {a a' c} k => funext fun i => by
    rw [e, k, hu', smul_smul, div_mul_cancel₀ _ (h_u_prime a'), ← mul_assoc]
    rfl
  have down : ∀ {a a'} {c : ℂ}, (fun i => eval (f (P a)) (G i)) = c • f' (P' a') →
      ∀ i, eval (Y.psi_eval_dense_set_cover_map a) (G i) = c * u' a' / u a ^ d * Y'.psi_eval_dense_set_cover_map a' i :=
        fun {a a' c} k i => by
    have := congrFun k i
    rw [e, hu', smul_smul] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (u₀ a)), mul_comm]
    exact this
  obtain ⟨T, hT⟩ := M'.embeds.proportional_differentiable_implies_linear_factorization (Φ := fun z i => eval (f z) (G i))
    (differentiable_pi.2 fun i => differentiable_eval_mvpolynomial M.embeds.differentiable _)
    (fun z => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', c, k⟩ := h.proportional_evaluation_exists hG a
      exact ⟨_, _, up (congrFun k)⟩)
    (fun z => by
      obtain ⟨i, hi⟩ := hG.2.1
      have := e 0 i
      rw [map_zero P] at this
      exact mul_ne_zero (pow_ne_zero _ (u₀ 0)) hi (this.symm.trans (congrFun z i)))
    (by
      obtain ⟨c, k⟩ := hG.2.2 0 0 (by rw [map_zero, map_zero]; exact h.zero)
      exact ⟨_, by simpa only [map_zero] using up k⟩)
    fun z w c c₀ k => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', rfl⟩ := P'.surjective w
      obtain ⟨c', k'⟩ :=
        h.coordinate_polynomials_exist hG (div_ne_zero (mul_ne_zero c₀ (h_u_prime a')) (pow_ne_zero _ (u₀ a))) (down k)
      exact ⟨_, by simpa only [map_nsmul] using up k'⟩
  refine ⟨P'.symm.toLinearMap ∘ₗ T.restrictScalars ℝ ∘ₗ P.toLinearMap, ⟨LinearMap.toMatrix' T,
    fun a => ?_⟩, fun a => ?_⟩
  · rw [← hP, ← hP', LinearMap.toMatrix'_mulVec]
    exact P'.apply_symm_apply _
  · obtain ⟨c, k⟩ := hT (P a)
    exact ⟨_, down (k.trans (congrArg (fun w => c • f' w) (P'.apply_symm_apply _).symm))⟩

theorem covering_data_structure_matrix_quadratic_forms.good_set_structure_dense_set_cover_map.lattice_isomorphism_from_equivalence (h : Y.good_set_structure_dense_set_cover_map Y' d S) (hG : Y.homogeneous_polynomial_relation Y' d S G) :
    ∃ U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
      shifted_momentum Y'.cover.Ω (U a) = T *ᵥ shifted_momentum Y.cover.Ω a) ∧
      (∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0) ∧ Y.homogeneous_polynomial_relation Y' d (Y.unit_graph_submodule Y' U) G := by
  obtain ⟨U, hU, k⟩ := h.ring_hom_factorization_derivation_valuation_restriction_tools_dup hG
  have ker : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0 := fun a ha => by
    obtain ⟨c, hc⟩ := covering_data_structure_matrix_quadratic_forms.cover_map_equality_characterization.1 (ha.trans (map_zero _).symm)
    have c₀ : c ≠ 0 := fun z => Y.coordinate_nonzero a (funext fun i => by simp [hc, z])
    have e : ∀ i, eval (Y.psi_eval_dense_set_cover_map a) (G i) = c ^ d * eval (Y.psi_eval_dense_set_cover_map 0) (G i) := fun i => by
      rw [funext hc, homogeneous_eval_scaling_matrix_quadratic_forms_3 (hG.1 i)]
    obtain ⟨u, hu⟩ := k a
    obtain ⟨w, hw⟩ := k 0
    obtain ⟨j, hj⟩ := hG.2.1
    have u₀ : u ≠ 0 := fun z => mul_ne_zero (pow_ne_zero d c₀) hj (by rw [← e, hu, z, zero_mul])
    refine (covering_data_structure_matrix_quadratic_forms.cover_map_equality_characterization.2 ⟨c ^ d * w / u, fun i => ?_⟩).trans (map_zero _)
    rw [div_mul_eq_mul_div, eq_div_iff u₀, mul_comm, ← hu, e, hw, map_zero U, mul_assoc]
  refine ⟨U, hU, ker, hG.1, hG.2.1, fun a a' ⟨b, hb⟩ => ?_⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj hb
  have := ker (a - b) (by rw [map_sub, e, sub_self])
  rw [map_sub, map_sub, sub_eq_zero, e'] at this
  obtain ⟨c, hc⟩ := covering_data_structure_matrix_quadratic_forms.cover_map_equality_characterization.1 this
  obtain ⟨u, hu⟩ := k a
  exact ⟨u * c, fun i => by rw [hu, hc, mul_assoc]⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : covering_data_structure_matrix_quadratic_forms g q m C Γ} {Y' : covering_data_structure_matrix_quadratic_forms g q m' C' Γ}
  {S : Set (C × C')}

private theorem nonvanishing_near_origin {Q : MvPolynomial (Fin m) ℂ} (h : eval (Y.psi_eval_dense_set_cover_map 0) Q ≠ 0) :
    ∀ᶠ a in 𝓝 0, eval (Y.psi_eval_dense_set_cover_map a) Q ≠ 0 := by
  have c : Continuous Y.psi_eval_dense_set_cover_map := continuous_pi fun i =>
    (oscillatory_integrand_class.gaussian_integral_continuous (Y.span_implies_invariant.isTheta i).1).comp (continuous_const_smul 16)
  exact ((MvPolynomial.continuous_eval Q).comp c).continuousAt.eventually_ne h

private theorem scalar_nonzero_from_nonzero_value {ι : Type} {x y : ι → ℂ} {c : ℂ} (h : ∀ i,
    x i = c * y i) {i} (k : x i ≠ 0) :
    c ≠ 0 := by
  rintro rfl
  exact k (by rw [h, zero_mul])

private theorem action_scales_evaluation_by_nonzero_scalar {σ : Γ} {a b : phase_space_pair (Fin g)}
    (k : Y.action σ (Y.cover.map a) = Y.cover.map b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d →
      σ.1 (eval (Y.psi_eval_dense_set_cover_map a) Q) = c * eval (Y.psi_eval_dense_set_cover_map b) (map (σ.1 : ℂ →+* ℂ) Q) := by
  obtain ⟨c, hc⟩ := covering_data_structure_matrix_quadratic_forms.action_cover_map_characterization.1 k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (covering_data_structure_matrix_quadratic_forms.coordinate_nonzero (Y := Y) a)
  refine ⟨c ^ d, pow_ne_zero _ (scalar_nonzero_from_nonzero_value hc (i := i) ((map_ne_zero σ.1).2 hi)), fun Q hQ =>
    ?_⟩
  rw [← homogeneous_eval_scaling_matrix_quadratic_forms_3 (hQ.map _), ← funext hc]
  exact map_eval (σ.1 : ℂ →+* ℂ) (Y.psi_eval_dense_set_cover_map a) Q

private theorem ring_map_preserves_structural_relation (h : Y.good_set_structure_dense_set_cover_map Y' d S) {G} (hG : Y.homogeneous_polynomial_relation Y' d S G) (σ : Γ) :
    Y.homogeneous_polynomial_relation Y' d S fun i => map (σ.1 : ℂ →+* ℂ) (G i) := by
  refine ⟨fun i => (hG.1 i).map _, ?_, fun a a' ha => ?_⟩
  · obtain ⟨i, hi⟩ := hG.2.1
    obtain ⟨c, -, hc⟩ := action_scales_evaluation_by_nonzero_scalar (Y := Y) (d := d) (σ := σ) (a := 0) (b := 0) (by simp)
    refine ⟨i, fun k => hi ?_⟩
    rw [← map_eq_zero σ.1, hc _ (hG.1 i), k, mul_zero]
  · have hs := h.upper_range_set_is_closed σ⁻¹ _ ha
    obtain ⟨b, hb⟩ := Y.cover.surjective (Y.action σ⁻¹ (Y.cover.map a))
    obtain ⟨b', hb'⟩ := Y'.cover.surjective (Y'.action σ⁻¹ (Y'.cover.map a'))
    rw [← hb, ← hb'] at hs
    obtain ⟨c, hc⟩ := hG.2.2 b b' hs
    obtain ⟨c₁, h₀, h₁⟩ := action_scales_evaluation_by_nonzero_scalar (Y := Y) (d := d) (σ := σ) (a := b) (b := a)
      (by rw [hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    obtain ⟨c₂, h₂⟩ := (covering_data_structure_matrix_quadratic_forms.action_cover_map_characterization (Y := Y') (σ := σ) (a := b') (b := a')).1
      (by rw [hb', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply])
    refine ⟨c₁⁻¹ * (σ.1 c * c₂), fun i => ?_⟩
    rw [mul_assoc, mul_assoc, ← h₂, ← map_mul, ← hc, h₁ _ (hG.1 i), inv_mul_cancel_left₀ h₀]

private theorem cross_product_symmetry_of_evaluations (h : Y.good_set_structure_dense_set_cover_map Y' d S) {G H} (hG : Y.homogeneous_polynomial_relation Y' d S G)
    (hH : Y.homogeneous_polynomial_relation Y' d S H) (a i j) :
    eval (Y.psi_eval_dense_set_cover_map a) (G i) * eval (Y.psi_eval_dense_set_cover_map a) (H j) =
      eval (Y.psi_eval_dense_set_cover_map a) (G j) * eval (Y.psi_eval_dense_set_cover_map a) (H i) := by
  have := h.dense (d + d) (by unfold degree_bound_formula_matrix_quadratic_forms_3; omega) (G i * H j - G j * H i)
    (((hG.1 i).mul (hH.1 j)).sub ((hG.1 j).mul (hH.1 i))) (fun b ⟨p, hp, e⟩ => ?_) a
  · simpa only [map_sub, map_mul, sub_eq_zero] using this
  · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
    have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
    obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
    obtain ⟨c', hc'⟩ := hH.2.2 b b' hp'
    simp only [map_sub, map_mul, hc, hc']
    ring

private theorem cover_map_eq_of_compatible_maps (h : Y.good_set_structure_dense_set_cover_map Y' d S) {G H}
    {U W : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)}
    (hG : Y.homogeneous_polynomial_relation Y' d S G) (hH : Y.homogeneous_polynomial_relation Y' d S H) (ideal_restriction : Y.homogeneous_polynomial_relation Y' d (Y.unit_graph_submodule Y' U) G)
    (scaled_k_pow8 : Y.homogeneous_polynomial_relation Y' d (Y.unit_graph_submodule Y' W) H) (a) : Y'.cover.map (U a) = Y'.cover.map (W a) := by
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  refine DFunLike.congr_fun (addHom_eq_of_eventually_eq
    (u := Y'.cover.map.comp U.toAddMonoidHom)
    (v := Y'.cover.map.comp W.toAddMonoidHom) ?_) a
  filter_upwards [nonvanishing_near_origin hi, nonvanishing_near_origin hj] with b hb hb'
  change Y'.cover.map (U b) = Y'.cover.map (W b)
  obtain ⟨c, hc⟩ := ideal_restriction.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := scaled_k_pow8.2.2 b (W b) ⟨b, rfl⟩
  refine covering_data_structure_matrix_quadratic_forms.cover_map_equality_characterization.2 ((proportional_iff_cross_product_zero (covering_data_structure_matrix_quadratic_forms.coordinate_nonzero _)).2 fun r
    s => ?_)
  have := cross_product_symmetry_of_evaluations h hG hH b r s
  rw [hc, hc, hc', hc'] at this
  apply mul_left_cancel₀ (mul_ne_zero (scalar_nonzero_from_nonzero_value hc hb) (scalar_nonzero_from_nonzero_value hc' hb'))
  linear_combination this

theorem covering_data_structure_matrix_quadratic_forms.good_set_structure_dense_set_cover_map.existence_of_linear_map_and_family (h : Y.good_set_structure_dense_set_cover_map Y' d S) :
    ∃ U G, Y.linear_map_compatibility_structure Y' U ∧ Y.homogeneous_polynomial_relation Y' d S G ∧ Y.homogeneous_polynomial_relation Y' d (Y.unit_graph_submodule Y' U) G := by
  obtain ⟨G, hG⟩ := h.decomposition_mono
  obtain ⟨U, lin, ker, hU⟩ := h.lattice_isomorphism_from_equivalence hG
  refine ⟨U, G, ⟨lin, ker, fun σ n a a' _ _ k => ?_⟩, hG, hU⟩
  obtain ⟨W, -, -, hW⟩ := h.lattice_isomorphism_from_equivalence (ring_map_preserves_structural_relation h hG σ)
  have e := cover_map_eq_of_compatible_maps h hG (ring_map_preserves_structural_relation h hG σ) hU hW
  let Φ : C →+ C' := Y.cover.map.liftOfSurjective Y.cover.surjective
    ⟨Y'.cover.map.comp U.toAddMonoidHom, fun x hx => ker x hx⟩
  have hΦ : ∀ x, Φ (Y.cover.map x) = Y'.cover.map (U x) := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  obtain ⟨i, hi⟩ := hG.2.1
  rw [← hΦ a', ← k]
  refine DFunLike.congr_fun (addHom_eq_of_eventually_eq
    (u := (Y'.action σ).toAddMonoidHom.comp (Y'.cover.map.comp U.toAddMonoidHom))
    (v := Φ.comp ((Y.action σ).toAddMonoidHom.comp Y.cover.map)) ?_) a
  filter_upwards [nonvanishing_near_origin hi] with b hb
  obtain ⟨b', hb'⟩ := Y.cover.surjective (Y.action σ (Y.cover.map b))
  change Y'.action σ (Y'.cover.map (U b)) = Φ (Y.action σ (Y.cover.map b))
  rw [← hb', hΦ, e b']
  obtain ⟨c, hc⟩ := hU.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hW.2.2 b' (W b') ⟨b', rfl⟩
  obtain ⟨c₁, -, h₁⟩ := action_scales_evaluation_by_nonzero_scalar (d := d) hb'.symm
  have c₀ : σ.1 c ≠ 0 := (map_ne_zero σ.1).2 (scalar_nonzero_from_nonzero_value hc hb)
  refine covering_data_structure_matrix_quadratic_forms.action_cover_map_characterization.2 ⟨(σ.1 c)⁻¹ * (c₁ * c'), fun j => ?_⟩
  rw [mul_assoc, mul_assoc, ← hc', ← h₁ _ (hG.1 j), hc, map_mul, inv_mul_cancel_left₀ c₀]

private theorem linear_map_zero_of_cover_map_zero {W : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} (h : ∀ a,
    Y.cover.map (W a) = 0) :
    W = 0 := by
  have key : ∀ x : ℝ, (∀ t : ℝ, ∃ z : ℤ, t * x = z) → x = 0 := by
    intro x hx
    by_contra x₀
    obtain ⟨z, hz⟩ := hx (2 * x)⁻¹
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℝ) = 1 := by rw [← hz]; field_simp
      exact_mod_cast this
    omega
  refine LinearMap.ext fun a => Prod.ext (funext fun i => key _ fun t => ?_) (funext fun i =>
    key _ fun t => ?_)
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.1 i, by simpa [cast_integer_to_real_pair] using congrArg (fun v => v.1 i) hl⟩
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.2 i, by simpa [cast_integer_to_real_pair] using congrArg (fun v => v.2 i) hl⟩

private theorem composition_is_identity_matrix_quadratic_forms_3 (h : Y.good_set_structure_dense_set_cover_map Y' d S) {G H} {U W : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair
    (Fin g)}
    (hG : Y.homogeneous_polynomial_relation Y' d S G) (hH : Y'.homogeneous_polynomial_relation Y d (Prod.swap ⁻¹' S) H)
      (ideal_restriction : Y.homogeneous_polynomial_relation Y' d (Y.unit_graph_submodule Y' U) G)
    (scaled_k_pow8 : Y'.homogeneous_polynomial_relation Y d (Y'.unit_graph_submodule Y W) H) : W ∘ₗ U = LinearMap.id := by
  have ev : ∀ (x : Fin m → ℂ) i, eval x (aeval G (H i)) = eval (fun j => eval x (G j)) (H i) :=
    fun x i => by
    rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact aeval_bind₁ ..
  have minor : ∀ a i j, eval (Y.psi_eval_dense_set_cover_map a) (aeval G (H i)) * Y.psi_eval_dense_set_cover_map a j =
      eval (Y.psi_eval_dense_set_cover_map a) (aeval G (H j)) * Y.psi_eval_dense_set_cover_map a i := fun a i j => by
    have := h.dense (d * d + 1) (by
      unfold degree_bound_formula_matrix_quadratic_forms_3; omega) (aeval G (H i) * X j - aeval G (H j) * X i)
      ((((hH.1 i).aeval G hG.1).mul (isHomogeneous_X _ j)).sub (((hH.1 j).aeval G hG.1).mul
        (isHomogeneous_X _ i)))
      (fun b ⟨p, hp, e⟩ => ?_) a
    · simpa only [map_sub, map_mul, sub_eq_zero, eval_X] using this
    · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
      have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
      obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
      obtain ⟨c', hc'⟩ := hH.2.2 b' b hp'
      simp only [map_sub, map_mul, eval_X, ev, hc, homogeneous_eval_scaling_matrix_quadratic_forms_3 (hH.1 _), hc']
      ring
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  have h₀ : eval (Y.psi_eval_dense_set_cover_map 0) (aeval G (H j)) ≠ 0 := by
    obtain ⟨c, hc⟩ := ideal_restriction.2.2 0 (U 0) ⟨0, rfl⟩
    simp only [ev, hc, homogeneous_eval_scaling_matrix_quadratic_forms_3 (hH.1 _), map_zero]
    exact mul_ne_zero (pow_ne_zero _ (scalar_nonzero_from_nonzero_value hc hi)) hj
  have e : Y.cover.map.comp (W ∘ₗ U).toAddMonoidHom = Y.cover.map := by
    refine addHom_eq_of_eventually_eq ?_
    filter_upwards [nonvanishing_near_origin h₀] with b hb
    obtain ⟨c, hc⟩ := ideal_restriction.2.2 b (U b) ⟨b, rfl⟩
    obtain ⟨c', hc'⟩ := scaled_k_pow8.2.2 (U b) (W (U b)) ⟨U b, rfl⟩
    have boolean_component_weight : ∀ r, eval (Y.psi_eval_dense_set_cover_map b) (aeval G (H r)) = c ^ d * c' * Y.psi_eval_dense_set_cover_map
      (W (U b)) r := fun r => by
      simp only [ev, hc, homogeneous_eval_scaling_matrix_quadratic_forms_3 (hH.1 _), hc', mul_assoc]
    refine covering_data_structure_matrix_quadratic_forms.cover_map_equality_characterization.2 ((proportional_iff_cross_product_zero (covering_data_structure_matrix_quadratic_forms.coordinate_nonzero _)).2 fun r
      s => ?_)
    have := minor b r s
    rw [boolean_component_weight, boolean_component_weight, mul_assoc, mul_assoc _ _ (Y.psi_eval_dense_set_cover_map b r)] at this
    exact mul_left_cancel₀ (scalar_nonzero_from_nonzero_value boolean_component_weight hb) this
  rw [← sub_eq_zero]
  refine linear_map_zero_of_cover_map_zero (Y := Y) fun a => ?_
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun e a

theorem covering_data_structure_matrix_quadratic_forms.good_set_structure_dense_set_cover_map.lift_equiv_from_images (h : Y.good_set_structure_dense_set_cover_map Y' d S) (h' : Y'.good_set_structure_dense_set_cover_map Y d
    (Prod.swap ⁻¹' S)) :
    ∃ U : phase_space_pair (Fin g) ≃ₗ[ℝ] phase_space_pair (Fin g), Y.linear_map_compatibility_structure Y' U ∧ Y'.linear_map_compatibility_structure Y U.symm := by
  obtain ⟨U, G, hU, hG, ideal_restriction⟩ := h.existence_of_linear_map_and_family
  obtain ⟨W, H, hW, hH, scaled_k_pow8⟩ := h'.existence_of_linear_map_and_family
  exact ⟨LinearEquiv.ofLinearMap U W (composition_is_identity_matrix_quadratic_forms_3 h' hH hG scaled_k_pow8 ideal_restriction) (composition_is_identity_matrix_quadratic_forms_3 h hG hH ideal_restriction scaled_k_pow8), hU, hW⟩

end matrix_quadratic_forms

end
