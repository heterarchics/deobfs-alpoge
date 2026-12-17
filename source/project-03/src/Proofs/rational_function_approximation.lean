import Proofs.empty_module_placeholder_4
import Proofs.modular_symbol_congruence
import Proofs.ring_aut_torsion

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T vanishing_ideal_cone_geometry lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Filter Topology bounded_height_framework.gaussian_theta_transformations AlgebraicGeometry MvPolynomial

open vanishing_ideal_cone_geometry.field_extension_with_base_equiv in
theorem eventually_in_open_set {F : Type} [Field F] {A : geometrically_integral_proper_over_spec F} {σ : F →+* ℂ} {g : ℕ} {U O : A.toOver.left.Opens}
    {t : Fin g → Γ(A.toOver.left, U)} {u : (Fin g → ℂ) →+ A.morphism_group σ} (hu : geometrically_integral_proper_over_spec.holomorphic_frame_condition t u)
    (hO : (O : Set A.toOver.left).Nonempty) (z : Fin g → ℂ) : ∃ᶠ w in 𝓝 z, ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ O} :=
    isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, period_matrix_col0, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.toOver.left) (U := ⊤)
      (x := (Additive.toMul (u x)).left (default : Spec (.of ℂ))) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.complex_analytic_subalgebra_discriminant_fiber_algebra W 0).1 x (instance_size_le_iff.2 period_matrix_col0)
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v boolean_component_weight c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, instance_size_le_iff.1 c⟩ (instance_size_le_iff.1 (hε boolean_component_weight))
    refine (basicOpen_preimage_iff_ev_ne_zero (hε boolean_component_weight) s).1 (instance_size_le_iff.2 s2) ((analytic_continuation_bounds.differentiable_implies_analytic_analytic_continuation_bounds Metric.isOpen_ball
      ((hu.complex_analytic_subalgebra_discriminant_fiber_algebra W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected parameter_y_at_least_one ?_ boolean_component_weight)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds parameter_y_at_least_one] with w a b
    exact by_contra fun e => a fun q hq => s1 ((basicOpen_preimage_iff_ev_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := alg_closed_surjectivity_vanishing_ideal_cone_geometry σ A.toOver Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surjective (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (instance_size_le_iff.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem trivial_theorem_matrix_quadratic_forms : dense_preimage_property := by
  intro F _ A σ U t u N M hM x hN W ⟨v⟩ V o ⟨z, m⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  obtain ⟨w, p, q⟩ := ((eventually_in_open_set x ⟨v.1, v.2⟩ (T z)).and_eventually ((o.preimage T.symm.continuous).mem_nhds
    (by rw [Set.mem_preimage, T.symm_apply_apply]; exact m))).exists
  rw [← T.apply_symm_apply w] at p
  exact ⟨T.symm w, q, p⟩

def rational_function_approximation_matrix_quadratic_forms_2 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField F]
      (A : geometrically_integral_proper_over_spec F) (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.morphism_group σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), symmetric_positive_definite_imag Ω →
      A.abelian_period_matrix_condition t u N Ω →
    ∀ (f : A.functionField_abelian_scheme_morphisms) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (derivation_rank_kernel_structure A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.function_field_local_representability (A.scaled_period_map u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) P / eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q

theorem schwarz_lemma_for_ring_auts (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {ι : Type} {y : ι → ℂ} {i : ι} (hi : y i ≠ 0) {x : ℂ}
    (h : ∀ τ : RingAut ℂ, (∀ a, τ (e a) = e a) → (∀ c, τ (y c / y i) = y c / y i) → τ x = x) :
    ∃ (P Q : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic) (d : ℕ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ eval₂Hom e y Q ≠ 0 ∧
      x * eval₂Hom e y Q = eval₂Hom e y P := by
  have m : x ∈ Subfield.closure (Set.range e ∪ Set.range (y · / y i)) := by
    simpa only [one_pow, pow_one, exists_const] using ring_automorphism_lifting.K.fixed_point_in_subfield 1 _ (x := x) fun τ hτ => h τ
      (fun a => hτ _ (Subfield.subset_closure (.inl ⟨a, rfl⟩))) fun c => hτ _ (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  clear h
  have const (a) : ∃ (P Q : MvPolynomial ι algebraic_closure_Q_galois_stabilizer_arithmetic) (d : ℕ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ eval₂Hom e y Q ≠ 0 ∧
      e a * eval₂Hom e y Q = eval₂Hom e y P :=
    ⟨C a, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  induction m using Subfield.closure_induction with
  | mem _ m =>
    rcases m with ⟨a, rfl⟩ | ⟨c, rfl⟩
    exacts [const a, ⟨X c, X i, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa, by simp [hi]⟩]
  | one => exact e.map_one ▸ const 1
  | add _ _ _ _ a b =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    obtain ⟨P', Q', _, p', q', n', k'⟩ := b
    exact ⟨_, _, _, (p.mul q').add (q.mul p'), q.mul q', by rw [map_mul]; exact mul_ne_zero n n', by
      simp only [map_add, map_mul, ← k, ← k']
      ring⟩
  | neg _ _ a =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    exact ⟨_, _, _, p.neg, q, n, by rw [map_neg, neg_mul, k]⟩
  | inv x _ a =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    rcases eq_or_ne x 0 with rfl | o
    exacts [by rw [_root_.inv_zero, ← e.map_zero]; simpa using const 0,
      ⟨_, _, _, q, p, k ▸ mul_ne_zero o n, by rw [← k, inv_mul_cancel_left₀ o]⟩]
  | mul _ _ _ _ a b =>
    obtain ⟨P, Q, _, p, q, n, k⟩ := a
    obtain ⟨P', Q', _, p', q', n', k'⟩ := b
    exact ⟨_, _, _, p.mul p', q.mul q', by rw [map_mul]; exact mul_ne_zero n n', by
      rw [map_mul, map_mul, mul_mul_mul_comm, k, k']⟩

theorem ring_aut_invariance_of_modular_value {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] {B : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g M : ℕ} {Ω} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 B e}
    (tr : periodicity_data_structure B Ω j) (principal : ∀ l, j (energy_vector l) = 0) (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) {b z} (hb : affine_transform Ω b = (M : ℂ)⁻¹ • z)
    {τ : RingAut ℂ} (h₁ : ∀ a, τ (e a) = e a) {i} (n₀ : theta_series_with_shift_gaussian_theta_transformations_3 M Ω z i ≠ 0)
    (h₂ : ∀ c, τ (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c / theta_series_with_shift_gaussian_theta_transformations_3 M Ω z i) = theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c / theta_series_with_shift_gaussian_theta_transformations_3 M Ω z i) :
    tau_power_action B (fun z _ => h₁ z) (j b) = j b := by
  have s := tr.sg
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨phase, k⟩ := main_congruence_result_matrix_quadratic_forms (hσ := fun z _ => h₁ z) tr principal hM z_sub_x_ne_zero
    (by simpa [hε] using h₁ (ε (1 / 8))) fun Q o =>
      ring_aut_trivial_on_gen h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  obtain ⟨b', hb'⟩ := tr.surjective_cover (tau_power_action B (fun z _ => h₁ z) (j b))
  obtain ⟨d, hd⟩ := k b b' hb'.symm
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := theta_function_proportional_to_lattice_sum (M := M) s ((M : ℝ) • b)
  have v (c) : theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c = κ * bilinear_form_evaluation_matrix_quadratic_forms c * one_point_coords M Ω b c := by
    rw [ring_automorphism_lifting.K.one_point_coords, ← theta_shift_identity_matrix_quadratic_forms_2 s, ← hκ, omega_form_smul, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
  simp only [v, s.gaussian_power_formula, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_div_mul_left _ _ infinite_place_coefficient_data,
    mul_left_comm (bilinear_form_evaluation_matrix_quadratic_forms _) (ex _), mul_div_mul_left _ _ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _), map_div₀, map_mul, phase, congrFun hd,
    mul_ne_zero_iff] at h₂ n₀
  obtain ⟨l, hl⟩ := ((module_property_of_basis_function s (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) hM).4 (affine_transform Ω b)
    (affine_transform Ω b')).1 ⟨_, funext fun c => mul_left_cancel₀ (show bilinear_form_evaluation_matrix_quadratic_forms c ≠ 0 from approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _) (by
      rw [(div_eq_iff (mul_ne_zero n₀.2.2.1 n₀.2.2.2)).1 (h₂ c).symm, div_mul_eq_mul_div, mul_div_assoc, mul_assoc,
        mul_right_comm d]
      rfl)⟩
  rw [← hb', ← add_zero (j b'), ← principal (l ∘ .inl, l ∘ .inr), ← map_add]
  refine congrArg j (P.injective ?_)
  rw [map_add, hP, matrix_column_identity_galois_lattice_torsion, show (fromCols Ω 1 *ᵥ fun j => (l j : ℂ)) = _ from hl, add_sub_cancel]

open CategoryTheory in
theorem rational_function_approximation_matrix_quadratic_forms_3 : rational_function_approximation_matrix_quadratic_forms_2 := by
  intro M hM z_sub_x_ne_zero K _ A σ Ω U t u N s ⟨x, hN, ker⟩ f V₀ o m
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨W, w, r, rfl⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have dense := trivial_theorem_matrix_quadratic_forms K A _ U t u N M hM x hN W ⟨⟨_, w⟩⟩
  let B : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : schematization_data (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : symmetric_positive_definite_imaginary Ω := s
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  let j : V (Fin A.dim) →+ low_rank_decomposition_circuit_complexity_encoding_3 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ affine_transform Ω a) := by rw [← hP]; rfl
  have principal (l) : j (energy_vector l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, matrix_column_identity_galois_lattice_torsion Ω (Sum.elim l.1 l.2)⟩)
  have tr : periodicity_data_structure B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← matrix_column_identity_galois_lattice_torsion, ← hP] at q
    exact mem_lattice_iff_exists_index.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_exists_index.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := theta_function_nonvanishing_matrix_quadratic_forms s (zero_cocycle hM)
  have diff := differentiability_of_complex_matrix_function (M := M) s
  have meet {q : (Fin A.dim → ℂ) → ℂ} (d : Differentiable ℂ q) (n : q ≠ 0) {V} (o : IsOpen V) (m : V.Nonempty) :
      IsOpen (V ∩ {z | q z ≠ 0}) ∧ (V ∩ {z | q z ≠ 0}).Nonempty :=
    ⟨o.inter (isOpen_ne_fun d.continuous continuous_const), by_contra fun k => n
      ((analytic_continuation_bounds.differentiable_implies_analytic_analytic_continuation_bounds isOpen_univ d.differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m.some_mem) fun z a => by_contra fun b => k ⟨z, a, b⟩))⟩
  have poly (Q : MvPolynomial _ algebraic_closure_Q_galois_stabilizer_arithmetic) : Differentiable ℂ fun z => eval₂Hom e (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => simpa only [map_add] using a.fun_add b
    | mul_X _ c a => simpa only [map_mul, eval₂Hom_X'] using a.fun_mul (diff c)
  obtain ⟨hD, D₀⟩ := meet (diff _) ne (o.inter ((x.gaussians_is_gaussian W r).1.preimage T.continuous)) (dense V₀ o m)
  set D := V₀ ∩ _ ∩ _
  let h (z) := ev (tree_truncation_data.additive_spec_hom_left_component (A := B) (u (T z))) W r
  have hh : ContinuousOn h D := (x.gaussians_is_gaussian W r).2.continuousOn.comp T.continuous.continuousOn fun _ k => k.1.2
  have := algebraic_closure_countable_theta_function_analytic_lattice
  have : Countable (MvPolynomial (derivation_rank_kernel_structure A.dim M) algebraic_closure_Q_galois_stabilizer_arithmetic) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨z₀, d, m⟩ := (dense_iUnion_interior_of_closed (f := fun κ : {κ : MvPolynomial _ algebraic_closure_Q_galois_stabilizer_arithmetic × MvPolynomial _ algebraic_closure_Q_galois_stabilizer_arithmetic //
      (∃ d, κ.1.IsHomogeneous d ∧ κ.2.IsHomogeneous d) ∧ (fun z => eval₂Hom e (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) κ.2) ≠ 0} =>
    {z | z ∈ D → h z * eval₂Hom e (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) κ.1.2 - eval₂Hom e (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) κ.1.1 = 0})
    (fun κ => by
      rw [← isOpen_compl_iff]
      convert ((hh.mul (poly κ.1.2).continuous.continuousOn).sub
        (poly κ.1.1).continuous.continuousOn).isOpen_inter_preimage hD (isOpen_compl_singleton (x := 0)) using 1
      exact Set.ext fun z => Classical.not_imp)
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 (by
      by_cases hz : z ∈ D
      swap
      · exact ⟨⟨(1, 1), ⟨0, isHomogeneous_one _ _, isHomogeneous_one _ _⟩, fun k => by simpa using congrFun k 0⟩,
          fun k => (hz k).elim⟩
      obtain ⟨p, q, n, a, b, c, k⟩ := schwarz_lemma_for_ring_auts e hz.2 (x := h z) fun τ h₁ h₂ => by
        obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
        rw [hP] at hb
        have k : spec_map_of_ring_hom_galois_stabilizer_spec (τ : ℂ →+* ℂ) ≫ (j b).additive_spec_hom_left_component = (j b).additive_spec_hom_left_component :=
          congrArg tree_truncation_data.additive_spec_hom_left_component (ring_aut_invariance_of_modular_value tr principal hM.ne' z_sub_x_ne_zero hb h₁ hz.2 h₂)
        rw [hj, hb] at k
        exact ((affine_scheme_evaluation.ev_naturality_x hz.1.2 (τ : ℂ →+* ℂ)).2 r).symm.trans (congrArg (ev · W r) k)
      exact ⟨⟨(p, q), ⟨n, a, b⟩, fun o => c (congrFun o z)⟩, fun _ => sub_eq_zero.2 k⟩))).inter_open_nonempty D hD D₀
  obtain ⟨⟨⟨p, q⟩, ⟨n, a, b⟩, c⟩, m⟩ := Set.mem_iUnion.1 m
  obtain ⟨hV, V₁⟩ := meet (poly q) c (hD.inter isOpen_interior) ⟨z₀, d, m⟩
  refine ⟨_, _, n, h, _, a.map e, b.map e, fun _ k => k.1.1.1.1, hV, V₁,
    ⟨W, ⟨⟨_, w⟩⟩, r, rfl, fun z k => ⟨k.1.1.1.2, rfl⟩⟩, fun z k => ?_⟩
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
  exact ⟨k.2, eq_div_of_mul_eq k.2 (sub_eq_zero.1 (interior_subset k.1.2 k.1.1))⟩

end matrix_quadratic_forms
