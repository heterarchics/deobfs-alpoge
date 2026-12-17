module
public import Proofs.minor_divisibility_lifting
public import Proofs.diagram_isomorphism_measure

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {k : Type} [Field k] (ρ : F.extension_data_valuation_ring_integral_closure k)

structure patched_algebra_data (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] where
  [algebra : Algebra (adjoin_inverse_eval K h) T]
  algebraMap_eq : ∀ r, algebraMap (adjoin_inverse_eval K h) T (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r)
  patch : framed_variety_data F (adjoin_inverse_eval K h)
  polynomial_dual_number_geometry : base_changed_data_type F (adjoin_inverse_eval K h) T
  dual_number_component_extraction : base_change_index_type polynomial_dual_number_geometry
  good : base_change_condition_prop F (adjoin_inverse_eval K h) T
  standard : patch.canonical_base_change_spec polynomial_dual_number_geometry
  base_change_func_spec : patch.base_change_function_spec dual_number_component_extraction
  unit_valued_at_one : dual_number_component_extraction.matrix_column_space F.rank

variable {ρ}

abbrev patched_algebra_data.to_lifted_data {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : patched_algebra_data ρ h T) : auxiliary_polynomial_system_height_bound_transcendence (F.trivial_polynomial_frame ρ) T :=
  letI := P.algebra
  { poly_system_type := adjoin_inverse_eval K h
    Lift := normalized_weyl_element (adjoin_inverse_eval K h) F.coord
    Total := T ⊗[adjoin_inverse_eval K h] normalized_weyl_element (adjoin_inverse_eval K h) F.coord
    alg_ooL_K_prime := inferInstanceAs (Algebra R (adjoin_inverse_eval K h))
    polynomial_dual_number_geometry := P.polynomial_dual_number_geometry
    coord := IsScalarTower.toAlgHom k ρ.Red T
    base_eq_coord := fun r => (congrArg (fun f : adjoin_inverse_eval K h →+* T => f (algebraMap R _ r))
      P.standard.1).trans (P.algebraMap_eq r)
    smooth := P.patch.formally_smooth
    formally_smooth_2 := P.patch.formally_smooth_2
    comm_ring_polynomial_derivative_structure := P.patch.comm_ring_polynomial_derivative_structure
    dual_number_component_extraction := P.dual_number_component_extraction
    unit_valued_at_one := P.unit_valued_at_one }

def existence_of_patched_algebra : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (k : Type) [Field k] (ρ : F.extension_data_valuation_ring_integral_closure k) (i : F.Open) (E : Fin g → F.base_type_2) (h : R)
    (T : Type) [CommRing T] [Algebra ρ.Red T] (j : T →ₐ[ρ.Red] FractionRing ρ.Red),
    Function.Injective j → F.den i * F.minor E ∣ h → IsUnit (algebraMap ρ.Red T (ρ.red h)) →
      Nonempty (patched_algebra_data ρ h T)

theorem existence_of_patched_algebra_proved (h₁ : away_localization_property) (h₂ : minor_divisibility_lifting) (h₃ : coordinate_ring_homomorphism_property)
    (h₄ : main_convergence_or_approximation_property) (h₅ : existence_of_discriminant) (h₆ : existence_of_measure) (h₇ : measure_rank_property) :
    existence_of_patched_algebra := by
  intro R K _ _ _ g F k _ ρ i E h T _ _ j hj hd hu
  have h0 : h ≠ 0 := by
    rintro rfl
    simpa using hu.map j
  have := (h₁ R K F.injective h h0).1
  let φ : adjoin_inverse_eval K h →+* T := IsLocalization.Away.lift (g := (algebraMap ρ.Red T).comp ρ.red) h hu
  have hφ : ∀ r, φ (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r) :=
    fun r => IsLocalization.Away.lift_eq h hu r
  let := φ.toAlgebra
  let := ((j : T →+* FractionRing ρ.Red).comp φ).toAlgebra
  obtain ⟨π, -⟩ := h₂ R K g F i E h h0 hd
  obtain ⟨e, he⟩ := π.exists_point (FractionRing ρ.Red) (algebraMap _ _)
  have hr := h₃ R K g F k ρ i h (FractionRing ρ.Red) h0 ((dvd_mul_right _ _).trans hd) fun r =>
    (congrArg j (hφ r)).trans (j.commutes _)
  have hg : base_change_condition_prop F (adjoin_inverse_eval K h) T := h₄ _ K _ T (FractionRing ρ.Red) F.coord F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system
    F.origin F.order ⟨j, fun _ => rfl⟩ e hj he π.cohomology_at_zero
    (fun c => have := π.smooth c; inferInstance) hr (π.pull_zero T)
  obtain ⟨𝒟, h_lambda_decay⟩ := h₅ R K g F _ T π hg
  obtain ⟨μ, hμ⟩ := h₆ R K g F _ T π 𝒟 hg h_lambda_decay
  exact ⟨⟨hφ, π, 𝒟, μ, hg, h_lambda_decay, hμ, h₇ R K g F _ T π 𝒟 μ hg h_lambda_decay hμ⟩⟩

theorem uniqueness_of_lifted_morphism (h₁ : away_localization_property) (h₂ : diagram_isomorphism_existence)
    (h₃ : base_change_measure_transfer) (h₄ : determinant_one_under_morphism) (hg : 0 < g) {h h' : R} {T T' : Type}
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : patched_algebra_data ρ h T)
    (P' : patched_algebra_data ρ h' T') (j : T →ₐ[ρ.Red] T') (hj : Function.Injective j) (h0 : h' ≠ 0)
    (hd : h ∣ h') : ∃ φ : P.to_lifted_data.morphism_of_presentations P'.to_lifted_data, ∀ w, φ.map_coeff_addHom w = j w := by
  let := P.algebra
  let := P'.algebra
  have := (h₁ R K F.injective h (ne_zero_of_dvd_ne_zero h0 hd)).1
  let β := Subalgebra.inclusion ((h₁ R K F.injective h' h0).2 h hd)
  have hβ : (j : T →+* T').comp (algebraMap (adjoin_inverse_eval K h) T) =
      (algebraMap (adjoin_inverse_eval K h') T').comp (β : adjoin_inverse_eval K h →+* adjoin_inverse_eval K h') :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => by
      simp [P.algebraMap_eq, P'.algebraMap_eq])
  obtain ⟨φ, e₁, e₂, hφ⟩ := h₂ R K g F _ T P.patch _ T' P'.patch P.polynomial_dual_number_geometry P'.polynomial_dual_number_geometry β j
    (fun _ => rfl) (RingHom.congr_fun hβ) P.standard P'.standard
  have e₃ : ∀ r, φ.onBase (algebraMap R _ r) = algebraMap R _ r := fun r => by
    rw [e₁]
    exact β.commutes r
  have e₄ : ∀ w, φ.map_coeff_addHom w = j w := RingHom.congr_fun e₂
  exact ⟨⟨φ, e₃, fun a => (e₄ _).trans (j.commutes a), fun a b hab =>
    hj ((e₄ a).symm.trans (hab.trans (e₄ b))),
    h₃ R K g F _ T P.patch _ T' P'.patch P.polynomial_dual_number_geometry P'.polynomial_dual_number_geometry P.dual_number_component_extraction P'.dual_number_component_extraction φ P.good
      P.standard P'.standard P.base_change_func_spec P'.base_change_func_spec e₃ hφ,
    h₄ R K g F _ T P.patch _ T' P'.patch P.polynomial_dual_number_geometry P'.polynomial_dual_number_geometry φ hg e₃ hφ⟩, e₄⟩

theorem nonempty_specialization [CharZero K] (h₁ : away_localization_property) (h₂ : graded_scaling_automorphism_extension)
    (h₃ : twist_existence_under_scaling) (h₄ : measure_and_det_formula_under_twist) (hg : 0 < g) {h : R}
    (P : patched_algebra_data ρ h (FractionRing ρ.Red)) (h0 : h ≠ 0) (Γ : P.to_lifted_data.polynomial_dual_number_geometry.graded_torsor_data)
    (hΓ : letI := P.algebra; grading_scale_condition (𝒟 := P.polynomial_dual_number_geometry) Γ) (t : kˣ) :
    Nonempty (P.to_lifted_data.grading_automorphism Γ t) := by
  let := P.algebra
  have := (h₁ R K F.injective h h0).1
  obtain ⟨s, σ, hs, hσ⟩ := h₂ k ρ.Red (FractionRing ρ.Red) ρ.grade t
  let u := Units.map (algebraMap k (FractionRing ρ.Red)).toMonoidHom t
  have hu : ∀ d : ℤ, ((u ^ d : (FractionRing ρ.Red)ˣ) : FractionRing ρ.Red) =
      algebraMap k _ ((t : k) ^ d) := fun d => by simp [u]
  have hr : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap (adjoin_inverse_eval K h) _ (algebraMap R _ r)) =
        (u : FractionRing ρ.Red) ^ d * algebraMap (adjoin_inverse_eval K h) _ (algebraMap R _ r) := by
    intro d r hd
    rw [P.algebraMap_eq, hσ, hs d _ (ρ.red_in_teichmuller_prod d r hd), Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, map_pow]
    rfl
  obtain ⟨φ, e, hφ⟩ := h₃ R K g F _ _ P.patch P.polynomial_dual_number_geometry h Γ u σ P.standard hΓ hr
  obtain ⟨c₁, c₂⟩ := h₄ R K g F _ _ P.patch P.polynomial_dual_number_geometry P.dual_number_component_extraction u φ hg P.good P.standard
    P.base_change_func_spec (e ▸ hr) hφ
  rw [hu] at c₁ c₂
  refine ⟨⟨φ, s, hs, fun a => (RingHom.congr_fun e _).trans (hσ a), fun d v boolean_component_weight => ?_, ?_, c₂⟩⟩
  · change φ.onFun (P.polynomial_dual_number_geometry.red v) = algebraMap k (FractionRing ρ.Red) _ • P.polynomial_dual_number_geometry.red v
    rw [P.standard.2.1, hφ.1 d 1 v ((hΓ.2 d v).1 boolean_component_weight), map_one, hu, smul_tmul', smul_eq_mul]
  · have : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.trivial_polynomial_frame ρ).graded_degree) = 1 := by
      simp [geometric_data_bundle.trivial_polynomial_frame]
    rw [this]
    exact c₁

variable (ρ) in
abbrev minor_index_type : Type := {p : F.Open × (Fin g → F.base_type_2) // ρ.red (F.minor p.2) ≠ 0}

def minor_index_type.minor_index_element (a : minor_index_type ρ) : R := F.den a.1.1 * F.minor a.1.2

theorem minor_index_type.minor_index_element_nonzero (a : minor_index_type ρ) : ρ.red a.minor_index_element ≠ 0 := by
  rw [minor_index_type.minor_index_element, map_mul]
  exact mul_ne_zero (ρ.h_red_den_ne_zero _) a.2

theorem exists_nonzero_minor (h : denominator_power_in_minor_ideal) {A : Type} [CommRing A] [IsDomain A] (x : R →+* A)
    (i : F.Open) (hx : x (F.den i) ≠ 0) : ∃ E, x (F.minor E) ≠ 0 := by
  obtain ⟨m, hm⟩ := h R K g F i
  by_contra! hE
  have : Ideal.span (Set.range F.minor) ≤ RingHom.ker x :=
    Ideal.span_le.2 (by rintro _ ⟨E, rfl⟩; exact hE E)
  exact pow_ne_zero m hx (by simpa using this hm)

theorem localization_lift {S A : Type} (T : Type) [CommRing S] [CommRing A] [CommRing T]
    [Algebra S T] (x : S →+* A) (s : S) [IsLocalization.Away s T] (hs : IsUnit (x s)) :
    ∃ y : T →+* A, ∀ w, y (algebraMap S T w) = x w :=
  ⟨IsLocalization.Away.lift s hs, IsLocalization.Away.lift_eq s hs⟩

theorem patched_algebra_data.split (h₁ : measure_property_transfer) {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    [Algebra k T] [IsScalarTower k ρ.Red T] (P : patched_algebra_data ρ h T) : P.to_lifted_data.dual_number_component_extraction.matrix_split_data :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.polynomial_dual_number_geometry P.dual_number_component_extraction P.good P.standard P.base_change_func_spec

theorem patched_algebra_data.integral_element_subalgebra (h₁ : linear_independence_existence_valuation_ring_division_transfer) {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] (P : patched_algebra_data ρ h T) {A : Type}
    [Field A] (y : T →+* A) :
    (∃ e : P.to_lifted_data.polynomial_dual_number_geometry.adjoin_subalgebra P.to_lifted_data.polynomial_dual_number_geometry.origin →+* A, ∀ w, e (algebraMap _ _ w) = y w) ∧
      ∃ β : Fin (F.trivial_polynomial_frame ρ).rank → (F.trivial_polynomial_frame ρ).Func, LinearIndependent A fun b =>
        P.to_lifted_data.dual_number_component_extraction.eval_variable_type y (P.to_lifted_data.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (P.to_lifted_data.dual_number_component_extraction.func (β b))) :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.polynomial_dual_number_geometry P.dual_number_component_extraction P.good P.standard P.base_change_func_spec A y
    (by simpa using (map_ne_zero (y.comp (algebraMap k T))).2 ρ.h_option_nonzero)

theorem patched_algebra_data.exists_g_scaling_functional [CharZero K] [Fintype (minor_index_type ρ)] (h₁ : away_localization_property)
    (h₂ : graded_scaling_automorphism_extension) (h₃ : twist_existence_under_scaling) (h₄ : measure_and_det_formula_under_twist) (h₅ : existence_of_good_lattice_valuation_ring_division_transfer)
    (h₆ : scale_power_two_conditions) (hg : 0 < g)
    (G : patched_algebra_data ρ (∏ a : minor_index_type ρ, a.minor_index_element) (FractionRing ρ.Red))
    (h0 : ∏ a : minor_index_type ρ, a.minor_index_element ≠ 0) : ∃ Γ : G.to_lifted_data.polynomial_dual_number_geometry.graded_torsor_data,
      (∀ f i, algebraMap R (adjoin_inverse_eval K _) (F.frame f i) ∈ Γ.graded_torsor_sets 1) ∧
        ∀ t, Nonempty (G.to_lifted_data.grading_automorphism Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : minor_index_type ρ, a.minor_index_element)) =
      2 ^ e * algebraMap R K (∏ a : minor_index_type ρ, a.minor_index_element) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.scale_den_power_two a.1.1
      refine ⟨d + (F.degree_field + g * F.natural_number_field), ?_⟩
      rw [minor_index_type.minor_index_element, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.polynomial_dual_number_geometry _ e he G.standard
  exact ⟨Γ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.scale_frame_eq f i),
    nonempty_specialization h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

set_option maxHeartbeats 800000 in
theorem main_result_valuation_ring_division_transfer_3 (h₁ : away_localization_property) (h₂ : existence_of_patched_algebra) (h₃ : diagram_isomorphism_existence)
    (h₄ : base_change_measure_transfer) (h₅ : determinant_one_under_morphism) (h₆ : graded_scaling_automorphism_extension)
    (h₇ : twist_existence_under_scaling) (h₈ : measure_and_det_formula_under_twist) (h₉ : denominator_power_in_minor_ideal) (h₁₀ : integral_element_descent)
    (h₁₁ : measure_property_transfer) (h₁₂ : linear_independence_existence_valuation_ring_division_transfer) (h₁₃ : existence_of_good_lattice_valuation_ring_division_transfer) (h_scale_power_two : scale_power_two_conditions) :
    main_smoothness_statement := by
  intro R K _ _ _ _ _ g hg F k _ ρ ⟨i₀⟩
  classical
  obtain ⟨E₀, h_disjoint_surj_2⟩ := exists_nonzero_minor h₉ ρ.red i₀ (ρ.h_red_den_ne_zero i₀)
  let H : R := ∏ a : minor_index_type ρ, a.minor_index_element
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.minor_index_element_nonzero
  have h_alg_indep_apply : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : minor_index_type ρ, a.minor_index_element ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_disjoint_surj_2⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : minor_index_type ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.minor_index_element) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.minor_index_element), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : minor_index_type ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.minor_index_element) (hunit _ a.minor_index_element_nonzero),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.minor_index_element_nonzero)).eq_iff]
  have hP := fun a : minor_index_type ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.minor_index_element _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.minor_index_element))
  have P := fun a => (hP a).some
  choose res hres using fun a => uniqueness_of_lifted_morphism h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_alg_indep_apply
    (hdvd a)
  obtain ⟨Γ, hΓ, hs⟩ := G.exists_g_scaling_functional h₁ h₆ h₇ h₈ h₁₃ h_scale_power_two hg h_alg_indep_apply
  refine ⟨{
    Gen := FractionRing ρ.Red
    Index := minor_index_type ρ
    Loc := Loc
    gen := G.to_lifted_data
    loc := fun a => (P a).to_lifted_data
    res := res
    cochain_map_injective := IsFractionRing.injective ρ.Red _
    nonzero_fibonacci_coefficient := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => ?_
    jacobian_coord_is_unit := fun f => hunit _ (ρ.jacobian_nonzero f)
    split := fun a => (P a).split h₁₁
    filtered_subalgebra_def := Γ
    frame_in_filtered_alg := hΓ
    graded_unit_scaling_alg_hom := fun t => (hs t).some }, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, boolean_component_weight⟩ := IsLocalization.Away.surj (ρ.red (minor_index_type.minor_index_element ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) boolean_component_weight
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : minor_index_type ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.minor_index_element)) := hx
    obtain ⟨y, hy⟩ := localization_lift (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.minor_index_element) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := exists_nonzero_minor h₉ (x.comp ρ.red) i hx
    let a : minor_index_type ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.minor_index_element)) := IsUnit.mk0 _ (by
      rw [minor_index_type.minor_index_element, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := localization_lift (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).integral_element_subalgebra h₁₂ y⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
