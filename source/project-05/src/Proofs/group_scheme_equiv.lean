import Proofs.complete_search_correctness
import Proofs.bounded_coeff_integral
import Proofs.theta_j_height_bound
import Proofs.bounded_coefficient_cases
import Proofs.galois_descent_torsion_lattice
import Proofs.grid_growth_bound
import Proofs.abelian_torsion_lift
import Proofs.computability_auxiliary_defs

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain matrix_quadratic_forms factorial_growth_bounds_and_computability solution_search_encoding

namespace abelian_variety_computability

open abelian_variety_classification (auxiliary_nat_computation_def)

variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {b n m g : ℕ}

abbrev proper_integral_group_scheme.to_is_gen_set {F : Type} [Field F] (A : proper_integral_group_scheme F) : proper_integral_group_obj F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev of_is_gen_set (A : proper_integral_group_obj K) : proper_integral_group_scheme K := ⟨.mk A.X, A.proper, A.integral⟩

private theorem membership_equiv_generic {w} : A.valuation_compatibility_condition_arithmetic_geometry_torsors_and_heights w ↔ torsion_fixed_by_automorphism A.to_is_gen_set w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => points_over_algebra.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z =>
    s.2 z z.2) n P.to_monoid_hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [rational_integer_in_ideal] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg points_over_algebra.to_left_component (h ⟨s.toRingEquiv,
      fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [padic_power_compatibility] using hs⟩ n (.ofMul P) (by
        simpa [rational_integer_in_ideal] using hn) hP)⟩

private theorem membership_equiv_number_field [NumberField K] {w} : A.nonarchimedean_absolute_value_condition w ↔ torsion_fixed_by_automorphism A.to_is_gen_set w :=
  (main_result_137 K A.to_is_gen_set w).symm

private theorem divisibility_equiv_coe [NumberField K] {δ : 𝓞 K} :
    A.cover_condition b δ ↔ matrix_quadratic_forms.cover_condition b (δ : K) A.to_is_gen_set :=
  and_congr_right' (forall_congr' fun _ =>
    ⟨fun h E u => membership_equiv_number_field.1 (h ((unit_norm_iff_not_in_ideal E δ).1 u)),
    fun h u => membership_equiv_number_field.2 fun s ⟨E, hs⟩ => h E ((unit_norm_iff_not_in_ideal E δ).2 u) s ⟨E, hs⟩⟩)

private theorem zero_set_characterization_abelian_variety_computability {o Z} : A.cone_structure_probabilistic_independence_bounds o Z ↔ ∃ c : matrix_quadratic_forms.chart_data_matrix_quadratic_forms A.X (Fin m),
    c.lifts_to_affine (0 : admissible_prime_spectrum A.to_is_gen_set).to_left_component o ∧
      ∀ y, (∃ P : admissible_prime_spectrum A.to_is_gen_set, c.lifts_to_affine P.to_left_component y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

private theorem kernel_decomposition_abelian_variety_computability {σ Λ} : A.complex_analytic_torsor_condition σ Λ ↔
    ∃ (U : _) (t : Fin (topological_krull_dim A.to_is_gen_set) → _) (u : _ →+ points_over_algebra A.to_is_gen_set σ),
      coordinate_chart_differentiability_structure (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem isomorphism_from_equiv (h : isomorphic_modules_with_compatible_map A.to_is_gen_set B.to_is_gen_set) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    morphism_equality_on_dense_subset (S := Set.univ) (Set.image_univ ▸ algebraically_closed_points_dense
      (algebraMap K algebraic_closure_Q_galois_scheme_definitions) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg points_over_algebra.to_monoid_hom (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem matrix_product_identity_abelian_variety_computability {A : proper_integral_group_obj K} {σ U} {t : Fin g → _} {u : _ →+ points_over_algebra A σ}
    (h : coordinate_chart_differentiability_structure (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) :
      Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const
    ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

private theorem height_bound_with_divisibility {M D D' E : ℕ} {L : intermediate_field_Q_galois_scheme_definitions} [NumberField L]
    (z : height_data_structure_matrix_quadratic_forms g M L)
    (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    bounded_number_field_point ⟨z.Ω, z.symmetric_implies⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.exists_scaled_projection_bounded_height M₀ z_sub_x_ne_zero
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem combined_height_bound_existence_computable_enumeration_number_fields {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, height_bound_existence_matrix_quadratic_forms_4 g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → torsion_point_height_bound_matrix_quadratic_forms g M d k (D' (g, d, k)) (E' (g, d, k))) :
    diophantine_height_bounds fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := kernel_decomposition_abelian_variety_computability.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, z_sub_x_ne_zero, h⟩ := h A.topological_krull_dim_nat_ramification_uniformization
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.to_is_gen_set S σ U t u le_rfl rfl (fun w hw => membership_equiv_number_field.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.symmetric_implies⟩, ⟨N, Q, matrix_product_identity_abelian_variety_computability hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      height_bound_with_divisibility z M₀ z_sub_x_ne_zero (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, z_sub_x_ne_zero, h⟩ := h' A.topological_krull_dim_nat_ramification_uniformization
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.to_is_gen_set S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => membership_equiv_number_field.1 (good w hw)) hu Ω.2 N₀ (fun v boolean_component_weight => (h₁ v boolean_component_weight).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.symmetric_implies⟩ = Ω := Subtype.ext e
    exact height_bound_with_divisibility z M₀ z_sub_x_ne_zero (by positivity) hL h₄ le_add_self

theorem pigeonhole_symmetric_relation {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero =>
    exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim,
        ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem dedekind_height_one_spectrum_witness {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v :=
    fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v =>
      ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e =>
      e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

open multivariate_polynomial_homogeneous.proper_integral_group_scheme.Complex in
theorem topological_krull_dim_is_natural {F : Type} [Field F] (A : proper_integral_group_scheme F) :
    ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := smooth_point_has_local_etale_chart ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((ring_krull_dim_lower_bound C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (proper_integral_group_scheme.Complex.over_morphism_left_projection C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', morphism_evaluation_at_points⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val morphism_evaluation_at_points, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.ring_krull_dim_bound_via_open_immersion θ y))

theorem iso_preserves (i : A.toGrp ≅ B.toGrp) {o : Fin m → _} {Z} (h : B.cone_structure_probabilistic_independence_bounds o Z) :
    A.cone_structure_probabilistic_independence_bounds o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := zero_set_characterization_abelian_variety_computability.1 h
  refine zero_set_characterization_abelian_variety_computability.2 ⟨chart_data_matrix_quadratic_forms.reindex_T c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c]
    have : (0 : admissible_prime_spectrum A.to_is_gen_set).to_left_component ≫ f.hom.left =
      (0 : admissible_prime_spectrum B.to_is_gen_set).to_left_component :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.to_monoid_hom ≫ f.hom), (chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.to_monoid_hom ≫ f.inv), (chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c f _ y).2 ?_⟩
    have : P.to_left_component = ((P.to_monoid_hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

private theorem number_field_has_property [NumberField K] : good_abelian_extension A := by
  refine ⟨?_, fun _ => membership_equiv_number_field.trans membership_equiv_generic.symm, ?_, fun σ => ?_, fun B =>
    ⟨fun m o Z h =>
    ⟨fun h' => ?_, fun ⟨f⟩ => iso_preserves f.symm h⟩, fun b δ f k => ⟨.trans (Eq.le ?_) k.1,
      fun w hw =>
      (k.2 w hw).imp fun _ ⟨p, q, r, ⟨i⟩⟩ => ⟨p, q, r, ⟨f.symm ≪≫ i⟩⟩⟩⟩⟩
  · obtain ⟨n, h⟩ := topological_krull_dim_is_natural A
    rw [proper_integral_group_scheme.topological_krull_dim_nat_ramification_uniformization, h]
    rfl
  · obtain ⟨S, hS⟩ := (uniform_boundedness_holds K A.to_is_gen_set).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (membership_equiv_number_field.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := existence_surjective_lift_with_discrete_kernel A.to_is_gen_set σ
    exact ⟨_, kernel_decomposition_abelian_variety_computability.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := zero_set_characterization_abelian_variety_computability.1 h
    obtain ⟨c', o₂, h'⟩ := zero_set_characterization_abelian_variety_computability.1 h'
    exact isomorphism_from_equiv (chart_equivalence_implies_module_isomorphism c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · unfold proper_integral_group_scheme.topological_krull_dim_nat_ramification_uniformization
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom.homeomorph.isHomeomorph ▸ rfl

private theorem nonzero_abelian_variety_computability (Ω : height_bound_siegel_lemma g) : theta_series_with_characteristic Ω ≠ 0 := fun e => by
  have h : valid_kahler_potential Ω.1 := Ω.2
  refine nonzero_matrix_quadratic_forms_3 h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : bounded_height_framework.gaussian_theta_transformations.theta_series_zero_linear_term 8 Ω.1 c = theta_series_with_characteristic Ω c := by
    unfold theta_series_with_characteristic bounded_height_framework.gaussian_theta_transformations.theta_series_zero_linear_term bounded_height_framework.gaussian_theta_transformations.theta_series_shifted_gaussian_theta_transformations
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [gaussian_sum_symmetric_matrix_formula h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [matrix_quadratic_forms.equals_matrix_quadratic_forms h, gauss_kernel_twist, zero_add, ← eval_quadratic_form_on_lattice, a, mul_zero,
    Pi.zero_apply]

theorem feasible_set_def : evaluation_continuity_factorization := by
  refine ⟨fun K _ => ⟨⟨?_, dedekind_height_one_spectrum_witness⟩, fun _ => number_field_has_property⟩, fun _ _ => topological_krull_dim_is_natural,
    fun g =>
    ⟨nonzero_abelian_variety_computability, ?_, ?_, fun n h =>
      have ⟨K, i, A, k⟩ := torsion_cardinality_bound_main g n h; ⟨K, i, of_is_gen_set A, k⟩⟩⟩
  · let β := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j => β.repr (β i * β j) k,
      fun i j => ?_⟩
    simpa only [β, map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using
      (congrArg (algebraMap _ K) (β.sum_repr (β i * β j))).symm
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, sym_implies, N₀, h⟩ := period_lattice_condition_holds g
    exact ⟨K, ‹_›, of_is_gen_set A, d, σ, _, ⟨Ω, sym_implies⟩, kernel_decomposition_abelian_variety_computability.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ =>
        nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩
  · obtain ⟨K, _, A, w, d, h⟩ := every_element_is_norm_in_abelian_extension _ g.succ_ne_zero
    exact ⟨K, ‹_›, of_is_gen_set A, d, w, mt membership_equiv_number_field.1 h⟩

private theorem bounded_function_extension {H : ℕ → ℕ → ℕ} (h : ∀ b n, ∀ g ≤ b, exists_conjugate_pair g (min b n) n (H b n)) :
    noetherian_fiberwise_analysis fun b n => (b + 1) * H b n := fun b n K _ d D => by
  choose l hl hl' using fun g : Fin (b + 1) => pigeonhole_symmetric_relation
    (r := fun A B : proper_integral_group_scheme K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H b n) (p := fun A => A.topological_krull_dim_nat_ramification_uniformization = g ∧ A.cover_condition b n.factorial) fun f hf =>
      (h b n g g.is_le K (fun i => (f i).to_is_gen_set) d D (fun i => (hf i).1) fun i w E lt =>
        membership_equiv_number_field.1
        ((hf i).2.2 w (by
          rwa [← not_le, ← E.prime.1.dvd_factorial, ← conductor_dvd_iff_rational_integer_in_ideal E, rational_integer_in_ideal,
            Int.cast_natCast] at lt))).imp
          fun _ => Exists.imp fun _ k => ⟨k.1, isomorphism_from_equiv k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl,
    good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

private theorem basis_coefficient_integral_equiv {β : Basis (Fin n) ℚ K} {x : solution_encoding_type n} :
    compatibility_condition_algebraic_height_bounds_5 (encode_2 β) x A ↔ matrix_quadratic_forms.compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A.to_is_gen_set := by
  refine zero_set_characterization_abelian_variety_computability.trans (Iff.trans ?_ ((and_iff_right fun a ha =>
    ?_).trans (and_iff_right fun Q hQ t ht => ?_)).symm)
  · exact exists_congr fun _ => and_congr_right' (forall_congr' fun _ => iff_congr .rfl
      (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

private theorem main_integral_closure_property {Φ : solution_set_type_abelian_variety_computability_3} {Q : ∀ {X : Type}, (X → Prop) →
    Prop} (h : ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, basis_multiplication_table β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) →
      (∀ x ∈ Φ T δ b, ∃ A : proper_integral_group_obj K, matrix_quadratic_forms.cover_condition b (encode_2 β δ) A ∧
        matrix_quadratic_forms.compatibility_condition_algebraic_height_bounds_5 (solution_encoding_type.mv_to_adjoin β x) A) ∧
        ∀ A : proper_integral_group_obj K, matrix_quadratic_forms.cover_condition b (encode_2 β δ) A →
          Q fun x => x ∈ Φ T δ b ∧ matrix_quadratic_forms.compatibility_condition_algebraic_height_bounds_5 (solution_encoding_type.mv_to_adjoin β x) A) :
    solution_completeness Φ Q := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : integral_log_derivative)) = encode_2 β := funext fun v => by
    rw [encode_2, Basis.equivFun_symm_apply]
  have e₂ : encode_2 β (β.equivFun δ) = (δ : K) := by
    rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨p, q⟩ :=
    h K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  simp only [e₁, basis_coefficient_integral_equiv, divisibility_equiv_coe, ← e₂]
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨of_is_gen_set A, k⟩, fun A => q A.to_is_gen_set⟩

attribute [local irreducible] Computable factorial_growth_bounds_and_computability.aux_func_final_composite aux_bne_expression in
theorem computability_conjunction_holds_abelian_variety_computability : conjecture_composite_statement := by
  refine ⟨feasible_set_def, fun e C => ⟨fun h => ⟨?_,
    fun g d F _ _ A hg hd => (main_growth_claim_result e C h g d).encard_finite_order_bounded F A.to_is_gen_set hd hg,
    bounded_function_extension fun b n => (main_theorem_11 e C h b n _ le_rfl).classes,
      main_integral_closure_property (basis_integral_element_approximation_solution_search_encoding_3 e C h),
    main_integral_closure_property fun K _ n β T t δ b o i => (main_result_32 e C h K n β T t δ b o i).imp_right fun ⟨p,
      q⟩ A good =>
      (p A good).imp fun x k => ⟨k, fun y l => q y l.1 x k.1 A A l.2 k.2 ⟨.refl _, .id _,
        fun _ => by simp⟩⟩⟩,
    main_integral_closure_property fun K _ n β T t δ b o i => ⟨bounded_coefficients_integral_bound_holds e C K n β T t δ b o i, fun _ _ => trivial⟩,
    fun he hC => ⟨computable_composition_matrix_quadratic_forms_3 he hC, computable2_of_e_and_C he hC, ?_⟩⟩⟩
  · have h := computable_enumeration_of_set_matrix_quadratic_forms h
    exact combined_height_bound_existence_computable_enumeration_number_fields
      (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ =>
        (h (8 * g)).2.2.bounded_coefficient_case_8g (h _).1 (h _).2.1 fun _ => le_sum_range_map_matrix_quadratic_forms_3 _⟩)
      fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk =>
        (h g).2.2.bounded_coefficient_case_general (h g).1 (h g).2.1 hk fun _ => le_sum_range_map_matrix_quadratic_forms_3 _⟩
  · have E := (computable_iterated_construction (computable_of_constructed_function he)
      (computable_of_composite he hC (computable_of_constructed_function he))).comp (.fst (α := ℕ) (β := ℕ))
    exact computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt .fst (.const 1))
      (computable_factorial_growth_bounds_and_computability .fst (computable_lambda_b_n_S .fst E .snd) .snd)

end abelian_variety_computability
