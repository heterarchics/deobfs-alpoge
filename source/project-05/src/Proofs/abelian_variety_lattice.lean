import Proofs.base_change_galois_invariance
import Proofs.galois_evaluation_ideal
import Proofs.section_ring_homomorphism
import Proofs.weil_represented_lattice

section

open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediate_field_Q_galois_automorphisms_alg_closure}
  {e : alg_closure_Q →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (phase_space_pair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g))}

structure abelian_variety_data_structure (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g →
    ℂ))
    (K : AddSubgroup (phase_space_pair (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g))) :
      Prop where
  sg : valid_kahler_potential Ω
  energy_vector : full_lattice Λ
  le : K ≤ lattice_subgroup_generated_by_integer_cast g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ lattice_subgroup_generated_by_integer_cast g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  gaussians_is_gaussian : ∀ x, ∃ q : (Fin g → ℂ) → pair_of_fin_functions (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (gauss_sum_eval_scaled 4 Ω a b)) = c • q z

def local_differentiability_condition_galois_equivariance_lattice (Ω : Matrix (Fin g) (Fin g) ℂ) (j : phase_space_pair (Fin g) →+ A)
    (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → pair_of_fin_functions (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → shifted_momentum Ω a' = z → ∃ c : ℂ,
      (fun b => σ (gauss_sum_eval_scaled 4 Ω a b)) = c • q z

structure motive_structure (Ω : Matrix (Fin g) (Fin g) ℂ) (j : phase_space_pair (Fin g) →+ A)
    (φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M) →* Module.End ℤ A) : Prop where
  sg : valid_kahler_potential Ω
  ker : j.ker ≤ lattice_subgroup_generated_by_integer_cast g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ lattice_subgroup_generated_by_integer_cast g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset alg_closure_Q, ∀ σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  gaussians_is_gaussian : ∀ σ, local_differentiability_condition_galois_equivariance_lattice Ω j σ.1 (φ σ)

structure galois_action_structure {n : Type} [Fintype n] [DecidableEq n] (E : ℚ →
    alg_closure_Q) (θ : rational_pair_type n → alg_closure_Q)
    (Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, weil_galois_action E θ g.1 N U ∧ ∀ a : rational_pair_type n,
    N • a ∈ integer_lattice_subgroup n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset alg_closure_Q, ∀ g : field_fixing_subgroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

end

section

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

open Filter Topology CategoryTheory AlgebraicGeometry multivariate_polynomial_homogeneous.proper_integral_group_scheme.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem surjective_discrete_hom_with_differentiability {F : Type} [Field F] {n : ℕ} {A : proper_integral_group_object_etale_derivations_galois_spectrum F}
    (C : tale_chart_data A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ additive_monoid_hom_to_obj A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left,
        W)),
        ⊤ ≤ (u z).to_left_component ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).to_left_component ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => section_to_ring_hom_eval (u x).to_left_component W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, shift_odd_indexed_linear_map⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = proper_integral_group_scheme.Complex.over_morphisms_of_alg_hom o ≫ C.θ := by
    rw [shift_odd_indexed_linear_map, proper_integral_group_scheme.Complex.over_morphisms_composition, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := standard_etale_local_chart_etale_derivations_galois_spectrum (n := n) o
  have index_three : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have exponential_size_bound : e₀.symm 0 = o := by rw [← index_three, e₀.left_inv a1]
  obtain ⟨e, e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ :
    ∃ e : OpenPartialHomeomorph (proper_integral_group_scheme.Complex.algebra_hom_induces_spec_map F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (proper_integral_group_scheme.Complex.over_morphisms_of_alg_hom w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = proper_integral_group_scheme.Complex.over_morphisms_of_alg_hom (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (proper_integral_group_scheme.Complex.open_embedding_instantiation C.θ),
      ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (proper_integral_group_scheme.Complex.open_embedding_instantiation
        C.θ), fun _ => rfl⟩
  have and_of_pred : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : proper_integral_group_scheme.Complex.algebra_hom_induces_spec_map F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ),
        (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      proper_integral_group_scheme.Complex.over_morphisms_of_alg_hom (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (proper_integral_group_scheme.Complex.over_morphisms_of_alg_hom (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z morphism_evaluation_at_points h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      proper_integral_group_scheme.Complex.localization_factorization C.θ h
      (congrArg proper_integral_group_scheme.Complex.over_morphism_left_projection (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((morphism_evaluation_at_points (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div
        ((morphism_evaluation_at_points f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S
        (.X l))))).congr ?_
    filter_upwards [(morphism_evaluation_at_points f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : analytic_group_chart_structure e := ⟨e1, by rw [ho, e2, index_three], by
    simp only [eval_rename_sum_inr_eq_aeval_map, proper_integral_group_scheme.Complex.complex_product_map_mul_compat]
    refine and_of_pred _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← proper_integral_group_scheme.Complex.complex_product_map_mul_compat, Prod.fst_zero, Prod.snd_zero, exponential_size_bound, ← ho,
          _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := proper_integral_group_scheme.Complex.complex_hom_compact_space (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := proper_integral_group_scheme.Complex.complex_group_structure_on_affine A
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩, -⟩ := compact_group_exponential_classification_etale_derivations_galois_spectrum hc hd
  have prod_map_scalar_id : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [degree_formula_local_embedding_approximation]; exact (a3 a).differentiableAt)
      unit_shift_lemma.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ proper_integral_group_scheme.Complex.over_morphism_left_projection (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ proper_integral_group_scheme.Complex.over_morphism_left_projection (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x =>
          section_to_ring_hom_eval (proper_integral_group_scheme.Complex.over_morphism_left_projection (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := proper_integral_group_scheme.Complex.existence_open_immersion_factorization (u z).toMul
    have eval_fst_map : ∀ᶠ x in 𝓝 0, proper_integral_group_scheme.Complex.over_morphism_left_projection (u (z + x)).toMul = Affine.affine_spec_map
      (productMap w (e₀.symm (k x))).toRingHom ≫
        proper_integral_group_scheme.Complex.over_morphism_left_projection ((proper_integral_group_scheme.Complex.over_morphisms_of_alg_hom includeLeft ≫ κ) *
          (proper_integral_group_scheme.Complex.over_morphisms_of_alg_hom includeRight ≫ C.θ)) := ceiling_quotient_formula.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, eval_rename_sum_inr_eq_aeval_map, proper_integral_group_scheme.Complex.complex_product_map_mul_compat]; rfl
    obtain ⟨q_bracket_bound, pm_identity⟩ :=
      parametric_section_differentiability (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (prod_map_scalar_id b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← eval_fst_map.self_of_nhds, add_zero]; exact hz) s
    have poly_size_bound : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(poly_size_bound.eventually (eval_fst_map.and q_bracket_bound)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ pm_identity)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((poly_size_bound.eventually eval_fst_map).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (section_to_ring_hom_eval · W s) hx
  exact ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, key⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediate_field_Q_galois_automorphisms_alg_closure}
  {e : alg_closure_Q →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (phase_space_pair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g))}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj in
theorem existence_of_algebraic_parametrization {F k G J : Type} [Field F] [Field k] [IsAlgClosed k]
    [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : algebraically_independent_family x) (ρ : fixing_subgroup_galois_automorphisms_alg_closure (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : pair_difference_chart_data
      (RingHom.id k) x) :
    ∃ (A : proper_integral_group_object_etale_derivations_galois_spectrum F) (c : affine_cover_data_galois_evaluation_ideal A.X J) (Θ : additive_monoid_hom_to_obj A i ≃+ G), ∀ P,
      c.G_property_transference_main_8 P.to_left_component (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → fixing_subgroup_galois_automorphisms_alg_closure (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have char_coeff_map_range : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have zmod_to_int_lift : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := char_coeff_map_range (f g.symm) a
    obtain ⟨v, -, boolean_component_weight⟩ := char_coeff_map_range (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← boolean_component_weight]
    exact (g.apply_symm_apply _).symm.trans this
  have product_cardinality_term : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := char_coeff_map_range (f g) (ρ (f g.symm) a)
      rwa [zmod_to_int_lift] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ :=
    proper_scheme_moduli_characterization (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := proper_base_change_preserves_integral_finite_type X X
  obtain ⟨_, _⟩ := proper_base_change_preserves_integral_finite_type (X ⊗ X) X
  have extended_model : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      scheme_point_density ((·.left) '' (Set.univ : Set (over_category_object_from_ring_hom i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact algebraically_closed_points_dense _ T
  have existence_of_lattice_with_height_bound := ring_hom_condition_transfer (k := F) law fun g a =>
    ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact product_cardinality_term g a.1
    · exact product_cardinality_term g a.2, by
    simpa only [← map_sub] using (product_cardinality_term g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := gluing_local_morphisms_into_global c (extended_model (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_section_vanishing h₁ ![fst X X, snd X X] existence_of_lattice_with_height_bound P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l =>
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := char_coeff_map_range (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ :=
      affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.pair_growth_function c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.chart_data_scalar_equiv.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := group_object_from_cartesian_monoidal θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => morphism_equality_on_dense_subset (extended_model X) fun P _ => e P) fun f g e =>
      morphism_equality_on_dense_subset (extended_model _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem existence_of_surjective_lattice_parametrization {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : theta_function_analyticity (RingHom.id ℂ) Λ X) :
    ∃ (A : proper_integral_group_object_etale_derivations_galois_spectrum ℂ) (c : affine_cover_data_galois_evaluation_ideal A.X J) (u : E →+ additive_monoid_hom_to_obj A (RingHom.id ℂ)),
      Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.G_property_transference_main_8 (u z).to_left_component (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ :=
    existence_of_algebraic_parametrization (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.vanishing_polynomials_imply_scalar_multiple hy fun p d hp k => H p fun a c =>
        (eval2_homogeneous_scaling_galois_evaluation_ideal hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, ceiling_quotient_formula⟩, b, d, degree_formula_local_embedding_approximation⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.product_nonvanishing_on_lattice_points ⟨_, c, ceiling_quotient_formula⟩ ⟨_, d, degree_formula_local_embedding_approximation⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := h.f_is_additive (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := two_pow_le_ack_three fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.chart_data_scalar_equiv.2 ⟨Units.mk0 d d0, e⟩

theorem lattice_membership_equivalence_galois_equivariance_lattice (h : valid_kahler_potential Ω) (k : ∀ a, shifted_momentum Ω a ∈ Λ ↔
    a ∈ lattice_subgroup_generated_by_integer_cast g) : full_lattice Λ := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by
        simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := membership_iff_l_exists.1 ((k a).1 hz)
    have e' : ‖cast_integer_to_real_pair l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (membership_iff_l_exists.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [cast_integer_to_real_pair, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [cast_integer_to_real_pair, Pi.single_apply]⟩

open CategoryTheory in
theorem existence_of_lattice_and_group_for_aut (h : valid_kahler_potential Ω) (σ : RingAut ℂ) :
    ∃ Λ G, abelian_variety_data_structure Ω σ Λ (lattice_subgroup_generated_by_integer_cast g) G := by
  obtain ⟨Λ, k, joint_vanishing_ideal⟩ := lattice_and_ring_hom_property h
  obtain ⟨A, c, u₀, u1, rfl, witt_vector_generator_root_height_bounds_3_2⟩ := existence_of_surjective_lattice_parametrization joint_vanishing_ideal
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  obtain ⟨n, ⟨C⟩⟩ := smooth_point_has_local_etale_chart A
  obtain ⟨u, hu, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := surjective_discrete_hom_with_differentiability C (σ : ℂ →+* ℂ)
  let m := additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := base_change_map_injective A _ rfl
  have double_poly_map : Function.Surjective m := fun Q =>
    ⟨additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q,
      additive_monoid_hom_to_obj.ext (by
      change spec_map_of_ring_hom_etale_derivations_galois_spectrum _ ≫ spec_map_of_ring_hom_etale_derivations_galois_spectrum _ ≫ Q.to_left_component = Q.to_left_component
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (n_smul_surjective_and_kernel_card hu ceiling_quotient_formula degree_formula_local_embedding_approximation two_ne_zero).2
    have b := (n_smul_surjective_and_kernel_card (u := m.comp u₀) (double_poly_map.comp u1)
      (km ▸ (lattice_membership_equivalence_galois_equivariance_lattice h k).1)
      (km ▸ (lattice_membership_equivalence_galois_equivariance_lattice h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : phase_space_pair (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((double_poly_map.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.exists_chart_data (u x).to_left_component
  refine ⟨fun z b => section_to_ring_hom_eval (u z).to_left_component (c.U j) (c.t j b), ?_⟩
  filter_upwards [(unit_shift_lemma x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (unit_shift_lemma z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).to_left_component = spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).to_left_component :=
    congrArg additive_monoid_hom_to_obj.to_left_component e
  have := (e' ▸ (witt_vector_generator_root_height_bounds_3_2 (P a)).map c (σ : ℂ →+* ℂ)).base_change_index c j
  rw [h.gaussian_expansion, ← hP]
  generalize complex_exponential_factor _ = t
  refine ⟨σ t * σ (gauss_sum_full_term 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

end

end
