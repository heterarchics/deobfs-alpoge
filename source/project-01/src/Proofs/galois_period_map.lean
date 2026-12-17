import Proofs.abelian_variety_heights_2
import Proofs.sigma_proportionality
import Proofs.theta_analytic_transfer
import Proofs.rational_real_linear_extension
import Proofs.torus_lattice_existence
import Proofs.prime_avoidance_descend
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.galois_period_proportionality
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix CategoryTheory AlgebraicGeometry theta_abelian_variety_heights.P.embedding_proportional_analytic_transfer
variable {g h : ℕ}

theorem orbit_set_is_closed {J : Type} [Fintype J] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → J → ℂ} (joint_vanishing_ideal : T_analytic_structure (RingHom.id ℂ) Λ X) : approx_def Λ X := by
  intro I _ β ⟨d, n0, perm_cond_apply⟩ p p0 p' h_nonvanishing_13 h
  obtain ⟨K, large_bound_formula, hK⟩ := joint_vanishing_ideal.compact_set_of_matrices
  have co : multi_cone_structure (ι := fun _ : Unit => J) Set.univ fun _ => X := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => and_of_pred joint_vanishing_ideal.diff, fun u _ _ => joint_vanishing_ideal.ne u, ⟨K, large_bound_formula, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l⟩ := hK u
      exact ⟨w, m, fun _ => (joint_vanishing_ideal.inj _ _).2 l⟩
    · obtain ⟨c, r⟩ := r ()
      exact joint_vanishing_ideal.injective_linear_preserves_rank u v c r
  obtain ⟨S, hS⟩ := multi_cone_structure.finite_polynomial_characterization_with_compactness (ι := fun _ : Bool => J ⊕ I) (f := fun b z => negation_equiv (X z) (β z) b) co (fun b => and_of_pred (differentiable_of_pairwise_combination joint_vanishing_ideal.diff d b))
    (fun u _ => select_component_nonzero (joint_vanishing_ideal.ne u) (n0 u)) ⟨K, large_bound_formula, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l⟩ := hK u
      have := perm_cond_apply w _ l
      rw [add_sub_cancel] at this
      exact ⟨w, m, select_component_proportional_iff.2 ⟨(joint_vanishing_ideal.inj _ _).2 l, this⟩, fun _ => (joint_vanishing_ideal.inj _ _).2 l⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (negation_equiv p p') (select_component_nonzero p0 h_nonvanishing_13)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (negation_equiv (X z) (β z)) (select_component_nonzero (joint_vanishing_ideal.ne z) (n0 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, select_component_proportional_iff.1 hz⟩

theorem ext {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : symmetric_positive_definite_imaginary Ω) (o' : symmetric_positive_definite_imaginary W) {f : pair_of_rational_vectors (Fin g) → pair_of_rational_vectors (Fin h)} (l : matrix_equivalence_via_linear_map Ω W f) :
    ∃ (L : V (Fin g) →ₗ[ℝ] V (Fin h)) (N : Matrix (Fin h) (Fin g) ℂ), (∀ a, L (replace_form a) = replace_form (f a)) ∧ ∀ b, affine_transform W (L b) = N *ᵥ affine_transform Ω b := by
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := period_lift_condition.prime_subgroup o
  obtain ⟨P', hP'⟩ := period_lift_condition.prime_subgroup o'
  have k : ∀ b, P' ((P'.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) b) = N *ᵥ affine_transform Ω b := fun b =>
    (P'.apply_symm_apply _).trans (congrArg (N *ᵥ ·) (hP b).symm)
  exact ⟨_, N, fun a => P'.injective ((k _).trans ((hN a).symm.trans (hP' _))), fun b => (hP' _).trans (k b)⟩

theorem galois_action_on_periods {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {e : Q →+* ℂ} {σ : ℂ ≃+* ℂ} (k : ∀ z ∈ K, σ (e z) = e z) (γ : stabilizer_of_intermediate_field K) (r : ∀ z, σ (e z) = e (γ.1 z)) (P : axiom_bundle.main_structure_unitary_approximation_setup A) :
    conjugate_clm A k (axiom_bundle.valuation_ring_structure.map A e rfl P) = axiom_bundle.valuation_ring_structure.map A e rfl (γ • P) := by
  refine axiom_bundle.valuation_ring_structure.ext ?_
  show Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ Spec.map (CommRingCat.ofHom e) ≫ P.additive_spec_hom_left_component = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (γ.1 : Q →+* Q)) ≫ P.additive_spec_hom_left_component
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (γ.1 : Q →+* Q) from RingHom.ext r]

theorem cycle_depth_indicator (polarization_existence_assertion : polarization_existence_theta_abelian_variety_heights) {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K} {m : ℕ} (c : cover_data_theta_abelian_variety_heights A m) {e : Q →+* ℂ} {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ}
    {j : V (Fin A.dim) →+ low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e} (t : periodicity_data_structure (to_algebra_object A) Ω j) : Function.Surjective j ∧ ∃ Θ : (Fin A.dim → ℂ) → Fin m → ℂ, Differentiable ℂ Θ ∧ (∀ z, Θ z ≠ 0) ∧
      (∀ a a', j a = j a' → ∃ κ : ℂ, Θ (affine_transform Ω a) = κ • Θ (affine_transform Ω a')) ∧ ∀ (σ : ℂ ≃+* ℂ) (k : ∀ z ∈ K, σ (e z) = e z) a a', construction_data_foundations σ (Θ (affine_transform Ω a)) (Θ (affine_transform Ω a')) ↔ conjugate_clm (to_algebra_object A) k (j a) = j a' := by
  obtain ⟨U, t', u, N₀, x, d₀, hj⟩ := t.exp
  let mem : low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e → Fin m → Prop := fun P j => ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ c.U j
  let val : low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e → Fin m → Fin m → ℂ := fun P j i => axiom_bundle.ev P.additive_spec_hom_left_component (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => spec_lattice_torus.val_compatibility P.additive_spec_hom_left_component c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (axiom_bundle.ev P.additive_spec_hom_left_component (c.U j)) (c.self j)).trans (spec_lattice_torus.ev_field_point_unit P.additive_spec_hom_left_component _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => spec_lattice_torus.pair_eval_alg_hom P.additive_spec_hom_left_component p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨-, N, -, -, Λ, H, ϑ, -, dt, -, -, -, -, -, -, -, fin_measurable, -, t2, -, symplectic_action_implies_matrix_en⟩ :=
    spec_lattice_torus.tor polarization_existence_assertion u (axiom_bundle.tangent_space_surjectivity_main_result K (to_algebra_object A) U t' _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.c_prime_is_valid (c.U j) (c.s j i)
  have height_decrease_and_nor_bound_conclusion : ∀ a i, mem (j a) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ (N⁻¹ *ᵥ (N₀ *ᵥ affine_transform Ω a)) = κ • val (j a) i := fun a i => by
    have := symplectic_action_implies_matrix_en (N⁻¹ *ᵥ (N₀ *ᵥ affine_transform Ω a)) i
    rwa [mulVec_mulVec _ N, mul_nonsing_inv _ dt.isUnit, one_mulVec, ← hj] at this
  refine ⟨fun P => ?_, fun z => ϑ (N⁻¹ *ᵥ (N₀ *ᵥ z)), fin_measurable.diff.comp ((matrix_vector_mul_differentiable _).comp (matrix_vector_mul_differentiable _)), fun _ => t2 _,
    fun a a' o => (proportional_iff_index_equivalence (σ := .refl ℂ) h0 h1 h2 h4 height_decrease_and_nor_bound_conclusion (S := id) (fun _ _ p => ⟨p, fun _ => rfl⟩) a a').2 o,
    fun σ k => proportional_iff_index_equivalence h0 h1 h2 h4 height_decrease_and_nor_bound_conclusion (S := conjugate_clm (to_algebra_object A) k) fun P i p => (spec_lattice_torus.eval_map_iff_aeval (to_algebra_object A) (σ : ℂ →+* ℂ) _ P (U := c.U i) p).imp_right fun q l => q (c.s i l)⟩
  obtain ⟨w, rfl⟩ := x.surj P
  obtain ⟨z, rfl⟩ := spec_lattice_torus.posdef_matrix_surjectivity d₀ w
  obtain ⟨P, hP⟩ := period_lift_condition.prime_subgroup t.sg
  exact ⟨P.symm z, by rw [hj, hP, P.apply_symm_apply]⟩

end theta_abelian_variety_heights.P.galois_period_proportionality
