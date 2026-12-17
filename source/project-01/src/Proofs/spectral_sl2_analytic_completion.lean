import Proofs.local_analytic_factorization
import Proofs.euclidean_isometric_embedding
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem factorization_of_derivative.term_mul {A : Type} [AddCommGroup A] [Module ℂ A] {k : ℕ} (θ : A →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] lp_two_complex) (x : Fin k → ℂ) (j : ℕ) : ∃ ϑ : MultilinearMap ℂ (fun _ : Fin j => A) lp_two_complex,
      ∀ ξ, ϑ ξ = ι (ev ((List.ofFn fun i => θ (ξ i)).prod *ᵥ x)) :=
  ⟨(ι.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ
    (Matrix.toLin' (R := ℂ)).toLinearMap.flip x).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ j _).compLinearMap fun _ => θ), fun _ => rfl⟩

theorem factorization_of_derivative.mk_word {n r j : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z)
    (b : Fin r → Completion K.S) (μ : Fin j → Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ) {f : Fin j → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i, f i = self_matrix_representation b (K.a_component (μ i))) : (List.ofFn f).prod *ᵥ co b (K.top Ω) = K.mk_word b (List.ofFn μ) Ω := by
  rw [cone_data_transcendence_cone_existence.mk_word, List.map_ofFn, funext h]
  rfl

theorem implication_chain_spectral_sl2_analytic_6 : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula → invertible_matrix_section_property → existence_of_data := by
  intro o t1 rho_inv_mul_eq_one σ J J'
  have om := o.ideal_witness_finite_set_property
  have predicate_pullback_morphism := o.linear_map_algebraic_identities
  have family_restrict_to_inl := o.Box_g6_eval
  obtain ⟨m, ⟨Γ⟩⟩ := o.ideal_dimension_formula (σ.r * σ.n)
  have h1 : ∀ G : J' → hermitian_complex_structure σ.N', ∃ (Z : compact_riemannian_manifold_data (σ.r * σ.n)) (ε : Z.M → sq_matrix σ.N'),
      (∃ (Z' : compact_riemannian_manifold_data (σ.r * σ.n)) (ε' : Z'.M → sq_matrix σ.N'), projection_structure_step_filtration_projection σ.d' G Z' ε') → projection_structure_step_filtration_projection σ.d' G Z ε := fun G => by
    by_cases h : ∃ (Z' : compact_riemannian_manifold_data (σ.r * σ.n)) (ε' : Z'.M → sq_matrix σ.N'), projection_structure_step_filtration_projection σ.d' G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@compact_riemannian_manifold_data.mk _ Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε morphism_evaluation_at_points using h1
  have K := fun G => (om _ _ Γ (Z G)).1.some
  choose b hb using fun G => ((om _ _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (linear_embedding_extension.main_assembly (Fin r × Fin r)).some
  have ι' := fun r => (linear_embedding_extension.main_assembly (Fin r)).some
  have h2 : ∀ G, ∃ θ : (J' → hermitian_complex_structure σ.N') →ₗ[ℂ] Matrix (Fin (K G).rank_in_subset) (Fin (K G).rank_in_subset) ℂ, projection_structure_step_filtration_projection σ.d' G (Z G) (ε G) →
      ∀ ξ μ, homogeneous_ideal_vanishing_condition σ.d' G ξ (ε G) μ → θ ξ = self_matrix_representation (b G) ((K G).a_component μ) := fun G => by
    by_cases h : projection_structure_step_filtration_projection σ.d' G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (family_restrict_to_inl.1 _ _ _ J' G ξ _ _ h).2
    have f := fun ξ μ index_map_x μ' p q => predicate_pullback_morphism _ _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v index_map_x).2 μ' q).1
    refine (linear_embedding_extension.exists_derivation_extending (fun ξ μ => homogeneous_ideal_vanishing_condition σ.d' G ξ (ε G) μ) _ (v 0).1
      (fun a ξ μ index_map_x μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a index_map_x μ' q, ?_⟩) fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_smul]
    · exact (f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)
  choose θ hθ using h2
  have h3 : ∀ G' (P : algebraic_patch_data σ ℂ), ∃ (Ω : (Z G').M → ℂ) (e : Fin σ.r → (Z G').M → sq_matrix σ.N)
      (γ : Fin σ.r → (Z G').M → sq_matrix (σ.r * σ.n)), projection_structure_step_filtration_projection σ.d' G' (Z G') (ε G') → ∀ G : J → hermitian_complex_structure σ.N, patching_condition G G' P →
        omega_consistency G' P (ε G') Ω ∧ e_consistency G' P (ε G') 1 e ∧ ∀ i, is_semi_positive_with_factorization (e i) (γ i) := fun G' P => by
    by_cases h : projection_structure_step_filtration_projection σ.d' G' (Z G') (ε G') ∧ ∃ G : J → hermitian_complex_structure σ.N, patching_condition G G' P
    · obtain ⟨pj, G, hP⟩ := h
      obtain ⟨Ω, sym_implies⟩ := (t1 σ J J' G G' P _ _ hP pj).1
      obtain ⟨⟨e, he⟩, hl⟩ := rho_inv_mul_eq_one σ J J' G G' P _ _ hP pj 1 (by simp)
      choose γ hγ using fun i => o.analytic_trivialization_and_metric _ _ _ (e i) ((hl e he).1 i)
      exact ⟨Ω, e, γ, fun _ _ _ => ⟨sym_implies, he, hγ⟩⟩
    · exact ⟨0, 0, 0, fun pj G hP => (h ⟨pj, G, hP⟩).elim⟩
  choose Ω e γ h3 using h3
  choose ϑ h_threshold_pos using fun G' => factorization_of_derivative.term_mul (θ G') (ι' _)
  refine ⟨⟨m, Γ, Z, ε, K, Ω, e, γ, fun G' => ((√((K G').rank_in_subset : ℝ) : ℝ) : ℂ)⁻¹ • ((ι _).toLinearMap ∘ₗ to_int_finsupp ∘ₗ θ G'),
    fun G' P => ϑ G' (co (b G') ((K G').top (Ω G' P)))⟩, fun G' h => ⟨morphism_evaluation_at_points G' h, ?_, fun G P => h3 G' P (morphism_evaluation_at_points G' h) G⟩⟩
  rintro _ rfl
  refine ⟨b G', ι _, ι' _, hb G', fun ξ μ v => ?_, fun P j ξ μ v => (h_threshold_pos G' _ j ξ).trans ?_⟩
  · exact congrArg (fun M => ((√((K G').rank_in_subset : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (to_int_finsupp M)) (hθ G' (morphism_evaluation_at_points G' h) ξ μ v)
  · exact congrArg (fun u => ι' (K G').rank_in_subset (ev u)) (factorization_of_derivative.mk_word (K G') (b G') μ (Ω G' P) fun i => hθ G' (morphism_evaluation_at_points G' h) _ _ (v i))

end ideal_saturation_main_theorems.spectral_sl2_analytic
