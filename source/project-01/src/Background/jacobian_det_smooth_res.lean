import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.affine_chart_morphism
import Background.affine_space_extension
import Background.jacobian_ideal_sheaf
import Background.affine_scheme_morphism_eval
import Background.affine_spec_poly_iso
import Background.standard_smooth_factorization
import Background.mv_poly_inclusion

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem jacobian_determinant_formula_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (M n q : ℕ)
    (lift : Fin q → MvPolynomial (Fin n) Γ(affine_space k (ULift.{u, 0} (Fin M)), ⊤))
    (s : Fin q → Fin n) :
    det_section_element k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s =
      eval_gamma_coeffs k M n
        (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j))) := by
  have key : ∀ i j : Fin q,
      jacobian_matrix_of_relations k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s i j =
        (poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm
          (eval_gamma_coeffs k M n (MvPolynomial.pderiv (s i) (lift j))) := by
    intro i j
    have h0 : section_to_polynomial k M n q (fun j => eval_gamma_coeffs k M n (lift j)) j
        = (poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (eval_gamma_coeffs k M n (lift j)) := rfl
    rw [jacobian_matrix_entry_ideal_sheaf_smooth_resolution, h0]
    exact pderiv_commutes_with_splitting_map k M n (s i) (lift j)
  have h_matrix_def : jacobian_matrix_of_relations k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s =
      ((((poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          (eval_gamma_coeffs k M n)).mapMatrix)
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact key i j
  show poly_ring_equiv_global_sections k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (jacobian_matrix_of_relations k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s).det = _
  rw [h_matrix_def, ← RingHom.map_det]
  simp

theorem det_eval_spec_iso (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n q : ℕ) (b : Fin n → B')
    (he : e ≫ affine_space_projection k (ULift.{u, 0} (Fin M)) = analytic_apply_shift)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (lift : Fin q → MvPolynomial (Fin n) Γ(affine_space k (ULift.{u, 0} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j)
    (s : Fin q → Fin n) :
    (affine_space_homomorphism_construction k A analytic_apply_shift M e σ n b).appTop
        (det_section_element k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s) =
      (Scheme.ΓSpecIso B').inv
        (Matrix.det (Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ σ.hom b ((MvPolynomial.pderiv (s i)) (rel j)))) := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ i j : Fin q,
      (MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e)))
          (MvPolynomial.pderiv (s i) (lift j)) = MvPolynomial.pderiv (s i) (rel j) := by
    intro i j
    rw [← MvPolynomial.pderiv_map, hlift j]
  have hM1 : ((MvPolynomial.map (CommRingCat.Hom.hom (Scheme.Hom.appTop e))).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (lift j)))
      = Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j) := by
    refine Matrix.ext fun i j => ?_
    simpa [RingHom.mapMatrix_apply] using map_commutes_homogeneous_component_linear_forms_and_integrality_conditions i j
  have hM2 : ((MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b).mapMatrix
        (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j)))
      = Matrix.of fun i j : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom σ) b (MvPolynomial.pderiv (s i) (rel j)) := by
    refine Matrix.ext fun i j => ?_
    simp [RingHom.mapMatrix_apply]
  rw [jacobian_determinant_formula_ideal_sheaf_smooth_resolution k M n q lift s,
    affine_chart_eval_compat k A analytic_apply_shift M e σ n b he]
  congr 1
  rw [RingHom.map_det, hM1]
  show (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom σ) b)
      (Matrix.det (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (s i) (rel j))) = _
  rw [RingHom.map_det, hM2]

theorem main_result_instance_ideal_sheaf_smooth_resolution : smooth_local_embedding_statement.{u} := by
  intro k _ _ X Y A ideal_comap_inl indexed_family_pullback_along_sigma analytic_apply_shift _ _ _ _ i _ _ M ρ _ hρ r h _ _ y
  have : IsAffine X := isAffine_of_isAffineHom (f := i)
  obtain ⟨V, hyV, h_affine_open_4, B', τ, evaluation_tuple_selector, hτ, h_existence_4, hpb⟩ :=
    standard_smooth_local.local_standard_smooth_factorization i r h y
  have := h_existence_4
  let _ : Algebra Γ(A, ⊤) B' := (CommRingCat.Hom.hom τ).toAlgebra
  have halg : (algebraMap Γ(A, ⊤) B') = CommRingCat.Hom.hom τ := rfl
  obtain ⟨⟨ι, κ, hκ, hι, P, h_tau_witness⟩⟩ := hτ
  have := hι
  have := hκ
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  have hA : Algebra.IsStandardSmooth Γ(A, ⊤) B' := ⟨⟨ι, κ, hκ, hι, ⟨P⟩⟩⟩
  have hss : RingHom.IsStandardSmooth (CommRingCat.Hom.hom τ) := hA
  have h_smooth_3 : Smooth (affine_scheme_to_spec_morphism A τ) :=
    standard_smooth_local.standard_smooth_implies_smooth τ hss
  have := h_smooth_3
  obtain ⟨n, ev, hn⟩ : ∃ (n : ℕ) (_ : ι ≃ Fin n), Nat.card ι = n :=
    ⟨_, Finite.equivFin ι, rfl⟩
  obtain ⟨q, scaled_lambda, hq⟩ : ∃ (q : ℕ) (_ : κ ≃ Fin q), Nat.card κ = q :=
    ⟨_, Finite.equivFin κ, rfl⟩
  have dim_formula : Nat.card ι - Nat.card κ = r := h_tau_witness
  have hle : Nat.card κ ≤ Nat.card ι := Nat.card_le_card_of_injective P.map P.map_inj
  have hnq : n = q + r := by omega
  obtain ⟨b, hb⟩ : ∃ b : Fin n → B', b = fun t => P.val (ev.symm t) := ⟨_, rfl⟩
  obtain ⟨rel, h_relation⟩ : ∃ rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤),
      rel = fun j => MvPolynomial.rename ⇑ev (P.relation (scaled_lambda.symm j)) := ⟨_, rfl⟩
  obtain ⟨s, h_s_def⟩ : ∃ s : Fin q → Fin n, s = fun j => ev (P.map (scaled_lambda.symm j)) := ⟨_, rfl⟩
  have h_injective_9 : Function.Injective s := by
    intro a₁ a₂ hab
    simp only [h_s_def] at hab
    exact scaled_lambda.symm.injective (P.map_inj (ev.injective hab))
  have b_comp_ev_eq : (b ∘ ⇑ev) = P.val := by
    funext x
    simp [hb]
  have hvb : (P.val ∘ ⇑ev.symm) = b := by
    funext t
    simp [hb]
  have heval : ∀ p : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.rename ⇑ev p) =
        MvPolynomial.aeval P.val p := by
    intro p
    rw [MvPolynomial.eval₂_rename, b_comp_ev_eq, MvPolynomial.aeval_def, halg]
  have hE : ∀ x : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.aeval P.val (MvPolynomial.rename ⇑ev.symm x) =
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x := by
    intro x
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, hvb, halg]
  have forall_mv_poly : ∀ x : MvPolynomial ι Γ(A, ⊤),
      MvPolynomial.aeval P.val x = 0 ↔ x ∈ Ideal.span (Set.range P.relation) := by
    intro x
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simp [RingHom.mem_ker]
  have h_rel_bound_3 : ∀ j : κ, MvPolynomial.aeval P.val (P.relation j) = 0 := fun j =>
    (forall_mv_poly _).mpr (Ideal.subset_span ⟨j, rfl⟩)
  have hsub : Ideal.map (MvPolynomial.rename ⇑ev) (Ideal.span (Set.range P.relation))
      ≤ Ideal.span (Set.range rel) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro z ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span ⟨scaled_lambda j, by simp [h_relation]⟩
  have existence_of_differentiable_determinant_function : RingHom.ker (MvPolynomial.eval₂Hom (CommRingCat.Hom.hom τ) b) =
      Ideal.span (Set.range rel) := by
    apply le_antisymm
    · intro x hx
      have hx' : MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b x = 0 := by
        simpa [RingHom.mem_ker] using hx
      have h1 : MvPolynomial.rename ⇑ev.symm x ∈ Ideal.span (Set.range P.relation) :=
        (forall_mv_poly _).mp (by rw [hE x]; exact hx')
      have h2 := hsub (Ideal.mem_map_of_mem _ h1)
      rw [MvPolynomial.rename_rename, Equiv.self_comp_symm] at h2
      simpa using h2
    · rw [Ideal.span_le]
      rintro z ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, h_relation]
      rw [heval]
      exact h_rel_bound_3 _
  have ij_pairwise : ∀ i₀ j₀ : Fin q,
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b (MvPolynomial.pderiv (s i₀) (rel j₀)) =
        MvPolynomial.aeval P.val (P.jacobiMatrix (scaled_lambda.symm i₀) (scaled_lambda.symm j₀)) := by
    intro i₀ j₀
    simp only [h_s_def, h_relation]
    rw [MvPolynomial.pderiv_rename (f := ⇑ev) ev.injective, heval, P.jacobiMatrix_apply]
  have hj := P.jacobian_eq_jacobiMatrix_det
  have det_bound_divisibility : (Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          (MvPolynomial.pderiv (s i₀) (rel j₀))).det = P.jacobian := by
    have h1 : (Matrix.of fun i₀ j₀ : Fin q =>
          MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
            (MvPolynomial.pderiv (s i₀) (rel j₀)))
        = (P.jacobiMatrix.map ⇑(MvPolynomial.aeval P.val).toRingHom).submatrix
            ⇑scaled_lambda.symm ⇑scaled_lambda.symm := by
      refine Matrix.ext fun i₀ j₀ => ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact ij_pairwise i₀ j₀
    rw [h1, Matrix.det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa [Algebra.Generators.algebraMap_apply] using hj.symm
  have hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b p = x := by
    intro x
    refine ⟨MvPolynomial.rename ⇑ev (P.σ x), ?_⟩
    rw [heval]
    exact P.aeval_val_σ x
  choose lift lift_map_2 using fun j : Fin q => lift_relations_through_closed_immersion k A M ρ n q rel j
  have hΔ : IsUnit ((affine_space_homomorphism_construction k A analytic_apply_shift M ρ τ n b).appTop
      (det_section_element k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s)) := by
    rw [det_eval_spec_iso k A analytic_apply_shift M ρ τ n q b hρ rel lift lift_map_2 s]
    have h2 : IsUnit ((Matrix.of fun i₀ j₀ : Fin q =>
        MvPolynomial.eval₂ (CommRingCat.Hom.hom τ) b
          ((MvPolynomial.pderiv (s i₀)) (rel j₀))).det) := by
      rw [det_bound_divisibility]
      exact P.jacobian_isUnit
    exact h2.map ((Scheme.ΓSpecIso B').inv).hom
  have h_smooth_18 : Smooth (affine_scheme_to_spec_morphism A τ ≫ analytic_apply_shift) := by infer_instance
  have h_locally_finite_type_2 : LocallyOfFiniteType (affine_scheme_to_spec_morphism A τ ≫ analytic_apply_shift) := by infer_instance
  have h_quasi_compact_22 : QuasiCompact (affine_scheme_to_spec_morphism A τ ≫ analytic_apply_shift) := by infer_instance
  refine ⟨V, hyV, h_affine_open_4, Spec B', affine_scheme_to_spec_morphism A τ ≫ analytic_apply_shift, inferInstance, h_smooth_18,
    h_locally_finite_type_2, h_quasi_compact_22, affine_scheme_to_spec_morphism A τ, h_smooth_3, rfl, evaluation_tuple_selector, h_existence_4, hpb, n, q, hnq,
    affine_space_homomorphism_construction k A analytic_apply_shift M ρ τ n b, ?_, ?_, (fun j => eval_gamma_coeffs k M n (lift j)),
    det_section_element k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s, ?_, ?_, ?_⟩
  · exact affine_chart_is_closed_immersion k A analytic_apply_shift M ρ τ n b hρ hgen
  · exact affine_chart_factorization k A analytic_apply_shift M ρ τ n b hρ
  · exact kernel_decomposition_closed_immersion k A analytic_apply_shift M ρ τ n b hρ q rel existence_of_differentiable_determinant_function lift lift_map_2
  · exact basic_open_maps_to_top k A analytic_apply_shift M ρ τ n b _ hΔ
  · exact smooth_on_basic_open k M n q (fun j => eval_gamma_coeffs k M n (lift j)) s h_injective_9

end ideal_sheaf_smooth_resolution

end
