import Proofs.analytic_continuation_algebraicity
import Proofs.theta_series_deformation
import Proofs.scheme_section_evaluation_3
import Proofs.automorphy_lattice_sigma_equiv
import Proofs.resultant_ring_hom_transfer

namespace matrix_quadratic_forms_2

open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic axiom_bundle vanishing_ideal_cone_geometry vanishing_ideal_cone_geometry.homogeneous_injective_system Filter Topology MvPolynomial

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {α : Type} {P : α → valuation_ring_structure A (RingHom.id K)}

theorem dense_sections_polynomial_vanishing (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).additive_spec_hom_left_component ⁻¹ᵁ O)
    {O : A.X.left.Opens} {n : ℕ} {s : Fin n → Γ(A.X.left, O)} {c : Fin n → ℂ}
    (h : ∀ j, ⊤ ≤ (P j).additive_spec_hom_left_component ⁻¹ᵁ O → ∑ k, c k * σ (ev (P j).additive_spec_hom_left_component O (s k)) = 0) {Q : valuation_ring_structure A σ} (hQ : ⊤ ≤ Q.additive_spec_hom_left_component ⁻¹ᵁ O) :
    ∑ k, c k * ev Q.additive_spec_hom_left_component O (s k) = 0 := by
  refine (lattice_reindexing_linear_maps.K.ring_hom_row_transfer.linear_independence_transfer_ring_hom_row_transfer σ _ (fun k j => ev (P j).additive_spec_hom_left_component O (s k)) _).2 (fun x hx => by_contra fun ne => ?_) c h
  have value {R : Type} [Field R] {i : K →+* R} (Q : valuation_ring_structure A i) (hQ : ⊤ ≤ Q.additive_spec_hom_left_component ⁻¹ᵁ O) : ev Q.additive_spec_hom_left_component O
      (∑ k, A.X.hom.appLE ⊤ O le_top ((Scheme.ΓSpecIso (.of K)).inv (x k)) * s k) =
        ∑ k, i (x k) * ev Q.additive_spec_hom_left_component O (s k) := by
    rw [ev_eq_z hQ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← ev_eq_z hQ, ← ev_eq_z hQ, ← scheme_section_evaluation.ev_spec_iso_inv_eq_ring_hom i, ← show Q.additive_spec_hom_left_component ≫ A.X.hom = spec_map_of_ring_hom_abelian_variety_classification i from Over.w Q.hom]
    exact congrArg (· * _) (scheme_section_evaluation.pull_eval_commute hQ A.X.hom (U := ⊤) le_top _)
  obtain ⟨j, hj⟩ := dense (A.X.left.basicOpen _)
    ⟨Q.additive_spec_hom_left_component default, (ev_nonzero hQ _).2 ((value Q hQ).trans_ne ne) (Set.mem_univ default)⟩
  have hj' : ⊤ ≤ (P j).additive_spec_hom_left_component ⁻¹ᵁ O := fun y m => A.X.left.basicOpen_le _ (hj m)
  exact (ev_nonzero hj' _).1 hj ((value _ hj').trans (hx j hj'))

theorem homogeneous_polynomial_vanishing_spread [NumberField K] {g n : ℕ} {U : A.X.left.Opens} {t : Fin g → Γ(A.X.left, U)}
    {u : (Fin g → ℂ) →+ valuation_ring_structure A σ} (hu : schematization_data t u) {L ι : Type} [Field L] [NumberField L] [Fintype ι] (i : L →+* ℂ)
    {f : (Fin g → ℂ) → ι → ℂ} (hf : Differentiable ℂ f) (ne : ∀ z, f z ≠ 0)
    (fixed : ∀ (τ : RingAut ℂ) z, (∀ x, τ (i x) = i x) → spec_map_of_ring_hom_abelian_variety_classification (τ : ℂ →+* ℂ) ≫ (u z).additive_spec_hom_left_component = (u z).additive_spec_hom_left_component →
      ∀ b c, τ (f z c / f z b) = f z c / f z b)
    (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).additive_spec_hom_left_component ⁻¹ᵁ O) {z : α → Fin g → ℂ}
    (hz : ∀ j, (u (z j)).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification σ ≫ (P j).additive_spec_hom_left_component) {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j, eval (f (z j)) Q = 0) (w : Fin g → ℂ) : eval (f w) Q = 0 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (ne 0)
  choose m a W s W₀ hs using fun c => ratio_of_differentiable_functions_is_algebraic hu i (differentiable_pi.1 hf c)
    (differentiable_pi.1 hf b) (Function.ne_iff.2 ⟨0, hb⟩) fun τ z p q => fixed τ z p q b c
  let O : A.X.left.Opens := ⟨⋂ c, W c, isOpen_iInter_of_finite fun c => (W c).isOpen⟩
  have le (c) : O ≤ W c := Set.iInter_subset (fun c => (W c : Set A.X.left)) c
  have h_valuation_subring_6 : (O : Set A.X.left).Nonempty := ⟨genericPoint _, Set.mem_iInter.2 fun c =>
    ((genericPoint_spec _).mem_open_set_iff (W c).isOpen).2 ((W₀ c).elim fun v => ⟨v.1, trivial, v.2⟩)⟩
  let E : Γ(A.X.left, O) →+* {z // ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ O} → ℂ := RingHom.pi fun z => (scheme_morphism_to_affine_chart _ z.2).hom
  let r (c) := ∑ k, i (a c k) • E (A.X.left.presheaf.map (homOfLE (le c)).op (s c k))
  have hr (z : {z // ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ O}) : f z = f z b • fun c => r c z := _root_.funext fun c =>
    (hs c z fun y m => le c (z.2 m)).trans (congrArg _ (Eq.symm ((Finset.sum_apply ..).trans
      (Finset.sum_congr rfl fun k _ => congrArg (i (a c k) * ·) ((ev_eq_z z.2 _).symm.trans (ev_restrict_compatible (le c) z.2 _))))))
  have mem : aeval r Q ∈ Algebra.adjoin ℂ (MonoidHom.mrange E : Set _) :=
    eval₂_mem (fun _ _ => algebraMap_mem _ _) fun c =>
      sum_mem fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, rfl⟩)) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  obtain ⟨l, c, v, e⟩ := Submodule.mem_span_set'.1 mem
  choose s' hs' using fun k => (v k).2
  have value (z : {z // ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ O}) : eval (f z) Q = f z b ^ n * ∑ k, c k * ev (u z).additive_spec_hom_left_component O (s' k) := by
    refine (congrArg (eval · Q) (hr z)).trans ((eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ _ _).trans (congrArg _ ?_))
    refine (comp_aeval_apply r (Pi.evalAlgHom ℂ _ z) Q).symm.trans ?_
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun k _ => congrArg (c k * ·) ((congrFun (hs' k) z).symm.trans (ev_eq_z z.2 _).symm)
  refine (isClosed_eq ((continuous_eval Q).comp hf.continuous) continuous_const).closure_subset
    (mem_closure_iff_frequently.2 ((group_action_lifting.T.limit_top_le_preimage_opens hu h_valuation_subring_6 w).mono fun y hy => (value ⟨y, hy⟩).trans ?_))
  rw [dense_sections_polynomial_vanishing dense (fun j hj => ?_) hy, mul_zero]
  obtain ⟨p, q⟩ := affine_scheme_evaluation.ev_naturality_x hj σ
  rw [← hz] at p q
  simpa only [q] using (mul_eq_zero.1 ((value ⟨_, p⟩).symm.trans (zero j))).resolve_left
    (pow_ne_zero n (left_ne_zero_of_smul ((hr ⟨_, p⟩).symm.trans_ne (ne _))))

end matrix_quadratic_forms_2
