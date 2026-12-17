module
public import Proofs.alg_indep_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

namespace algebraicity_preservation_2

theorem interpolated_element_is_algebraic {τ K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (hx : bounded_dependence_with_constant g y x) : IsAlgebraic (gen y) x := by
  obtain ⟨H, hH, -, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hx
  by_contra hna
  have pred_trace : Transcendental (Algebra.adjoin ℚ (Set.range y)) x := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy x).2 pred_trace
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact house_zero_eq_zero_house_function_and_theta_polynomials)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

theorem ring_hom_preserves_algebraicity_algebraicity_preservation {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {F : IntermediateField ℚ A} {E : IntermediateField ℚ B} (h : ∀ y ∈ F, φ y ∈ E) {x : A}
    (hx : IsAlgebraic F x) : IsAlgebraic E (φ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : F →+* E :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hp, ?_⟩
  have hcomp : (algebraMap E B).comp ψ = φ.comp (algebraMap F A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx,
    map_zero]

def comap_to_intermediate_field {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end algebraicity_preservation_2

open algebraicity_preservation_2

theorem basis_extension_norm_control_instance_algebraic_independence_transfer_2 : algebraicity_preservation_2 := by
  intro trans indep sz_and_ratio_bounds h_cubic_diophantine_bound X g e τ _ S a K' _ _ _ x' hX hT ha heq hind htop hU cubic_diophantine_bound_for_helper_fn
  have hY : AlgebraicIndependent ℚ (restrict_to_U_or_T X S x') := indep X g τ S a K' x' hX hT ha heq hind
  have hu : AlgebraicIndependent ℚ (restrict_to_U S x') := hY.comp Sum.inl Sum.inl_injective
  have hconst : ∀ k, algebraMap X.K K' (X.c (X.j k)) = x' (.inl (a k)) := by
    intro k
    have h := heq (.inl (a k)) (by simp [free_variable_finset])
    simp only [constraint_polynomial_algebraic_independence_transfer_2, Sum.elim_inl] at h
    split_ifs at h with h1
    · have hk : h1.choose = k := a.injective h1.choose_spec
      rw [hk] at h
      simp [filtration_data_structure_submodule_filtration_floor_decomposition.y] at h
      exact (sub_eq_zero.1 h).symm
    all_goals exact absurd ⟨k, rfl⟩ h1
  refine trans K' (X.γ ⊕ S.γ) S.U S.T (extend_gamma_to_field X S x') (restrict_to_U S x') (restrict_to_T X S x') hY ?_ ?_ ?_
  · intro k
    exact IntermediateField.subset_adjoin _ _ ⟨.inr k, rfl⟩
  · rintro (k | j)
    · have hle : gen (X.c ∘ X.j) ≤ comap_to_intermediate_field (algebraMap X.K K') (gen (restrict_to_U S x')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨k', rfl⟩
        show algebraMap X.K K' (X.c (X.j k')) ∈ gen (restrict_to_U S x')
        rw [hconst]
        exact IntermediateField.subset_adjoin _ _ ⟨⟨a k', ha k'⟩, rfl⟩
      exact ring_hom_preserves_algebraicity_algebraicity_preservation (algebraMap X.K K') (fun y hy => hle hy) (sz_and_ratio_bounds X g hX k)
    · exact interpolated_element_is_algebraic hu (hU j)
  · let φ := algebraMap X.K K'
    let ι : Fin X.m ⊕ Fin X.s → S.U ⊕ S.T := Sum.elim (fun k => .inl ⟨a k, ha k⟩) fun i => .inr ⟨.inl i, hT i⟩
    have hι : Function.Injective ι := by
      rintro (k | i) (k' | i') h <;> simp [ι] at h ⊢
      all_goals exact h
    have iota_eq_self : ∀ t, restrict_to_U_or_T X S x' (ι t) = φ (X.y t) := by
      rintro (k | i)
      · simp [ι, restrict_to_U_or_T, restrict_to_U, filtration_data_structure_submodule_filtration_floor_decomposition.y, φ, hconst]
      · simp [ι, restrict_to_U_or_T, restrict_to_T, filtration_data_structure_submodule_filtration_floor_decomposition.y, φ]
    let M : Subfield K' := (algebraicClosure (gen (restrict_to_U_or_T X S x')) K').toSubfield
    have hmem : ∀ z, bounded_dependence_with_constant e (restrict_to_U_or_T X S x') z → z ∈ M := fun z hz =>
      mem_algebraicClosure_iff.2 (interpolated_element_is_algebraic hY hz)
    have hK : ∀ f : X.K, φ f ∈ M := by
      intro f
      have hle : gen (Sum.elim X.c X.w) ≤ comap_to_intermediate_field φ M := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        show φ (Sum.elim X.c X.w i) ∈ M
        refine mem_algebraicClosure_iff.2 (interpolated_element_is_algebraic (g := g) hY ?_)
        have hs : bounded_dependence_with_constant g X.y (Sum.elim X.c X.w i) := by
          rcases i with k | l
          · exact hX.size.1 k
          · exact hX.size.2.1 l
        exact h_cubic_diophantine_bound g g _ _ X.K K' φ ι X.y (restrict_to_U_or_T X S x') _ hι iota_eq_self le_rfl hs
      exact hle (hX.top ▸ IntermediateField.mem_top)
    have hN : IntermediateField.adjoin X.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact hmem _ (cubic_diophantine_bound_for_helper_fn l)
    intro z
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : z ∈ _))

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
