module
public import Proofs.product_formula_assembly

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.matrix_word_data
open main_implication_framework

section Subfield
variable {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {b : ℕ} (t : Fin b → K)

theorem adjoin_element_in_comap_subfield (k : Fin b) : t k ∈ adjoin_with_base κ t :=
  (le_sup_right : IntermediateField.adjoin ℚ (Set.range t) ≤ κ ⊔ IntermediateField.adjoin ℚ (Set.range t))
    (IntermediateField.subset_adjoin ℚ (Set.range t) (Set.mem_range_self k))

theorem adjoin_generators_is_top_adjoin_and_comap_field_properties :
    IntermediateField.adjoin (κ.comap (adjoin_with_base κ t).val)
      (Set.range fun k => (⟨t k, adjoin_element_in_comap_subfield κ t k⟩ : adjoin_with_base κ t)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  let κ' := κ.comap (adjoin_with_base κ t).val
  let R : Set (adjoin_with_base κ t) := Set.range fun k => (⟨t k, adjoin_element_in_comap_subfield κ t k⟩ : adjoin_with_base κ t)
  let S : IntermediateField ℚ K := ((IntermediateField.adjoin κ' R).restrictScalars ℚ).map (adjoin_with_base κ t).val
  have hle : adjoin_with_base κ t ≤ S := by
    refine sup_le (fun y hy => ?_) ?_
    · refine ⟨⟨y, (le_sup_left : κ ≤ adjoin_with_base κ t) hy⟩, ?_, rfl⟩
      exact (IntermediateField.adjoin κ' R).algebraMap_mem (⟨⟨y, (le_sup_left : κ ≤ adjoin_with_base κ t) hy⟩, hy⟩ : κ')
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨t k, adjoin_element_in_comap_subfield κ t k⟩, IntermediateField.subset_adjoin κ' R ⟨k, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have hxy : y = x := Subtype.ext hyx
  exact hxy ▸ hy

theorem algebraic_independence_preserved_under_comap (h : AlgebraicIndependent κ t) :
    AlgebraicIndependent (κ.comap (adjoin_with_base κ t).val)
      (fun k => (⟨t k, adjoin_element_in_comap_subfield κ t k⟩ : adjoin_with_base κ t)) := by
  let κ' := κ.comap (adjoin_with_base κ t).val
  let e : κ' →+* κ :=
    { toFun := fun c => ⟨c.1.1, c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : Function.Injective e := fun c c' hc => by
    have h' := congrArg Subtype.val hc
    exact Subtype.ext (Subtype.ext h')
  rw [algebraicIndependent_iff] at h ⊢
  have key : ∀ q : MvPolynomial (Fin b) κ', ((MvPolynomial.aeval
      (fun k => (⟨t k, adjoin_element_in_comap_subfield κ t k⟩ : adjoin_with_base κ t)) q : adjoin_with_base κ t) : K) =
        MvPolynomial.aeval t (MvPolynomial.map e q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
      rfl
    | add p q hp' hq' => simp only [map_add, IntermediateField.coe_add, hp', hq']
    | mul_X p n hp' => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, IntermediateField.coe_mul, hp']
  intro p hp
  have h0 : MvPolynomial.map e p = 0 := h _ (by rw [← key, hp]; rfl)
  exact MvPolynomial.map_injective e he (by rw [h0, map_zero])

end Subfield

end bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.matrix_word_data

namespace bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain
open NumberField Filter main_implication_framework finite_places_bijection matrix_word_data

theorem lift_preserves_finite_support_height_bound_main_assembly_and_implication_chain : sub_implication := by
  intro dual_exists_theorem deriv_compat gate 𝒮 X b t D hind hD 𝒯 h_tower_exists ε hε
  classical
  let A := adjoin_with_base X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, adjoin_element_in_comap_subfield X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := adjoin_generators_is_top_adjoin_and_comap_field_properties X.κ t
  have aeval_injective : AlgebraicIndependent κ' t' := algebraic_independence_preserved_under_comap X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (aeval_injective.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', h_dual_result, h_matrix_identity_2⟩ := dual_exists_theorem A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    deriv_compat A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨h_dual_result, h_matrix_identity_2⟩ hD
  have nonvanishing_log_representation : ∀ u : Fin b → A, ((wronskian_determinant_diophantine_approximation_framework_2_2 D' u : A) : X.K) = wronskian_determinant_diophantine_approximation_framework_2_2 D fun k => (u k : X.K) := by
    intro u
    unfold wronskian_determinant_diophantine_approximation_framework_2_2
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  let X' : structure_submodule_embedding_data 𝒮 :=
    { K := A, ι := X.ι.comp (A.val : A →+* X.K), κ := κ'
      mem_iff := fun x => X.mem_iff (x : X.K)
      surjective_cover := fun y hy => by
        obtain ⟨x, rfl⟩ := X.surjective_cover y hy
        exact ⟨⟨x, (le_sup_left : X.κ ≤ A) ((X.mem_iff x).2 hy)⟩, rfl⟩
      fg := ⟨(Finset.univ.image t'), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := h_dual_result, dual := h_matrix_identity_2 }
  let B := {τ // τ ∈ 𝒯.filter fun τ => wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0}
  let ξ : B → Fin b → A := fun β k => ⟨β.1 k, h_tower_exists β.1 (Finset.mem_filter.1 β.2).1 k⟩
  have hξ : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X'.D (ξ β) ≠ 0 := by
    intro β h
    have h' : ((wronskian_determinant_diophantine_approximation_framework_2_2 D' (ξ β) : A) : X.K) = 0 := by
      rw [show wronskian_determinant_diophantine_approximation_framework_2_2 D' (ξ β) = 0 from h]
      rfl
    rw [nonvanishing_log_representation] at h'
    exact (Finset.mem_filter.1 β.2).2 h'
  filter_upwards [gate 𝒮 X' B ξ hξ ε hε] with i hi
  intro τ hτ
  let c : Option Nat.Primes → B := fun w => ⟨τ w, Finset.mem_filter.2 (hτ w)⟩
  have e1 : ∀ w, X'.ι (wronskian_determinant_diophantine_approximation_framework_2_2 X'.D (ξ (c w))) = X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 D (τ w)) := fun w => by
    show X.ι ((wronskian_determinant_diophantine_approximation_framework_2_2 D' (ξ (c w)) : A) : X.K) = _
    rw [nonvanishing_log_representation]
  have e2 : ∀ w k, X'.ι (ξ (c w) k) = X.ι (τ w k) := fun _ _ => rfl
  have := hi c
  simp only [e1, e2] at this
  exact this

end bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain
