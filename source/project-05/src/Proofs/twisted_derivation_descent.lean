module
public import Proofs.valuation_dominance_properties
public import Proofs.derivation_scaling_property_2
public import Proofs.valuation_subring_lift_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.twisted_derivations
open Module MvPolynomial

def twist_derivation {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L) :
    Derivation E L L where
  toFun x := τ.symm (D (τ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [D.map_smul, map_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (D (τ (x * y))) = x * τ.symm (D (τ y)) + y * τ.symm (D (τ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem twist_derivation_apply {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (x : L) : twist_derivation τ D x = τ.symm (D (τ x)) := rfl

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_alg_hom_commute {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem twisted_derivation_sum_identity (ω : gluing_data_structure_derivation_height_main ρ) {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (o : Fin (r + 1)) (z : Fin (r + 1) → L) (i : Fin p) :
    ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o (fun l => τ (z l)) D = τ (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o z (twist_derivation τ D)) := by
  simp only [map_sum, map_smul, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_mul, twist_derivation_apply, AlgEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (· * D (τ (z l))) (aeval_alg_hom_commute ((τ : L →ₐ[E] L).restrictScalars k) z (ω.c a o l))

theorem twisted_derivation_transfer (ω : gluing_data_structure_derivation_height_main ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [Algebra K L] [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) {orthogonal_pair_l o' : Fin (r + 1)}
    {x : Fin (r + 1) → K} {η : Fin (r + 1) → L}
    (hη : ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' η D =
        ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (η l) = 0))
    (τ : L ≃ₐ[E] L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L z) (D : Derivation E L L) :
    (∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' (fun l => τ (η l)) D =
        ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (τ (η l)) = 0) := by
  have hx : ∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) D =
      τ (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) (twist_derivation τ D)) := fun i => by
    have := twisted_derivation_sum_identity ω lam τ D orthogonal_pair_l (fun l => algebraMap K L (x l)) i
    simp only [hτ] at this
    exact this
  obtain ⟨h1, h2⟩ := hη (twist_derivation τ D)
  refine ⟨fun i => ?_, fun h l => ?_⟩
  · rw [twisted_derivation_sum_identity ω lam τ D o' η i, h1 i, hx i]
  · have h0 : ∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) (twist_derivation τ D) = 0 := fun i => by
      have := hx i
      rw [h i] at this
      exact (map_eq_zero_iff _ τ.injective).1 this.symm
    have := h2 h0 l
    rw [twist_derivation_apply, map_eq_zero_iff _ τ.symm.injective] at this
    exact this

theorem derivation_algebra_map_commute (ω : gluing_data_structure_derivation_height_main ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra E K] [Algebra E L] [Algebra K L] [IsScalarTower k K L] [IsScalarTower E K L] {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → K) (D : K → K) (D' : L → L)
    (h : ∀ f, D' (algebraMap K L f) = algebraMap K L (D f)) (i : Fin p) :
    algebraMap K L (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o z D) = ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o (fun l => algebraMap K L (z l)) D' := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E K L,
    derivation_decomposition.evaluation_agrees_with_map_on_stalk ω _ o z D D' h]

theorem descent_to_subfield [CharZero k] (hρ : aeval_scaling_coefficients ρ) {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data)
    (homogeneous_submodule_as_span : ω.derivation_vanishing_property_good_points_derivations) (hIS : def_main_prop_9)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    [IsScalarTower k C K]
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) {orthogonal_pair_l : Fin (r + 1)} {x : Fin (r + 1) → K}
    (hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l x v = 0) (c : K)
    {h_compat_residue : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.base_point_condition h_compat_residue η)
    (h_eta_cond : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ c, algebraMap E (AlgebraicClosure K) c ∈ O) →
      (∀ l, algebraMap K (AlgebraicClosure K) (x l) ∈ O) → (algebraMap K (AlgebraicClosure K) c)⁻¹ ∈ O →
        ∀ l, η l ∈ O)
    (generic_point_support : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_compat_residue η D =
        ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.base_point_condition o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' y D') = n • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l x D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x l ∈ O) → c⁻¹ ∈ O →
        minimal_at_v ω.Λ O fun l => algebraMap C K (y l) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.base_point_condition h_compat_residue η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := aeval_alg_hom_commute (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hη₁.2.2
    ⟨h_compat_residue, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := derivation_decomposition.norm_decomposition_over_embeddings hρ G (C := K) (P₁ : G.pointed_stalk_hom K₁)
  obtain ⟨o', adjoined_root, y_hyp, q_in_witt_ideal⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (Q : ω.pointed_stalk_hom K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ h_quaternion_member tau_property using hτ
  have hconj := fun σ D => twisted_derivation_transfer ω lam generic_point_support (τ σ) (h_quaternion_member σ) D
  have height_bound_6 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).compatibility_condition_extension_data_boundedness fun l => τ σ (η l) := fun σ => by
    have h := G.base_change_map_ideal_hom_spec hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => tau_property σ l
    rwa [e] at h
  have eventually_near_zero : ∀ σ : K₁ →ₐ[K] L, ω.base_point_condition h_compat_residue fun l => τ σ (η l) := fun σ =>
    derivation_decomposition.algebra_map_preserves_order (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have group_convolution_form : ∀ (def_weighted_class : Derivation E L L) a, ω.gen_element_of_index_schanuel_main_existence a o' (fun l => algebraMap K L (adjoined_root l)) def_weighted_class =
      ∑ σ : K₁ →ₐ[K] L, ω.gen_element_of_index_schanuel_main_existence a h_compat_residue (fun l => τ σ (η l)) def_weighted_class := by
    intro def_weighted_class a
    have h1 := G.p_map_decomposition hρ a (def_weighted_class.restrictScalars k) (G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k K L) q_in_witt_ideal)
      (derivation_decomposition.algebra_map_preserves_order _ y_hyp)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.p_map_decomposition hρ a (def_weighted_class.restrictScalars k) (height_bound_6 σ) (eventually_near_zero σ)
  have hsum : ∀ (def_weighted_class : Derivation E L L) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' (fun l => algebraMap K L (adjoined_root l)) def_weighted_class =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) def_weighted_class := by
    intro def_weighted_class i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_compat_residue (fun l => τ σ (η l)) def_weighted_class := by
          simp only [group_convolution_form, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) def_weighted_class :=
          Finset.sum_congr rfl fun σ _ => (hconj σ def_weighted_class).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  have h_c_exists : ∀ l, adjoined_root l ∈ (algebraMap C K).range := by
    intro l
    refine hC _ fun v => ?_
    obtain ⟨omega_element_up_component, h_minimal_norm_2⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := E) (C := K) (K := L) (v.restrictScalars E)
    have hvx : ∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) omega_element_up_component = 0 := fun i => by
      rw [← derivation_algebra_map_commute ω lam orthogonal_pair_l x v omega_element_up_component h_minimal_norm_2 i, hxv v i, map_zero]
    have complex_sign_to_zmod2 : ∀ a, ω.gen_element_of_index_schanuel_main_existence a o' adjoined_root v = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← derivation_decomposition.evaluation_agrees_with_map_on_stalk ω a o' adjoined_root v omega_element_up_component h_minimal_norm_2, group_convolution_form omega_element_up_component a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ omega_element_up_component).2 hvx l, mul_zero]
    exact homogeneous_submodule_as_span K o' adjoined_root y_hyp (v.restrictScalars k) complex_sign_to_zmod2 l
  choose y hy using h_c_exists
  have h_eval_pair : (fun l => algebraMap C K (y l)) = adjoined_root := funext hy
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', y, Fintype.card_pos, ⟨y_hyp.1, ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact (algebraMap C K).injective (by rw [map_one, hy]; exact y_hyp.2.1)
  · have e := aeval_alg_hom_commute (IsScalarTower.toAlgHom k C K) y (ρ i)
    refine (map_eq_zero_iff (algebraMap C K) (algebraMap C K).injective).1 (e.symm.trans ?_)
    exact (congrArg (fun z => aeval z (ρ i)) h_eval_pair).trans (y_hyp.2.2 i)
  · intro D D' h_eq_13 i
    obtain ⟨def_weighted_class, hDL⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    have e1 : algebraMap C K (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' y D') =
        ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' (fun l => algebraMap C K (y l)) D :=
      derivation_algebra_map_commute ω lam o' y D' D h_eq_13 i
    rw [e1, h_eval_pair, derivation_algebra_map_commute ω lam o' adjoined_root D def_weighted_class hDL i, hsum def_weighted_class i, map_nsmul,
      derivation_algebra_map_commute ω lam orthogonal_pair_l x D def_weighted_class hDL i]
  · intro O hE h_x_ne_zero hc
    obtain ⟨O', h_comap_bound⟩ := valuation_subring_lift_exists (L := L) O
    have hmem : ∀ z : K, z ∈ O → algebraMap K L z ∈ O' := fun z hz => by
      rw [← h_comap_bound] at hz
      exact ValuationSubring.mem_comap.1 hz
    obtain ⟨T, hT⟩ := hIS k r ι ρ hρ ω G
    obtain ⟨H, hH⟩ := hT L O' fun t _ => by
      rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k E K]
      exact hmem _ (hE _)
    have h_map_gal_restriction : ∀ σ : K₁ →ₐ[K] L, G.map hρ (σ.restrictScalars k) P₁ ∈ H := by
      intro σ
      refine (hH _ _ (height_bound_6 σ)).2 ⟨h_compat_residue, hη.1, ?_, fun l => ?_⟩
      · rw [(eventually_near_zero σ).2.1]; exact one_ne_zero
      · rw [(eventually_near_zero σ).2.1, div_one]
        have := h_eta_cond (O'.comap ((τ σ : L →ₐ[E] L) : L →+* L)) (fun c => ?_) (fun l => ?_) ?_ l
        · exact ValuationSubring.mem_comap.1 this
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap E L c) ∈ O'
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E K L]
          exact hmem _ (hE c)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L (x l)) ∈ O'
          rw [h_quaternion_member]
          exact hmem _ (h_x_ne_zero l)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L c)⁻¹ ∈ O'
          rw [map_inv₀, h_quaternion_member, ← map_inv₀]
          exact hmem _ hc
    have h_height_bound_13 : G.map hρ (IsScalarTower.toAlgHom k K L) Q ∈ H := by
      rw [hQ]
      exact H.sum_mem fun σ _ => h_map_gal_restriction σ
    obtain ⟨b, hb, corollary_Q, hbl⟩ := (hH _ _ (G.base_change_map_ideal_hom_spec hρ _ q_in_witt_ideal)).1 h_height_bound_13
    rw [h_eval_pair]
    refine ⟨b, hb, fun h => corollary_Q (by simp [h]), fun l => ?_⟩
    have := hbl l
    rw [← h_comap_bound, ValuationSubring.mem_comap, map_div₀]
    exact this

end valuation_height_bounds_4.derivation_height_main.twisted_derivations
