module
public import Proofs.derivation_dependence_chart
public import Proofs.transcendence_degree_bound_3
public import Proofs.tensor_domain_over_alg_closed

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.chart_compatible_derivations
open MvPolynomial TensorProduct

namespace quotient_map_properties

theorem simultaneous_automorphism_extension (k E K₀ K : Type) [Field k] [Field E] [IsAlgClosed E] [Field K₀] [Field K]
    [Algebra k E] [Algebra E K₀] [Algebra E K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (i' : K →ₐ[E] K₂), ∀ (g₀ : K₀ ≃ₐ[E] K₀) (g : K ≃ₐ[E] K),
        ∃ σ : K₂ →ₐ[E] K₂, (∀ x, σ (i x) = i (g₀ x)) ∧ ∀ y, σ (i' y) = i' (g y) := by
  haveI := tensor_product_transcendence_degree.tensor_product_of_fields_is_domain (E := E) (A := K₀) (B := K)
  letI : Algebra k (FractionRing (K₀ ⊗[E] K)) :=
    ((algebraMap E (FractionRing (K₀ ⊗[E] K))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K₀ ⊗[E] K), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K₀ →ₐ[E] K₀ ⊗[E] K),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K →ₐ[E] K₀ ⊗[E] K),
    fun g₀ g => ?_⟩
  let e : K₀ ⊗[E] K ≃ₐ[E] K₀ ⊗[E] K := Algebra.TensorProduct.congr g₀ g
  let σ : FractionRing (K₀ ⊗[E] K) ≃+* FractionRing (K₀ ⊗[E] K) :=
    IsFractionRing.ringEquivOfRingEquiv (e : K₀ ⊗[E] K ≃+* K₀ ⊗[E] K)
  have hσ : ∀ t, σ (algebraMap (K₀ ⊗[E] K) _ t) = algebraMap _ (FractionRing (K₀ ⊗[E] K)) (e t) := fun t =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ t
  refine ⟨{ (σ : FractionRing (K₀ ⊗[E] K) →+* FractionRing (K₀ ⊗[E] K)) with
    commutes' := fun c => ?_ }, fun x => ?_, fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_apply E (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K))]
    show σ _ = _
    rw [hσ, e.commutes]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (x ⊗ₜ[E] (1 : K))) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) (g₀ x ⊗ₜ[E] (1 : K))
    rw [hσ]
    simp [e]
  · change σ (algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] y)) = algebraMap (K₀ ⊗[E] K) (FractionRing (K₀ ⊗[E] K)) ((1 : K₀) ⊗ₜ[E] g y)
    rw [hσ]
    simp [e]

theorem ideal_sheaf_cross_expression {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : κ → ι → F) (u : ι → F) (h : ∀ β : ι → F, (∀ k, ∑ j, β j * A k j = 0) → ∑ j, β j * u j = 0) :
    ∃ ℓ : κ → F, ∀ j, u j = ∑ k, ℓ k * A k j := by
  let f : (ι → F) →ₗ[F] (κ → F) := LinearMap.pi fun k => ∑ j, A k j • LinearMap.proj j
  let g : Module.Dual F (ι → F) := ∑ j, u j • LinearMap.proj j
  have hf : ∀ β k, f β k = ∑ j, β j * A k j := fun β k => by
    simp [f, LinearMap.sum_apply, mul_comm]
  have hg : ∀ β, g β = ∑ j, β j * u j := fun β => by
    simp [g, LinearMap.sum_apply, mul_comm]
  have hmem : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro β hβ
    rw [hg]
    exact h β fun k => by rw [← hf]; exact congrFun (LinearMap.mem_ker.1 hβ) k
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨fun k => φ (Pi.single k 1), fun j => ?_⟩
  have h1 : g (Pi.single j 1) = φ (f (Pi.single j 1)) := by rw [← hφ]; rfl
  have h2 : f (Pi.single j 1) = ∑ k, A k j • Pi.single k 1 := by
    funext k'
    rw [hf]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hg, h2, map_sum] at h1
  simpa [Pi.single_apply, mul_comm] using h1

theorem derivation_power_series_formula {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L]
    [Algebra E M] (i : L →ₐ[E] M) {n : ℕ} {t : Fin n → L} (ht : IsTranscendenceBasis E t)
    (v : Fin n → Derivation E L L) (frame_derivative_formula : ∀ a b, v a (t b) = if a = b then 1 else 0) (D : Derivation E M M)
    (f : L) : D (i f) = ∑ a, D (i (t a)) * i (v a f) := by
  letI : Algebra L M := i.toRingHom.toAlgebra
  haveI : IsScalarTower E L M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  exact tensor_product_transcendence_degree.derivation_algebra_map_expansion ht v frame_derivative_formula D f

end quotient_map_properties

namespace quotient_map_properties

theorem derivation_sum_linearity {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ} (β : Fin n → L)
    (v : Fin n → Derivation E L L) (x : L) : (∑ m, β m • v m) x = ∑ m, β m * v m x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := L) (M := L)) (fun m => β m • v m)
    Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem span_annihilation_preservation {E M ι : Type} [Field E] [Field M] [Algebra E M] {g : ℕ} (lam : Fin g → E)
    (w : ι → Fin g → M) (hw : ∀ j, ∑ a, lam a • w j a = 0) {x : Fin g → M}
    (hx : x ∈ Submodule.span M (Set.range w)) : ∑ a, lam a • x a = 0 := by
  let φ : (Fin g → M) →ₗ[M] M := ∑ a, algebraMap E M (lam a) • LinearMap.proj a
  have hφ : ∀ z, φ z = ∑ a, lam a • z a := fun z => by
    simp [φ, LinearMap.sum_apply, Algebra.smul_def]
  have hle : Submodule.span M (Set.range w) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact LinearMap.mem_ker.2 ((hφ _).trans (hw j)))
  exact (hφ x).symm.trans (LinearMap.mem_ker.1 (hle hx))

end quotient_map_properties

variable (S : number_field_setup) {K K₀ K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

namespace quotient_map_properties

theorem derivation_commutation_with_embedding (i : K₀ →ₐ[S.E] K₂) {n : ℕ} {t : Fin n → K₀} (ht : IsTranscendenceBasis S.E t)
    (v : Fin n → Derivation S.E K₀ K₀) (frame_derivative_formula : ∀ a b, v a (t b) = if a = b then 1 else 0)
    (D : Derivation S.E K₂ K₂) (P : S.G.pointed_stalk_hom K₀) (a : Fin S.ω.g) :
    S.derivation_component D (S.G.map S.homogeneous (i.restrictScalars S.k) P) a =
      ∑ m, D (i (t m)) * i (S.derivation_component (v m) P a) := by
  obtain ⟨o, x, ho, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  have fiber_card_bound_2 : S.ω.base_point_condition o fun l => (i.restrictScalars S.k) (x l) :=
    ⟨ho.1, show i (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [tensor_product_transcendence_degree.aeval_alg_hom_commute, ho.2.2 j, map_zero]⟩
  simp only [number_field_setup.derivation_component]
  rw [S.G.p_map_decomposition S.homogeneous a _ (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hx) fiber_card_bound_2]
  have hv' : ∀ m, S.G.submodule_2 S.homogeneous a ((v m).restrictScalars S.k) P =
      S.ω.gen_element_of_index_schanuel_main_existence a o x ((v m).restrictScalars S.k) := fun m => S.G.p_map_decomposition S.homogeneous a _ hx ho
  simp only [hv', gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.restrictScalars_apply, tensor_product_transcendence_degree.aeval_alg_hom_commute,
    AlgHom.restrictScalars_apply]
  have hD : ∀ l, D (i (x l)) = ∑ m, D (i (t m)) * i (v m (x l)) := fun l =>
    derivation_power_series_formula i ht v frame_derivative_formula D (x l)
  simp only [hD, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (aeval fun l => i (x l)) (S.ω.c a o l) = i (aeval x (S.ω.c a o l)) from
    tensor_product_transcendence_degree.aeval_alg_hom_commute (i.restrictScalars S.k) x _]
  ring

end quotient_map_properties

namespace quotient_map_properties

theorem const_element_mapping_trivial {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (f : K₀ →ₐ[S.E] L) (c : S.G.pointed_stalk_hom S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K₀ c) = S.const L c := by
  unfold number_field_setup.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.map_map_composition_hahn_series_coefficients_and_embeddings, e]

theorem vanishes_on_support_implies_zero (Y : S.G.pointed_stalk_hom K) (h_le_y_prime : S.structure_equivalence_section_bundle_quotient Y Y) (Z : S.G.pointed_stalk_hom K₀) (morphism_evaluation_at_points : S.is_denominator Z) {c : K₀}
    (hc : ∀ D : Derivation S.E K₀ K₀, derivation_condition_closure S Y D Z → D c = 0) (i : K₀ →ₐ[S.E] K₂) (i' : K →ₐ[S.E] K₂)
    (D : Derivation S.E K₂ K₂)
    (hD : S.derivation_component D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) =
      S.derivation_component D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)) : D (i c) = 0 := by
  classical
  obtain ⟨o, ζ, ho, hζ, htop⟩ := morphism_evaluation_at_points
  obtain ⟨n, t, ht⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (E := S.E) (C := K₀) (K := K₀) htop
  obtain ⟨bv, hbv⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := S.E) (C := K₀) (K := K₀) ht
  obtain ⟨nilpotent_part_in_domain, p, e, lam, -, hNe, is_homogeneous_2⟩ := S.derivation_linear_independent_basis Y
  have he : ∀ j, ∃ D' : Derivation S.E K K, S.derivation_component D' Y = fun a => algebraMap S.E K (e j a) :=
    fun j => (hNe (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have h_forall_k : ∀ k (w : Fin S.ω.g → S.E),
      (∃ D' : Derivation S.E K K, S.derivation_component D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, lam k a * w a = 0 := by
    intro k w hw
    have h1 := (is_homogeneous_2 S.E w).2 (by simpa using (hNe w).1 hw) k
    simpa [smul_eq_mul] using h1
  have hY' : ∀ h_poly_witness : Fin S.ω.g → S.E, (∀ w : Fin S.ω.g → S.E,
      (∃ D' : Derivation S.E K K, S.derivation_component D' Y = fun a => algebraMap S.E K (w a)) → ∑ a, h_poly_witness a * w a = 0) →
      ∑ a, h_poly_witness a • S.derivation_component D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y) a = 0 := by
    intro h_poly_witness h_norm_pos_2
    have hmem := (S.derivation_span_characterization i' (fun _ : Unit => Y)
      (fun _ => S.derivation_component D (S.G.map S.homogeneous (i'.restrictScalars S.k) Y))).1 ⟨D, fun _ => rfl⟩
    have tau_maps_into_o := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := K₂) (φ := fun _ : Unit => Fin S.ω.g → K₂) ()) hmem
    rw [Submodule.map_span, ← Set.range_comp] at tau_maps_into_o
    refine span_annihilation_preservation h_poly_witness _ (fun D' => ?_) tau_maps_into_o
    simp only [Function.comp_apply, LinearMap.proj_apply]
    rw [show ∑ a, h_poly_witness a • i' (S.derivation_component D' Y a) = i' (∑ a, h_poly_witness a • S.derivation_component D' Y a) by
      simp [map_sum, map_smul], h_le_y_prime h_poly_witness h_norm_pos_2 D', map_zero]
  have hZ' : ∀ k, ∑ a, lam k a • S.derivation_component D (S.G.map S.homogeneous (i.restrictScalars S.k) Z) a = 0 :=
    fun k => by rw [hD]; exact hY' (lam k) (h_forall_k k)
  have h_tuple_eq_2 : ∀ (β : Fin n → K₀) a, S.derivation_component (∑ m, β m • bv m) Z a = ∑ m, β m * S.derivation_component (bv m) Z a := by
    intro β a
    simp only [number_field_setup.derivation_component]
    rw [S.G.p_map_decomposition S.homogeneous a _ hζ ho]
    have hv' : ∀ m, S.G.submodule_2 S.homogeneous a ((bv m).restrictScalars S.k) Z =
        S.ω.gen_element_of_index_schanuel_main_existence a o ζ ((bv m).restrictScalars S.k) := fun m => S.G.p_map_decomposition S.homogeneous a _ hζ ho
    simp only [hv', gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.restrictScalars_apply, derivation_sum_linearity, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  set A : Fin p → Fin n → K₀ := fun k m => ∑ a, lam k a • S.derivation_component (bv m) Z a
  have height_bound_bilinear : ∀ β : Fin n → K₀, (∀ k, ∑ m, β m * A k m = 0) → ∑ m, β m * bv m c = 0 := by
    intro β hβ
    have alg_hom_result : derivation_condition_closure S Y (∑ m, β m • bv m) Z := by
      intro h_poly_witness h_norm_pos_2
      have homogeneous_submodule_as_span : S.derivation_component (∑ m, β m • bv m) Z ∈
          Submodule.span K₀ (Set.range fun j a => algebraMap S.E K₀ (e j a)) := by
        refine (is_homogeneous_2 K₀ _).1 fun k => ?_
        rw [← hβ k]
        simp only [h_tuple_eq_2, A, Finset.smul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm]
      refine span_annihilation_preservation h_poly_witness _ (fun j => ?_) homogeneous_submodule_as_span
      rw [show ∑ a, h_poly_witness a • algebraMap S.E K₀ (e j a) = algebraMap S.E K₀ (∑ a, h_poly_witness a * e j a) by
        simp [map_sum, Algebra.smul_def], h_norm_pos_2 (e j) (he j), map_zero]
    have h1 := hc _ alg_hom_result
    rwa [derivation_sum_linearity] at h1
  obtain ⟨ℓ, hℓ⟩ := ideal_sheaf_cross_expression A (fun m => bv m c) height_bound_bilinear
  have hk : ∀ k, ∑ m, D (i (t m)) * i (A k m) = 0 := by
    intro k
    rw [← hZ' k]
    simp only [derivation_commutation_with_embedding S i ht (fun m => bv m) hbv D Z, A, map_sum, map_smul, Finset.smul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm]
  rw [derivation_power_series_formula i ht (fun m => bv m) hbv D c]
  calc ∑ m, D (i (t m)) * i (bv m c) = ∑ m, D (i (t m)) * i (∑ k, ℓ k * A k m) :=
        Finset.sum_congr rfl fun m _ => by rw [← hℓ m]
    _ = ∑ k, i (ℓ k) * ∑ m, D (i (t m)) * i (A k m) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    _ = 0 := by simp [hk]

end quotient_map_properties

variable (S : number_field_setup) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem automorphism_fixes_invariant_element (Y : S.G.pointed_stalk_hom K) (hY : S.is_denominator Y) (h_le_y_prime : S.structure_equivalence_section_bundle_quotient Y Y) (S₀ : AddSubgroup (S.G.pointed_stalk_hom S.E))
    (norm_imag_bound : S.lifted_data_construction Y = S₀) (h_regulator_bound : divisible_subgroup S₀) (Z : S.G.pointed_stalk_hom K₀) (morphism_evaluation_at_points : S.is_denominator Z)
    (h_s_le_stab : S₀ ≤ S.stabilizer_subgroup_transcendence_setup Z) (Ψ : S.G.pointed_stalk_hom K₀) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K₀} (hy : Ψ.compatibility_condition_extension_data_boundedness y)
    (hb : y b = 1) (h_approx_growth : ∀ D : Derivation S.E K₀ K₀, derivation_condition_closure S Y D Z → ∀ l, D (y l) = 0)
    {s : S.G.pointed_stalk_hom S.E} (hs : s ∈ S₀) (f : K₀ ≃ₐ[S.E] K₀)
    (hf : S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ := by
  classical
  have hsY : ∀ s' ∈ S₀, s' ∈ S.stabilizer_subgroup_transcendence_setup Y := fun s' hs' => by
    rw [S.mem_iff_shift]
    intro p hp
    rw [norm_imag_bound] at hp ⊢
    exact S₀.add_mem hp hs'
  obtain ⟨h_eval_choice, obtained_fourth⟩ := number_field_setup.is_denominator.exists_aut_translating S morphism_evaluation_at_points
  obtain ⟨h_aut_translating, h_extra_11⟩ := number_field_setup.is_denominator.exists_aut_translating S hY
  obtain ⟨K₂, _, _, _, _, i, i', hσ⟩ := quotient_map_properties.simultaneous_automorphism_extension S.k S.E K₀ K
  set W := S.G.map S.homogeneous (i.restrictScalars S.k) Z - S.G.map S.homogeneous (i'.restrictScalars S.k) Y
    with hW
  obtain ⟨o', w, hwo, hw⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous W
  set F := IntermediateField.adjoin S.E (Set.range w)
  haveI : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap S.E F).injective
  have bounded_dependence_14 : ∀ s' (hs' : s' ∈ S₀), ∃ σ : K₂ →ₐ[S.E] K₂,
      (∀ x, σ (i x) = i (h_eval_choice (.ofAdd ⟨s', h_s_le_stab hs'⟩) x)) ∧ ∀ a ∈ F, σ a = a := by
    intro s' hs'
    obtain ⟨σ, hσi, h_sigma_result_3⟩ := hσ (h_eval_choice (.ofAdd ⟨s', h_s_le_stab hs'⟩)) (h_aut_translating (.ofAdd ⟨s', hsY s' hs'⟩))
    refine ⟨σ, hσi, ?_⟩
    have sigma_exists : S.G.map S.homogeneous (σ.restrictScalars S.k) W = W := by
      have e1 : (σ.restrictScalars S.k).comp (i.restrictScalars S.k) = (i.restrictScalars S.k).comp
          (((h_eval_choice (.ofAdd ⟨s', h_s_le_stab hs'⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
        AlgHom.ext hσi
      have e2 : (σ.restrictScalars S.k).comp (i'.restrictScalars S.k) = (i'.restrictScalars S.k).comp
          (((h_aut_translating (.ofAdd ⟨s', hsY s' hs'⟩) : K ≃ₐ[S.E] K) : K →ₐ[S.E] K).restrictScalars S.k) :=
        AlgHom.ext h_sigma_result_3
      rw [hW, map_sub, S.G.map_map_composition_hahn_series_coefficients_and_embeddings, S.G.map_map_composition_hahn_series_coefficients_and_embeddings, e1, e2, ← S.G.map_map_composition_hahn_series_coefficients_and_embeddings, ← S.G.map_map_composition_hahn_series_coefficients_and_embeddings, obtained_fourth, h_extra_11, map_add, map_add,
        quotient_map_properties.const_element_mapping_trivial, quotient_map_properties.const_element_mapping_trivial]
      abel
    have hfix : ∀ l, σ (w l) = w l := by
      have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous (σ.restrictScalars S.k) hw
      rw [sigma_exists] at h1
      obtain ⟨u, -, he⟩ := hw.kernel_eq_image_pi_smul h1
      have hu : u = 1 := by
        have := congrFun he o'
        simp only [hwo.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one, AlgHom.restrictScalars_apply] at this
        exact this.symm
      intro l
      have := congrFun he l
      simpa [hu] using this
    intro a ha
    have hle : Algebra.adjoin S.E (Set.range w) ≤ AlgHom.equalizer σ (AlgHom.id S.E K₂) :=
      Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hfix l
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have h₁ : σ a₁ = a₁ := hle ha₁
    have h₂ : σ a₂ = a₂ := hle ha₂
    rw [map_div₀, h₁, h₂]
  have hderiv : ∀ l, ∀ D : Derivation S.E K₂ K₂, (∀ a ∈ F, D a = 0) → D (i (y l)) = 0 := by
    intro l D hDF
    refine quotient_map_properties.vanishes_on_support_implies_zero S Y h_le_y_prime Z morphism_evaluation_at_points (fun D' hD' => h_approx_growth D' hD' l) i i' D ?_
    have h_w_nonneg : S.derivation_component D W = 0 := by
      funext a
      simp only [number_field_setup.derivation_component, Pi.zero_apply]
      rw [S.G.p_map_decomposition S.homogeneous a _ hw hwo]
      simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.restrictScalars_apply]
      exact Finset.sum_eq_zero fun l _ => by
        rw [hDF _ (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩), mul_zero]
    have hWY : W + S.G.map S.homogeneous (i'.restrictScalars S.k) Y = S.G.map S.homogeneous (i.restrictScalars S.k) Z :=
      by rw [hW]; exact sub_add_cancel _ _
    have h1 := extended_derivation_additive S D W (S.G.map S.homogeneous (i'.restrictScalars S.k) Y)
    rwa [hWY, h_w_nonneg, zero_add] at h1
  have of_add_eq : ∀ l s' (hs' : s' ∈ S₀), h_eval_choice (.ofAdd ⟨s', h_s_le_stab hs'⟩) (y l) = y l := by
    intro l
    obtain ⟨μ, hμ, h_mu_lt_norm⟩ : IsAlgebraic F (i (y l)) :=
      derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (E := F) (K := K₂) fun D =>
        hderiv l (D.restrictScalars S.E) fun a ha => D.map_algebraMap ⟨a, ha⟩
    let τ' : Multiplicative S₀ →* (K₀ ≃ₐ[S.E] K₀) :=
      h_eval_choice.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h_s_le_stab))
    have hroots : {θ : K₂ | Polynomial.aeval θ μ = 0}.Finite := by
      have hm : μ.map (algebraMap F K₂) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F K₂).injective).2 hμ
      refine ((μ.map (algebraMap F K₂)).roots.toFinset.finite_toSet).subset fun θ hθ => ?_
      simp only [Set.mem_setOf_eq] at hθ
      simp [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hθ]
    have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • y l).Finite := by
      refine (hroots.preimage i.injective.injOn).subset ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨σ, hσi, sigma_2⟩ := bounded_dependence_14 _ (Multiplicative.toAdd b).2
      show Polynomial.aeval (i (τ' b • y l)) μ = 0
      have hb : τ' b • y l = h_eval_choice (.ofAdd ⟨_, h_s_le_stab (Multiplicative.toAdd b).2⟩) (y l) := rfl
      let h_choose_12 : K₂ →ₐ[F] K₂ := { σ.toRingHom with commutes' := fun a => sigma_2 a a.2 }
      have h_involution : σ (i (y l)) = h_choose_12 (i (y l)) := rfl
      rw [hb, ← hσi, h_involution, Polynomial.aeval_algHom_apply, h_mu_lt_norm, map_zero]
    intro s' hs'
    exact divisible_subgroup.finite_place_eq_abs_norm h_regulator_bound τ' hfin (.ofAdd ⟨s', hs'⟩)
  have hfτ : (f : K₀ →ₐ[S.E] K₀) = (h_eval_choice (.ofAdd ⟨s, h_s_le_stab hs⟩) : K₀ →ₐ[S.E] K₀) :=
    number_field_setup.specialization_equivalence.is_denominator.separating_family_determines_hom S morphism_evaluation_at_points (by rw [hf, obtained_fourth])
  have hfy : (fun l => ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (y l)) = y := by
    funext l
    rw [AlgHom.restrictScalars_apply, hfτ]
    exact of_add_eq l s hs
  have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) hy
  rw [hfy] at h1
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h1 hy

end valuation_height_bounds_3.derivation_height_main.chart_compatible_derivations
