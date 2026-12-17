module
public import Proofs.geometric_height_statements
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open AlgebraicGeometry Module IsLocalRing bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace derivation_lifting_and_specialization

private theorem scheme_point_affine_cover {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem lift_derivation_along_injective_ring_map {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem derivation_fin_commutes_with_ring_map {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (derivative_product δ' u) = derivative_product δ fun i => ρ (u i) := by
  unfold derivative_product
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {K : Type} [CommRing K] (S : Subring K) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

private theorem det_submatrix_with_identity_rows {R : Type} [CommRing R] {m n : ℕ} (l : Fin m ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ a ∉ Set.range l, ∀ b, M a b = if a = b then 1 else 0) :
    M.det = (M.submatrix l l).det := by
  classical
  let e : Fin m ⊕ {a // a ∉ Set.range l} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range l))
  have he₁ : ∀ i, e (Sum.inl i) = l i := fun i => rfl
  have he₂ : ∀ c, e (Sum.inr c) = c.1 := fun c => rfl
  have h₂₁ : (M.submatrix e e).toBlocks₂₁ = 0 := by
    ext c j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, he₁, he₂,
      Matrix.zero_apply]
    simp only [hM c.1 c.2, ite_eq_right_iff]
    exact fun h => absurd ⟨j, h.symm⟩ c.2
  have h₂₂ : (M.submatrix e e).toBlocks₂₂ = 1 := by
    ext c c'
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, he₂, Matrix.one_apply,
      hM c.1 c.2, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (M.submatrix e e), h₂₁,
    h₂₂, Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero]
  rfl

private theorem specialization_from_valuation_subring {X : Scheme.{0}} [IsIntegral X] {x x' : X} (U : X.affineOpens)
    (hx : x ∈ U.1) (hx' : x' ∈ U.1) {O O' : ValuationSubring X.functionField} (hle : O' ≤ O)
    (hmax : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), O.valuation (algebraMap _ _ a) < 1)
    (hdom : valuation_dominance_condition_main_multivariable_approximation O' (algebraMap (X.presheaf.stalk x') X.functionField)) : x ⤳ x' := by
  rw [specializes_iff_forall_open]
  intro W hW h_w_4
  by_contra hxW
  obtain ⟨f, h_orthogonal_6, eval_extension⟩ := U.2.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x', h_w_4⟩ hx'
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have hxf : x ∉ X.basicOpen f := fun h => hxW (h_orthogonal_6 h)
  rw [Scheme.mem_basicOpen X f x hx] at hxf
  rw [Scheme.mem_basicOpen X f x' hx'] at eval_extension
  obtain ⟨e, he⟩ := eval_extension
  have hlt := hmax _ ((IsLocalRing.mem_maximalIdeal _).2 hxf)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx', ← he] at hlt
  set ρ := algebraMap (X.presheaf.stalk x') X.functionField
  have h0 : ρ e ≠ 0 := fun h => by
    have h1 := congrArg ρ e.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hinv : (ρ e)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  have frame_derivative_formula := (O.valuation_le_one_iff _).2 hinv
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at frame_derivative_formula
  exact not_le.2 hlt frame_derivative_formula

private theorem ideal_sheaf_data_specialization {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}
    {Y : V.X.IdealSheafData} {x x' : V.X} (h : x ⤳ x') {f : V.K} (hf : f ∈ stalk_ideal_membership Y x') :
    f ∈ stalk_ideal_membership Y x := by
  obtain ⟨U, hx'U, a, ha, rfl⟩ := hf
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hx'U
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, a, ha, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

private theorem exists_map_global {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}
    (kahler_diff_rank : Module.rank V.K Ω[V.K⁄k] = V.dim) (weight_decomposition_proximity_2 : exterior_power_kahler_relation) {x : V.X}
    {v : Fin V.dim → V.K} (hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (v l))
    (hypothesis_name : ∀ f, formally_rational_at_point x f → ∃ c : Fin V.dim → V.K, (∀ l, formally_rational_at_point x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (v l)) :
    ∃ d : Fin V.dim → Derivation k V.K V.K, (∀ i l, d l (v i) = if i = l then 1 else 0) ∧
      (∀ (c g : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
        ∑ i, c i • KaehlerDifferential.D k V.K (g i) → ∀ l, d l f = ∑ i, c i * d l (g i)) ∧
      (∀ l f, formally_rational_at_point x f → formally_rational_at_point x (d l f)) ∧ ∀ w, max_minors_matrix w = derivative_product d w • max_minors_matrix v := by
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq kahler_diff_rank
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat kahler_diff_rank
  have h_deformation : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (v l)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli h_deformation.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (v l) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  refine ⟨d, fun i l => ?_, fun c g f hf l => ?_, fun l f hf => ?_, fun w => ?_⟩
  · rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  · rw [hd, hf, map_sum]
    simp [hd]
  · obtain ⟨c, hc, hcf⟩ := hypothesis_name f hf
    have hdc : d l f = c l := by
      rw [hd, hcf]
      simp [← hb, Finsupp.single_apply]
    exact hdc ▸ hc l
  · obtain ⟨s, hs⟩ := weight_decomposition_proximity_2 k V.K V.K V.dim v (fun a => ⟨fun l => d l a, by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hd, ← hb]
      exact (b.sum_repr _).symm⟩) 1 (fun _ => 1) (fun _ => w)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.univ_unique, Finset.sum_singleton,
      one_smul] at hs
    have hL := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hs
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hL
    have frame_derivative_formula : (fun i => KaehlerDifferential.D k V.K (v i)) = ⇑b := funext fun i => (hb i).symm
    rw [frame_derivative_formula, b.det_self, smul_eq_mul, mul_one] at hL
    have det_ratio_eq : derivative_product d w = s := by
      rw [← hL, b.det_apply, derivative_product, ← Matrix.det_transpose]
      congr 1
    rw [det_ratio_eq]
    exact hs

private theorem nonempty_frame {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}
    (h_phi_3 : kaehler_differential_span_on_affine_open) (h_fourth_intro : local_ring_kahler_differentials) (h_hyp_2 : wronskian_injective_selection)
    (kahler_diff_rank : module_rank_equals_dimension) (weight_decomposition_proximity_2 : exterior_power_kahler_relation) {U : V.X.affineOpens} {s : ℕ}
    {t : Fin s → V.K} (ht : affine_open_spanning U t) {x x' : V.X} (hxU : x ∈ U.1) (hx'U : x' ∈ U.1)
    (h_is_closed_4 : IsClosed ({x'} : Set V.X)) {O O' : ValuationSubring V.K} (hle : O' ≤ O)
    (hdom : valuation_dominance_condition_main_multivariable_approximation O' (algebraMap (V.X.presheaf.stalk x') V.K))
    (hreg : ∀ f, formally_rational_at_point x f → f ∈ O) {η : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hη : has_exterior_form x η)
    {m : ℕ} {z : Fin m → V.X.presheaf.stalk x'} (hz : minimal_generators_mod_sq z) :
    ∃ (u : Fin V.dim → V.K) (σ : V.K) (l : Fin m ↪ Fin V.dim), σ ∈ O ∧ (∀ a, u a ∈ O) ∧
      (∀ a, u a ≠ 0) ∧ η = σ • max_minors_matrix u ∧ ∀ i, u (l i) = algebraMap _ V.K (z i) := by
  set ρ := algebraMap (V.X.presheaf.stalk x') V.K with h_rho_def_3
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x') V.K
  have h_comap_bound : ∀ f, formally_rational_at_point x' f → f ∈ O := fun f ⟨a, ha⟩ => ha ▸ hle (hdom.1 a)
  have h_formally_rational_2 : ∀ y ∈ U.1, ∀ j, formally_rational_at_point y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  obtain ⟨I, hli, hypothesis_name⟩ := h_phi_3 k V U s t x ht hxU
  obtain ⟨formal_derivative_of_bivariate_poly, -, -, h_global_map_3, global_map_exists⟩ := exists_map_global (kahler_diff_rank k V) weight_decomposition_proximity_2 hli hypothesis_name
  obtain ⟨T, c, w, hc, hw, rfl⟩ := hη
  have h_val_ge_one : ∑ a, c a • max_minors_matrix (w a) = (∑ a, c a * derivative_product formal_derivative_of_bivariate_poly (w a)) • max_minors_matrix (fun l => t (I l)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [global_map_exists (w a), smul_smul]
  have h_sum_mem_3 : ∑ a, c a * derivative_product formal_derivative_of_bivariate_poly (w a) ∈ O := sum_mem fun a _ =>
    mul_mem (hreg _ (hc a)) (det_mem_valuation_subring_intermediate_field_integral_subalgebra O.toSubring _ fun i j => hreg _ (h_global_map_3 _ _ (hw a i)))
  obtain ⟨I', h_ring_extension, h_comp_inl⟩ := h_phi_3 k V U s t x' ht hx'U
  obtain ⟨d, hdt, h_linear_map_2, h_global_map, diagonal_neg_x⟩ := exists_map_global (kahler_diff_rank k V) weight_decomposition_proximity_2 h_ring_extension h_comp_inl
  have hdt' : ∀ i l, d l (t (I' i)) = if i = l then 1 else 0 := hdt
  have hJx : derivative_product d (fun l => t (I l)) ∈ O :=
    det_mem_valuation_subring_intermediate_field_integral_subalgebra O.toSubring _ fun i j => h_comap_bound _ (h_global_map _ _ (h_formally_rational_2 x' hx'U _))
  choose d' hd' using fun l => lift_derivation_along_injective_ring_map ρ hρ (d l) fun a => h_global_map l _ ⟨a, rfl⟩
  choose y hy using fun i => h_formally_rational_2 x' hx'U (I' i)
  have h_directed : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt']
    split_ifs <;> simp
  obtain ⟨p, h_obtain_5, h_third_3⟩ := h_fourth_intro k V x' h_is_closed_4
  have hunit : IsUnit (derivative_product d' p) := by
    choose e he hed using fun i => h_third_3 (t (I' i)) (h_formally_rational_2 x' hx'U (I' i))
    choose e' coroot_commutes_with_other_e using fun i l => (he i l : ∃ a, ρ a = e i l)
    have height_bound_bilinear : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt' i j]
      exact (h_linear_map_2 (e i) (fun l => ρ (p l)) _ (hed i) j).symm
    have h_e_le_m : ρ ((Matrix.of e').det * derivative_product d' p) = 1 := by
      unfold derivative_product
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← coroot_commutes_with_other_e] at height_bound_bilinear
      exact height_bound_bilinear i j
    exact IsUnit.of_mul_eq_one_right _ (hρ (h_e_le_m.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := h_hyp_2 (V.X.presheaf.stalk x') V.dim m d' p z h_obtain_5 hunit hz
  let u' : Fin V.dim → V.X.presheaf.stalk x' := Function.extend l z y
  have h_extend_apply : ∀ i, u' (l i) = z i := fun i => l.injective.extend_apply z y i
  have extend_eq_y : ∀ a ∉ Set.range l, u' a = y a := fun a ha => Function.extend_apply' z y a ha
  have det_ratio_eq : derivative_product d' u' = derivative_product (d' ∘ l) z := by
    unfold derivative_product
    rw [det_submatrix_with_identity_rows l]
    · congr 1
      ext i j
      simp [Matrix.submatrix_apply, h_extend_apply]
    · intro a ha b
      simp only [Matrix.of_apply, extend_eq_y a ha, h_directed]
  have coeff_zero_nonzero : IsUnit (derivative_product d' u') := by
    rw [det_ratio_eq]
    exact hl
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := coeff_zero_nonzero
  have hJK : derivative_product d (fun a => ρ (u' a)) = ρ J := by rw [left_kernel_of_one_minus_eps, derivation_fin_commutes_with_ring_map ρ d' d hd' u']
  have j_squared_eq_neg_one : ρ J ≠ 0 := fun h => by
    have h1 := congrArg ρ J.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_inv_rho_j_in_o : (ρ J)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  refine ⟨fun a => ρ (u' a), (∑ a, c a * derivative_product formal_derivative_of_bivariate_poly (w a)) * derivative_product d (fun l => t (I l)) * (ρ J)⁻¹, l,
    mul_mem (mul_mem h_sum_mem_3 hJx) h_inv_rho_j_in_o, fun a => hle (hdom.1 _), fun a h0 => j_squared_eq_neg_one ?_, ?_,
    fun i => congrArg ρ (h_extend_apply i)⟩
  · rw [← hJK]
    unfold derivative_product
    exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp only [Matrix.of_apply, h0, map_zero]
  · rw [h_val_ge_one, diagonal_neg_x (fun l => t (I l)), diagonal_neg_x (fun a => ρ (u' a)), hJK, smul_smul, smul_smul,
      inv_mul_cancel_right₀ j_squared_eq_neg_one]

end derivation_lifting_and_specialization

open derivation_lifting_and_specialization in
theorem instance_geometric_height_bound_statements : derivation_lifting_and_specialization := by
  unfold derivation_lifting_and_specialization inductive_step_height_bound_statement manin_condition_top manin_condition_with_exponent
  intro h_decomp_8 h_fourth_intro h_main_result_14 h_phi_3 weight_decomposition_proximity_2 h_hyp_2 kahler_diff_rank _ k _ _ V Y r hY
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    obtain ⟨U, hx0_in_u⟩ := scheme_point_affine_cover x₀
    obtain ⟨x, -, h_contain, -⟩ := h_decomp_8 k V U ⊤ ⟨x₀, hx0_in_u⟩ fun _ _ => trivial
    obtain ⟨z, hz, h_y_lt_im⟩ := hY x (by rw [Scheme.IdealSheafData.support_bot]; trivial) h_contain
    have norm_nonneg_z : ∀ i, z i = 0 := by
      intro i
      obtain ⟨U', h_x_in_u, a, ha, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := h_y_lt_im i
      simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
      subst ha
      apply stalk_to_function_field_injective_valuation_wronskian_derivation_main x
      rw [← bilinear_form_add_left_pointwise_product_bilinear_shift]
      simp
    exact (IsLocalRing.mem_maximalIdeal _).1 (hz.2 (fun _ => 1) (by simp [norm_nonneg_z]) 0) isUnit_one
  · intro h
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    have h1 := congrArg (fun I : V.X.IdealSheafData => x₀ ∈ I.support) h
    simp only [Scheme.IdealSheafData.support_top, Scheme.IdealSheafData.support_bot] at h1
    have h2 : x₀ ∈ (⊥ : TopologicalSpace.Closeds V.X) := by
      rw [h1]
      trivial
    simp [← SetLike.mem_coe] at h2
  · intro x O _ hreg hmax η hη j hj
    rw [NNRat.num_natCast, NNRat.den_natCast]
    simp only [pow_one]
    obtain ⟨U, hxU⟩ := scheme_point_affine_cover x
    obtain ⟨s, t, ht⟩ := h_main_result_14 k V U ⟨x, hxU⟩
    obtain ⟨x', hx'U, h_is_closed_4, O', hle, hdom⟩ :=
      h_decomp_8 k V U O ⟨x, hxU⟩ fun f hf => hreg f (hf x hxU)
    have homogeneous_submodule_as_span : x ⤳ x' := specialization_from_valuation_subring U hxU hx'U hle hmax hdom
    have integral_closure_radical : j ∈ O := by
      obtain ⟨U', h_x_in_u, a, -, rfl⟩ := hj
      exact hreg _ ⟨_, rfl⟩
    by_cases h_eval_nonzero_2 : x ∈ Y.support
    · obtain ⟨z, hz, h_y_lt_im⟩ := hY x' (homogeneous_submodule_as_span.mem_closed Y.support.isClosed h_eval_nonzero_2) h_is_closed_4
      obtain ⟨u, σ, l, hσ, h_u_good, hu0, h_ball_subset, hul⟩ :=
        nonempty_frame h_phi_3 h_fourth_intro h_hyp_2 kahler_diff_rank weight_decomposition_proximity_2 ht hxU hx'U h_is_closed_4 hle hdom hreg hη hz
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (algebraMap _ V.K (z i))
      have height_bound_with_discriminant_height_and_lattice_definitions : algebraMap _ V.K (z i₀) ≠ 0 := hul i₀ ▸ hu0 (l i₀)
      refine ⟨u, σ * ∏ a, u a, _, ideal_sheaf_data_specialization homogeneous_submodule_as_span (h_y_lt_im i₀), height_bound_with_discriminant_height_and_lattice_definitions, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_ball_subset
      · rw [mul_div_assoc, mul_div_assoc]
        refine mul_mem integral_closure_radical (mul_mem hσ ?_)
        have hpos : 0 < O.valuation (algebraMap _ V.K (z i₀)) ^ (r + 1) :=
          pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 height_bound_with_discriminant_height_and_lattice_definitions)) _
        rw [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hpos, map_prod]
        calc ∏ a, O.valuation (u a) ≤ ∏ a ∈ Finset.univ.map l, O.valuation (u a) :=
              Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
                fun a _ _ => (O.valuation_le_one_iff _).2 (h_u_good a)
          _ = ∏ i, O.valuation (algebraMap _ V.K (z i)) := by
              rw [Finset.prod_map]
              exact Finset.prod_congr rfl fun i _ => by rw [hul]
          _ ≤ ∏ _i : Fin (r + 1), O.valuation (algebraMap _ V.K (z i₀)) :=
              Finset.prod_le_prod fun i _ => hi₀ i
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at h_eval_nonzero_2
      push Not at h_eval_nonzero_2
      obtain ⟨a, ha, hxa⟩ := h_eval_nonzero_2
      rw [Scheme.mem_basicOpen _ _ _ hxU] at hxa
      have log_height_bound_4 : regular_and_invertible x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)) :=
        is_unit_iff_val_eq_zero.2 hxa
      obtain ⟨u, σ, -, hσ, h_u_good, hu0, h_ball_subset, -⟩ :=
        nonempty_frame h_phi_3 h_fourth_intro h_hyp_2 kahler_diff_rank weight_decomposition_proximity_2 ht hxU hx'U h_is_closed_4 hle hdom hreg hη
          (z := Fin.elim0) ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩
      refine ⟨u, σ * ∏ a, u a, _, ⟨U, hxU, a, ha, rfl⟩, log_height_bound_4.1, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact h_ball_subset
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (mul_mem integral_closure_radical (mul_mem hσ (prod_mem fun a _ => h_u_good a)))
          (pow_mem (hreg _ log_height_bound_4.2.2) _)

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
