module
public import Proofs.geometric_height_statements

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.alternating_map_wronskian_identities

open AlgebraicGeometry Module bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

theorem alternating_map_via_basis_determinant {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det.smulRight (f e) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [hf]
  rfl

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

theorem derivation_wronskian_identity_alternating_map_wronskian_identities (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) (d : Fin V.dim → Derivation k V.K V.K)
    (y : Fin V.dim → V.K) (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (u : Fin V.dim → V.K) :
    max_minors_matrix u = derivative_product d u • max_minors_matrix y := by
  have hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (y l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (d i).liftKaehlerDifferential hg
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hd] using this
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hrank
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [finrank_eq_of_rank_eq hrank])
  have hb : ⇑b = fun l => KaehlerDifferential.D k V.K (y l) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have h_divisibility_4 : ∀ w l, b.repr w l = (d l).liftKaehlerDifferential w := by
    intro w l
    have : b.coord l = (d l).liftKaehlerDifferential := by
      refine b.ext fun i => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, congrFun hb i, Derivation.liftKaehlerDifferential_comp_D,
        hd, Finsupp.single_apply]
    exact congrArg (fun φ : Ω[V.K⁄k] →ₗ[V.K] V.K => φ w) this
  unfold max_minors_matrix
  rw [alternating_map_via_basis_determinant b, hb, Module.Basis.det_apply, derivative_product, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, h_divisibility_4, Derivation.liftKaehlerDifferential_comp_D]

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.alternating_map_wronskian_identities

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements

open AlgebraicGeometry Module IsLocalRing CategoryTheory bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum alternating_map_wronskian_identities

theorem hypotheses_imply_main_result_instance : alternating_map_wronskian_identities := by
  intro hDiv h_roth_theorem h_main_result_14 kahler_diff_rank h_main_11 k _ _ V Y hY
  obtain ⟨D, h_k_g_snd, hnc, -⟩ := hDiv k V Y hY
  obtain ⟨K, ω, hω⟩ := (h_roth_theorem k V).2
  have h_second_7 : Y ≠ ⊥ := by
    rintro rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty V.X)
    obtain ⟨-, U, hx, -⟩ := hY x
    have h := h_k_g_snd U 0 x hx (by simp [Scheme.IdealSheafData.ideal_bot])
    simp [regular_and_invertible] at h
  refine ⟨h_second_7, fun htop => h_second_7 (le_bot_iff.mp (htop ▸ le_top)), ?_⟩
  intro x O hO hreg _ η hη j hj
  obtain ⟨-, U₀, hx₀, n, p, J, -, hU₀⟩ := hY x
  obtain ⟨W, hxW, hW⟩ := K.locally x
  obtain ⟨r, h_right_ne_zero, hxr⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx₀
  set U := V.X.affineBasicOpen r
  have hxU : x ∈ U.1 := hxr
  have hUle : U ≤ U₀ := V.X.affineBasicOpen_le r
  set a : Γ(V.X, U.1) := (V.X.presheaf.map (homOfLE hUle).op).hom (∏ i ∈ J, p i)
  have h_all_in_k0 : Y.ideal U = Ideal.span {a} := by
    rw [← Y.map_ideal hUle, hU₀, Ideal.map_span, Set.image_singleton]
  set h : V.K := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)
  have germ_eq_f : ∀ y (hy : y ∈ U.1), algebraMap _ V.K (V.X.presheaf.germ U.1 y hy a) = h := by
    intro y hy
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    simp [h]
  have h_derivative_extension : D.ratio_regular_on_affine U h := fun y hy => germ_eq_f y hy ▸ h_k_g_snd U a y hy h_all_in_k0
  have h_trdeg_le_trdeg : K.ratio_regular_on_affine U (K.eqn x) := fun y hy => hW y (h_right_ne_zero hy)
  have hκ : K.eqn x ≠ 0 := fun h0 => (h_trdeg_le_trdeg x hxU).1 (by simp [h0])
  obtain ⟨s, t, ht⟩ := h_main_result_14 k V U ⟨x, hxU⟩
  have hcont : rationals_and_elements_in_valuation_subring O t := by
    refine ⟨fun q => ?_, fun l => hreg _ ((ht (t l)).2 (Algebra.subset_adjoin ⟨l, rfl⟩) x hxU)⟩
    rw [← map_ratCast (algebraMap k V.K)]
    exact hO.1 _
  obtain ⟨I, d, u, hd, ⟨c, c_choice_2, hc⟩, -, complex_sign_to_zmod2⟩ :=
    h_main_11 k V U s t K D ω (K.eqn x) h O ⟨x, hxU⟩ ht hω h_trdeg_le_trdeg hnc h_derivative_extension hcont
  have hA : h * derivative_product d u / ∏ i, u i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at complex_sign_to_zmod2
    exact absurd complex_sign_to_zmod2 (by simp)
  have inv_mul_cancel_2 : (h * derivative_product d u / ∏ i, u i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ complex_sign_to_zmod2
  obtain ⟨⟨height_bound_with_discriminant_height_and_lattice_definitions, j_squared_eq_neg_one⟩, hu0⟩ : (h ≠ 0 ∧ derivative_product d u ≠ 0) ∧ ∏ i, u i ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using hA
  have hwe := derivation_wronskian_identity_alternating_map_wronskian_identities (kahler_diff_rank k V) d (t ∘ I) hd
  obtain ⟨T, b, z, -, -, eta_eq_indicator⟩ := id hη
  set F := ∑ e, b e * derivative_product d (z e)
  have h_eta_eq_4 : η = F • max_minors_matrix (t ∘ I) := by
    rw [eta_eq_indicator, show F = ∑ e, b e * derivative_product d (z e) from rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hwe (z e), smul_smul]
  have h_omega_ge_half : ω = (K.eqn x * c) • max_minors_matrix (t ∘ I) := by
    rw [mul_smul, ← hc, smul_inv_smul₀ hκ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω.1 (by simp [h_omega_ge_half])
  have h_eta_eq_2 : η = (F / (K.eqn x * c)) • ω := by
    rw [h_omega_ge_half, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hκ hc0), h_eta_eq_4]
  have spec_inclusion_eq_kappa : F / (K.eqn x * c) * K.eqn x ∈ O := hreg _ ((hω.2 x _).1 (h_eta_eq_2 ▸ hη))
  have integral_closure_radical : j ∈ O := by
    obtain ⟨U', hx', a', -, rfl⟩ := hj
    exact hreg _ ⟨_, rfl⟩
  refine ⟨u, F * (∏ i, u i) / derivative_product d u, h, ⟨U, hxU, a, h_all_in_k0 ▸ Ideal.mem_span_singleton_self a, rfl⟩, height_bound_with_discriminant_height_and_lattice_definitions, ?_, ?_⟩
  · rw [hwe u, smul_smul, h_eta_eq_4]
    congr 1
    field_simp
  · have key : (j * (F * (∏ i, u i) / derivative_product d u)) ^ (1 : ℚ≥0).den / h ^ (1 : ℚ≥0).num =
        j * (F / (K.eqn x * c) * K.eqn x) * c * (h * derivative_product d u / ∏ i, u i)⁻¹ := by
      simp only [NNRat.den_one, NNRat.num_one, pow_one]
      field_simp
    rw [key]
    exact mul_mem (mul_mem (mul_mem integral_closure_radical spec_inclusion_eq_kappa) c_choice_2) inv_mul_cancel_2

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
