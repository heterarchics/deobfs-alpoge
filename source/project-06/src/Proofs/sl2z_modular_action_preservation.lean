module

public import Proofs.sl2_modular_forms
public import Proofs.sl2z_modular_kernel
public import Proofs.power_series_conjugation
public import Proofs.power_series_vanishing
public import Proofs.sl2_mod_p_lifting

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

private theorem sl2_int_map_det_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem map_mul_psi_det_eq_t (g : SL(2, ℤ)) (hψ : ψ.submodule_predicate_via_naturals t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := by
  exact hψ.lift_to_pair_construction g

private theorem psi_mul_map_det_eq_t (g : SL(2, ℤ)) (hψ : ψ.submodule_predicate_via_naturals t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).submodule_predicate_via_naturals t := by
  exact hψ.right (by simp [sl2_int_map_det_eq_one])

private theorem map_mul_inv_map_eq_one (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem map_adjugate_eq_inv_map (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate = (g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).adjugate =
    (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1
  rw [← RingHom.map_adjugate, Matrix.SpecialLinearGroup.coe_inv]

private theorem adjugate_det_eq_t (hψ : ψ.submodule_predicate_via_naturals t) : ψ.adjugate_image_submodule.submodule_predicate_via_naturals t := by
  exact hψ.adjugate_2

omit [Fact p.Prime] in
private theorem has_sum_bilinear_qparam_left {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, qparam_expansion_property p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_bilinear_qparam_right {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, qparam_expansion_property p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem bilinear_form_equality_from_beta {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, qparam_expansion_property p A (b i) (β i)) {M M' : Fin r → Fin r → ℂ}
    (h : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = ∑ i, ∑ i', M' i i' * β i k * β i' l)
    (τ₁ τ₂ : ℍ) :
    ∑ i, ∑ i', M i i' * b i τ₁ * b i' τ₂ = ∑ i, ∑ i', M' i i' * b i τ₁ * b i' τ₂ := by
  have height_bound_bilinear : ∀ k, ∑ i, ∑ i', M i i' * β i k * b i' τ₂ = ∑ i, ∑ i', M' i i' * β i k * b i' τ₂ := by
    intro k
    have h1 := has_sum_bilinear_qparam_left hb M (fun i => β i k) τ₂
    have h2 := has_sum_bilinear_qparam_left hb M' (fun i => β i k) τ₂
    simp only [h k] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  have h1 := has_sum_bilinear_qparam_right hb M (fun i' => b i' τ₂) τ₁
  have h2 := has_sum_bilinear_qparam_right hb M' (fun i' => b i' τ₂) τ₁
  simp only [height_bound_bilinear] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

private theorem finsupp_single_decompose_fin2 (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

private theorem auto_ring_endo_power (σ : teichmuller_ring p ≃+* teichmuller_ring p) :
    ∃ s : ZMod p, s ≠ 0 ∧ σ (std_add_char_instance p) = std_add_char_instance p ^ s.val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hζ : ((std_add_char_instance p : teichmuller_ring p) : ℂ) = ZMod.stdAddChar (1 : ZMod p) := rfl
  have house_pow_le_pow_house : ∀ l : ℕ, ((std_add_char_instance p : teichmuller_ring p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hprim : IsPrimitiveRoot ((std_add_char_instance p : teichmuller_ring p) : ℂ) p := by
    refine ⟨by rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
    rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)
  have bounded_integral_power_and_root : std_add_char_instance p ^ p = 1 := Subtype.ext (by push_cast; exact hprim.pow_eq_one)
  have hpq_result : ((σ (std_add_char_instance p) : teichmuller_ring p) : ℂ) ^ p = 1 := by
    have h1 : σ (std_add_char_instance p) ^ p = 1 := by rw [← map_pow, bounded_integral_power_and_root, map_one]
    exact_mod_cast congrArg (fun x : teichmuller_ring p => (x : ℂ)) h1
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one hpq_result
  have complex_sign_to_zmod2 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
  refine ⟨(i : ZMod p), fun h0 => ?_, ?_⟩
  · have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by rw [← complex_sign_to_zmod2, h0, ZMod.val_zero]
    subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have h1 : σ (std_add_char_instance p)     = σ 1 := by
      refine Subtype.ext ?_
      rw [map_one, ← hi', pow_zero]
      rfl
    have h2 := σ.injective h1
    have h3 : ZMod.stdAddChar   (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one, ← hζ, h2]
      rfl
    exact one_ne_zero (ZMod.injective_stdAddChar h3)
  · refine Subtype.ext ?_
    rw [complex_sign_to_zmod2]
    push_cast
    exact hi'.symm

theorem main_existence_result_eisenstein_series_modular_forms : main_existence_statement_eisenstein_series_modular_forms := fun p _ t N₀ m₀ c F A hp ht H hA degree_bound_eq_2 => by
  classical
  have hF := fourier_analytic_identities_hold
  obtain ⟨zeta_norm_bounds, S, K, r, e, n, m, R, hn, hT⟩ := H.p_adelic_form_expansion_existence hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.existence_of_equivariant_power_series ht hA
  have analyticity_hyp : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      zeta_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = zeta_norm_bounds ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.theta_mod_p_invariance hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (g : SL(2, ℤ)) k τ,
      zeta_norm_bounds ψ k (g • τ) = zeta_norm_bounds ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := analyticity_hyp _ (map_mul_psi_det_eq_t g⁻¹ hψ) g k τ
    rwa [subgroup_type.mul_assoc_left, map_mul_inv_map_eq_one, subgroup_type.one_mul_submodule] at h
  let b : Fin r → ℍ → ℂ := fun i => zeta_norm_bounds (e i).1.1 (e i).2
  let β : Fin r → ℕ → teichmuller_ring p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, qparam_expansion_property p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨r, b, β, n, m, R,
    { pos := ⟨H.1, hn⟩
      pole := degree_bound_eq_2
      expansion := hb
      equiv_index := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      isometry_equivariance_of_bilinear_form := ?_
      integral := fun ψ hψ k l => ⟨_, hm ψ hψ k l⟩
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      prime_integer_inequality := hA
      shape := fun ψ hψ => ⟨G ψ, fun x => by
        rw [hm ψ hψ, finsupp_single_decompose_fin2, q_expansion_convergence.unique_2 (hT ψ hψ).1 (hG ψ hψ),
          mul_comm (G ψ)]⟩ }⟩
  ·
    intro g i
    refine ⟨e.symm (⟨(g⁻¹).1.map ((↑) : ℤ → ZMod p) * (e i).1.1, map_mul_psi_det_eq_t g⁻¹ (e i).1.2⟩,
      (e i).2), fun τ => ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact aeval_scaling_homogeneous_norm_and_integral_dependence _ (e i).1.2 g _ τ
  ·
    intro g i hg τ
    have h := analyticity_hyp _ (e i).1.2 g (e i).2 τ
    rwa [show g.1.map ((↑) : ℤ → ZMod p) = 1 from hg, subgroup_type.one_mul_submodule] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := auto_ring_endo_power σ
    let D : subgroup_type p → subgroup_type p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : subgroup_type p → subgroup_type p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : mat2_zmod_p p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : mat2_zmod_p p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have det_eq_d_psi : ∀ {ψ : subgroup_type p}, ψ.submodule_predicate_via_naturals t → (D ψ).submodule_predicate_via_naturals t := fun h => h.conj hs
    have h_det_eq_4 : ∀ {ψ : subgroup_type p}, ψ.submodule_predicate_via_naturals t → (D' ψ).submodule_predicate_via_naturals t := fun h => (h.left (by simpa using hs)).right (by simpa using hs)
    have h_eq_5 : ∀ ψ, D (D' ψ) = ψ := fun ψ => by
      simp only [D, D', subgroup_type.mixed_assoc_left_right, subgroup_type.mul_assoc_left, subgroup_type.mul_assoc_right, hd₁, subgroup_type.one_mul_submodule, subgroup_type.submodule_mul_one]
    have d_prime_d_left_inv : ∀ ψ, D' (D ψ) = ψ := fun ψ => by
      simp only [D, D', subgroup_type.mixed_assoc_left_right, subgroup_type.mul_assoc_left, subgroup_type.mul_assoc_right, hd₂, subgroup_type.one_mul_submodule, subgroup_type.submodule_mul_one]
    let level_weight : {ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × Fin (K + 1) ≃
        {ψ : subgroup_type p // ψ.submodule_predicate_via_naturals t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, det_eq_d_psi x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, h_det_eq_4 x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (d_prime_d_left_inv _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (h_eq_5 _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans level_weight).trans e.symm
    have hu : ∀ i, e (u i) = level_weight (e i) := fun i => by simp [u]
    have h_sigma_beta : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have is_unit_preserved_under_ring_map := H.power_series_ring_hom_identity ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ (det_eq_d_psi (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) is_unit_preserved_under_ring_map
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, h_sigma_beta, fun ψ hψ => ⟨D ψ, det_eq_d_psi hψ, fun τ₁ τ₂ => ?_⟩⟩
    have derivative_property : (D ψ).submodule_predicate_via_naturals t := det_eq_d_psi hψ
    have is_unit_preserved_under_ring_map := H.power_series_ring_hom_identity ht hψ σ hs hσ (hT ψ hψ).1 (hT _ derivative_property).1
    rw [(hT _ derivative_property).2.2.2.2.2.1 τ₁ τ₂]
    have hasFDeriv_re_of_hasDerivAt : ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂ =
        ∑ j, ∑ j', (σ (m ψ (u.symm j) (u.symm j')) : ℂ) * b j τ₁ * b j' τ₂ :=
      Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv u _ _ fun i' => by simp
    rw [hasFDeriv_re_of_hasDerivAt]
    refine bilinear_form_equality_from_beta hb (fun k l => ?_) τ₁ τ₂
    have key : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
        n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S (D ψ)) := by
      have h1 : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
          σ (∑ i, ∑ i', m ψ i i' * β i k * β i' l) := by
        rw [map_sum]
        symm
        refine Fintype.sum_equiv u _ _ fun i => ?_
        rw [map_sum]
        refine Fintype.sum_equiv u _ _ fun i' => ?_
        simp only [Equiv.symm_apply_apply, map_mul, h_sigma_beta]
      rw [h1, hm ψ hψ, map_mul, map_natCast]
      congr 1
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l)) is_unit_preserved_under_ring_map
      rw [MvPowerSeries.coeff_map] at h
      exact h
    have h2 := congrArg (fun x : teichmuller_ring p => (x : ℂ)) key
    have h3 := congrArg (fun x : teichmuller_ring p => (x : ℂ)) (hm _ derivative_property k l)
    push_cast at h2 h3
    rw [h3, ← h2]
  ·
    suffices k : ∀ (ψ : subgroup_type p) (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.submodule_predicate_via_naturals t →
        R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
          R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ from fun ψ g h τ₁ τ₂ hψ =>
      (congrArg (R · τ₁ (g • τ₂)) ((subgroup_type.mixed_assoc_left_right _ _ ψ).trans (subgroup_type.select_as_sum _ _ ψ)).symm).trans
        ((k _ h g τ₁ τ₂ (psi_mul_map_det_eq_t h hψ)).1.trans (k ψ h g τ₁ τ₂ hψ).2.symm)
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have analytic_at_zero : ψ.adjugate_image_submodule.submodule_predicate_via_naturals t := adjugate_det_eq_t hψ
    constructor
    · have h1 := (hT _ (map_mul_psi_det_eq_t g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [analyticity_hyp ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (psi_mul_map_det_eq_t g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).adjugate_image_submodule =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.adjugate_image_submodule := by
        rw [subgroup_type.adjugate_mul_2, map_adjugate_eq_inv_map]
      simp only [aeval_scaling_homogeneous_norm_and_integral_dependence _ analytic_at_zero g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

end modular_forms_core.E
