module
public import Proofs.sl2_eisenstein_qparam
public import Proofs.sl2_modular_form_lemmas
public import Proofs.zmodp_conjugation_sigma
public import Proofs.matrix_valuation_height_bounds
public import Proofs.power_series_vanishing
public import Proofs.exponential_sum_bounds

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private theorem sl2_int_map_det_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem map_mul_psi_det_eq_t (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
  rw [Matrix.det_mul, sl2_int_map_det_eq_one, one_mul, hψ]

private theorem psi_mul_map_det_eq_t (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
  rw [Matrix.det_mul, sl2_int_map_det_eq_one, mul_one, hψ]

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

private theorem adjugate_det_eq_t (hψ : ψ.det = t) : ψ.adjugate.det = t := by
  rw [Matrix.det_adjugate, Fintype.card_fin, hψ]
  norm_num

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

theorem good_coefficient_system.existence_of_decomposition_valuation_height_bounds_5 (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) :
    ∃ A r b β n m R, structure_pseudo_modular_data c m₀ N₀ t A r b β n m R := by
  classical
  have h_partition_cover : (!![1, 0; 0, t] : mat2_zmod_p p).det = t := by simp [Matrix.det_fin_two_of]
  set A : ℕ := (exponent_b 0 c !![1, 0; 0, t] m₀ N₀).toNat with ha_def_2
  have hA : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ k, exponent_b k c ψ m₀ N₀ ≤ A := fun ψ hψ k =>
    (H.weight_independence_of_psi hF hp ht hψ h_partition_cover k 0).le.trans (Int.self_le_toNat _)
  have hN : 10 ^ 7 ≤ N₀ := H.1
  have homogeneous_ideal_mem : A ≤ 1980 * p * N₀ := by
    have h := H.bound_on_det_t_matrix hF hp ht h_partition_cover 0
    exact Int.toNat_le.mpr (by exact_mod_cast h)
  have degree_bound_eq_2 : A ≤ 10 ^ 8 * p * (N₀ / 50000) :=
    calc A ≤ p * (1980 * N₀) := homogeneous_ideal_mem.trans_eq (by ring)
      _ ≤ p * (10 ^ 8 * (N₀ / 50000)) := Nat.mul_le_mul_left p (by omega)
      _ = 10 ^ 8 * p * (N₀ / 50000) := by ring
  obtain ⟨zeta_norm_bounds, S, K, r, e, n, m, R, hn, hT⟩ := H.p_adelic_form_expansion_existence hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.existence_of_equivariant_power_series ht hA
  have analyticity_hyp : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      zeta_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = zeta_norm_bounds ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.theta_mod_p_invariance hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ (g : SL(2, ℤ)) k τ,
      zeta_norm_bounds ψ k (g • τ) = zeta_norm_bounds ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := analyticity_hyp _ (map_mul_psi_det_eq_t g⁻¹ hψ) g k τ
    rwa [← Matrix.mul_assoc, map_mul_inv_map_eq_one, Matrix.one_mul] at h
  let b : Fin r → ℍ → ℂ := fun i => zeta_norm_bounds (e i).1.1 (e i).2
  let β : Fin r → ℕ → teichmuller_ring p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, qparam_expansion_property p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨A, r, b, β, n, m, R,
    { pos := ⟨by omega, hn⟩
      pole := degree_bound_eq_2
      expansion := hb
      equiv_index := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      isometry_equivariance_of_bilinear_form := ?_
      construct_lattice_data := ?_
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      integral_closure_power_intersection := fun ψ hψ => by rw [H.weight_independence_of_psi hF hp ht hψ h_partition_cover 0 0]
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
    rwa [hg, Matrix.one_mul] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := auto_ring_endo_power σ
    let D : mat2_zmod_p p → mat2_zmod_p p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : mat2_zmod_p p → mat2_zmod_p p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : mat2_zmod_p p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : mat2_zmod_p p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have det_eq_d_psi : ∀ ψ : mat2_zmod_p p, (D ψ).det = ψ.det := by
      intro ψ
      simp only [D, Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have h_det_eq_4 : ∀ ψ : mat2_zmod_p p, (D' ψ).det = ψ.det := by
      intro ψ
      simp only [D', Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have h_eq_5 : ∀ ψ, D (D' ψ) = ψ := by
      intro ψ
      have h : D (D' ψ) =
          (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) * ψ * (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₁, Matrix.one_mul, Matrix.mul_one]
    have d_prime_d_left_inv : ∀ ψ, D' (D ψ) = ψ := by
      intro ψ
      have h : D' (D ψ) =
          (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) * ψ * (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₂, Matrix.one_mul, Matrix.mul_one]
    let level_weight : {ψ : mat2_zmod_p p // ψ.det = t} × Fin (K + 1) ≃
        {ψ : mat2_zmod_p p // ψ.det = t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, (det_eq_d_psi _).trans x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, (h_det_eq_4 _).trans x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (d_prime_d_left_inv _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (h_eq_5 _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans level_weight).trans e.symm
    have hu : ∀ i, e (u i) = level_weight (e i) := fun i => by simp [u]
    have h_sigma_beta : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have is_unit_preserved_under_ring_map := H.power_series_ring_hom_identity ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ ((det_eq_d_psi _).trans (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) is_unit_preserved_under_ring_map
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, h_sigma_beta, fun ψ hψ => ⟨D ψ, (det_eq_d_psi ψ).trans hψ, fun τ₁ τ₂ => ?_⟩⟩
    have derivative_property : (D ψ).det = t := (det_eq_d_psi ψ).trans hψ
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
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have analytic_at_zero : ψ.adjugate.det = t := adjugate_det_eq_t hψ
    constructor
    · have h1 := (hT _ (map_mul_psi_det_eq_t g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [analyticity_hyp ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (psi_mul_map_det_eq_t g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).adjugate =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.adjugate := by
        rw [Matrix.adjugate_mul_distrib, map_adjugate_eq_inv_map]
      simp only [aeval_scaling_homogeneous_norm_and_integral_dependence _ analytic_at_zero g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  ·
    intro ψ s hψ hs
    obtain ⟨G₂, hG₂⟩ := H.power_series_factorization_over_finite_set hψ s hs
    have h_s_upper_bound : S ψ = eisenstein_product_def c ψ m₀ * G ψ := q_expansion_convergence.unique_2 (hT ψ hψ).1 (hG ψ hψ)
    refine ⟨std_add_char_instance p, G ψ * G₂, rfl, fun x => ?_⟩
    rw [hm ψ hψ, finsupp_single_decompose_fin2, h_s_upper_bound, hG₂]
    congr 2
    ring

end valuation_height_bounds_3
