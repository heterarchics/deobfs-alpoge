module
public import Proofs.discriminant_divisibility
public import Proofs.valuation_ramification_restriction

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IsDedekindDomain NumberField Matrix
open scoped Classical

namespace galois_torsion_endomorphism

theorem gal_action_composition {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W (σ * τ) T = galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W τ T) := by
  simp only [galois_action_on_weierstrass_points]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem zmod_p_hom_order_p {V : Type*} [AddCommGroup V] {p : ℕ} (e : (Fin 2 → ZMod p) →+ V)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have h : p • a = 0 := by
    ext i
    simp
  rw [h, map_zero]

theorem galois_fixes_torsion_over_intermediate_field {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F))
    (hL : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ∈ L.fixingSubgroup →
      ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W σ T = T)
    (T : weierstrass_points_algebraic_closure (W.baseChange L)) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (hT : p • T = 0) : galois_action_on_weierstrass_points (W.baseChange L) σ T = T := by
  have : Algebra.IsAlgebraic L (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) L
  have : IsAlgClosure L (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure F :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure F)
  let tau_map : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F := (φ.symm.trans σ).trans φ
  have hτ : tau_map.restrictScalars F ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact tau_map.commutes ⟨x, hx⟩
  let Φ := WeierstrassCurve.Affine.Point.map (W' := W.baseChange L)
    (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F)
  have key : Φ (galois_action_on_weierstrass_points _ σ T) = galois_action_on_weierstrass_points W (tau_map.restrictScalars F) (Φ T) := by
    cases T with
    | zero => rfl
    | some x y h =>
      simp only [Φ, galois_action_on_weierstrass_points, WeierstrassCurve.Affine.Point.map_some]
      congr 1 <;> simp [tau_map]
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W.baseChange L)
    (f := (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F))
  change Φ _ = Φ T
  rw [key]
  have h := map_nsmul Φ p T
  rw [hT, map_zero] at h
  exact hL _ hτ (Φ T) h.symm

theorem matrix_eq_of_row_vector_eq {p : ℕ} {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, v ᵥ* A = v ᵥ* B) : A = B := by
  ext i j
  simpa using congrFun (h (Pi.single i 1)) j

theorem endomorphism_is_identity {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (is_open_n : matrix_order_three_implies_identity)
    {V : Type*} [AddCommGroup V] (e₁ e₂ : (Fin 2 → ZMod p) →+ V)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (h₁₂ : ∀ b, ∃ a, e₂ b = e₁ a) (h₂₁ : ∀ a, ∃ b, e₁ a = e₂ b)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (f : V →+ V) (s : ℤˣ)
    (hf : ∀ a b, f (e₁ a) = e₁ b → f (e₁ (a ᵥ* J)) = (s : ℤ) • e₁ (b ᵥ* J))
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : ∀ b, f (e₂ b) = e₂ (b ᵥ* g)) (det_bound_divisibility : g.det = 1)
    (h_poly_ineq_2 : ∀ a, f (f (f (e₁ a))) = e₁ a) (a : Fin 2 → ZMod p) : f (e₁ a) = e₁ a := by
  choose h_witness_30 h_embedding_witness using h₁₂
  let χ₀ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' h_witness_30 (fun b b' => h₁ (by rw [map_add, ← h_embedding_witness, ← h_embedding_witness, ← h_embedding_witness, map_add]))
  have hχ₀ : ∀ b, e₂ b = e₁ (χ₀ b) := h_embedding_witness
  have hbij : Function.Bijective (χ₀.toZModLinearMap p) := by
    refine ⟨fun b b' h => h₂ ?_, fun a => ?_⟩
    · rw [hχ₀, hχ₀]
      exact congrArg e₁ h
    · obtain ⟨b, hb⟩ := h₂₁ a
      exact ⟨b, h₁ (by rw [hb]; exact (hχ₀ b).symm)⟩
  let χ := LinearEquiv.ofBijective (χ₀.toZModLinearMap p) hbij
  have hχ : ∀ b, e₂ b = e₁ (χ b) := hχ₀
  let m : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
    χ.toLinearMap ∘ₗ Matrix.toLin' gᵀ ∘ₗ χ.symm.toLinearMap
  let M := (LinearMap.toMatrix' m)ᵀ
  have hmM : ∀ a, a ᵥ* M = m a := fun a => by
    simp only [M, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hM : ∀ a, f (e₁ a) = e₁ (a ᵥ* M) := by
    intro a
    have h1 : e₁ a = e₂ (χ.symm a) := by rw [hχ, LinearEquiv.apply_symm_apply]
    rw [h1, hg, hχ, hmM]
    simp [m, Matrix.mulVec_transpose]
  have det_diag_product : M.det = 1 := by
    rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    simp only [m]
    rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_transpose, det_bound_divisibility]
  have h_m_cubed_eq_one : M ^ 3 = 1 := by
    refine matrix_eq_of_row_vector_eq fun v => h₁ ?_
    rw [Matrix.vecMul_one, pow_three', ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM, ← hM,
      ← hM, h_poly_ineq_2]
  have hcomm : M * J = J * M ∨ M * J = -(J * M) := by
    have key : ∀ v, v ᵥ* (J * M) = (s : ℤ) • v ᵥ* (M * J) := by
      intro v
      apply h₁
      rw [map_zsmul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM]
      exact hf v _ (hM v)
    rcases Int.units_eq_one_or s with rfl | rfl
    · left
      exact (matrix_eq_of_row_vector_eq fun v => by simpa using key v).symm
    · right
      refine matrix_eq_of_row_vector_eq fun v => ?_
      have := key v
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at this
      rw [Matrix.vecMul_neg, this, neg_neg]
  have h1 := is_open_n p hp3 J M left_kernel_of_one_minus_eps det_diag_product hcomm h_m_cubed_eq_one
  rw [hM, h1, Matrix.vecMul_one]

theorem std_add_char_is_primitive_root_galois_torsion_endomorphism (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)

theorem primitive_root_mod_ideal_eq {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) {p : ℕ}
    [hp : Fact p.Prime] (hpP : (p : R) ∉ P) {ζ : R} (hζ : IsPrimitiveRoot ζ p) (k : ℕ)
    (h : ζ ^ k - ζ ∈ P) : ζ ^ k = ζ := by
  by_contra kernel_nonzero
  have h_rank_bound_4 : ζ ^ (p - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, hζ.pow_eq_one]
  have hnd : ¬ p ∣ k + (p - 1) := by
    rintro ⟨q, hq⟩
    apply kernel_nonzero
    calc ζ ^ k = ζ ^ k * (ζ ^ (p - 1) * ζ) := by rw [h_rank_bound_4, mul_one]
      _ = ζ ^ (k + (p - 1)) * ζ := by rw [pow_add]; ring
      _ = ζ := by rw [hq, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hμ : IsPrimitiveRoot (ζ ^ (k + (p - 1))) p :=
    hζ.pow_of_coprime _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm
  have H_product_rule : (p : R) = ∏ ν ∈ primitiveRoots p R, (1 - ν) := by
    have := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hμ)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at this
    simpa using this
  have hdvd : (1 - ζ ^ (k + (p - 1))) ∣ (p : R) :=
    H_product_rule ▸ Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hp.out.pos).2 hμ)
  have hmem : 1 - ζ ^ (k + (p - 1)) ∈ P := by
    have h2 : 1 - ζ ^ (k + (p - 1)) = -(ζ ^ (p - 1) * (ζ ^ k - ζ)) := by
      rw [pow_add, mul_sub, mul_comm (ζ ^ (p - 1)) ζ, mul_comm ζ, h_rank_bound_4]
      ring
    rw [h2]
    exact P.neg_mem_iff.mpr (P.mul_mem_left _ h)
  exact hpP (P.mem_of_dvd hdvd hmem)

theorem eigenvalue_forces_scalar_one {p : ℕ} {t : ZMod p} {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (det_bound_divisibility : g.det = 1)
    (h : ∀ a : Fin 2 → ZMod p, ![a 0, t * a 1] ᵥ* g = a) : t = 1 := by
  have h0 := congrFun (h ![1, 0]) 0
  have h1 := congrFun (h ![1, 0]) 1
  have h2 := congrFun (h ![0, 1]) 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  rw [Matrix.det_fin_two] at det_bound_divisibility
  linear_combination (-t) * det_bound_divisibility + h2 + (t * g 1 1) * h0 - (t * g 1 0) * h1

theorem valuation_six_p_not_in_ideal {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hw : w.valuation F (6 * p : F) = 1) : (p : 𝓞 F) ∉ w.asIdeal := by
  intro hmem
  have h1 : w.valuation F (algebraMap (𝓞 F) F p) < 1 := (w.valuation_lt_one_iff_mem _).2 hmem
  have reduction_coordinate_height_dichotomy : w.valuation F (algebraMap (𝓞 F) F 6) ≤ 1 := w.valuation_le_one _
  simp only [map_natCast, map_ofNat] at h1 reduction_coordinate_height_dichotomy
  rw [map_mul] at hw
  have : w.valuation F 6 * w.valuation F p < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' reduction_coordinate_height_dichotomy) h1
  exact this.ne hw

theorem existence_n_s_k {p : ℕ} (hp : p.Prime) (hp_lower_bound : 20 ≤ p) (hp3 : p % 3 = 1) :
    ∃ n, is_admissible_triple_valuation_height_bounds_5 p n 17 10 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have z_sub_x_ne_zero : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have apply_bound_lemma : p % 3 = 2 ∧ 17 = 1 ∧ 10 = 2 ∨ p % 3 = 1 ∧ 17 = 17 ∧ 10 = 10 := Or.inr ⟨hp3, rfl, rfl⟩
  rcases z_sub_x_ne_zero with h | h | h | h
  · exact ⟨7, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), apply_bound_lemma⟩
  · exact ⟨13, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), apply_bound_lemma⟩
  · exact ⟨19, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), apply_bound_lemma⟩
  · exact ⟨1, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), apply_bound_lemma⟩

theorem parameter_c_is_nonzero {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (ι : AlgebraicClosure F →+* ℂ) :
    ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
  intro h
  have h2 : ι (algebraMap F _ (W.c₄ ^ 3 - W.c₆ ^ 2)) = 0 := by
    rw [map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
  rw [← W.c_relation, map_eq_zero, map_eq_zero] at h2
  exact hΔ ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end galois_torsion_endomorphism


open galois_torsion_endomorphism in
theorem conjecture_implication_chain_modular_forms_eisenstein_galois_2 : galois_torsion_endomorphism := by
  intro hD h_mem_t_2 is_open_n g_not_in_ideal computable_bound log_bounded hMod F _ _ W p hΔ hp hp_lower_bound hN hp3 w hw hj
  have h_log_factorial_bound : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, h_finite_dim_4, h_l, h_witness_3_2⟩ := h_mem_t_2 F W p hΔ (by omega)
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨n, hn⟩ := existence_n_s_k hp hp_lower_bound hp3
  obtain ⟨κ, hκ⟩ := computable_bound n hn.1
  obtain ⟨ρ, hρ⟩ := log_bounded p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure F →+* ℂ) := inferInstance
  obtain ⟨τ, μ, -, infimum_related_value, -⟩ := hMod _ _ (parameter_c_is_nonzero W hΔ ι)
  obtain ⟨e₂, h_fintype, ζ, he₂, -, witness_exists_3, hact⟩ := g_not_in_ideal F W p n 17 10 κ ρ ι τ μ hΔ hp_lower_bound hn hκ hρ infimum_related_value
  obtain ⟨e₁, J, he₁, left_kernel_of_one_minus_eps, hnorm⟩ := hN
  have hζ : IsPrimitiveRoot ζ p := by
    have hc := std_add_char_is_primitive_root_galois_torsion_endomorphism p
    rw [← witness_exists_3] at hc
    exact (IsPrimitiveRoot.map_iff_of_injective ι.injective).mp hc
  have fixing_subgroup_fixes : ∀ σ ∈ L.fixingSubgroup, σ ζ = ζ := by
    intro σ hσ
    obtain ⟨t, g, h_sigma_fixes_zeta, h_sigma_7, -⟩ := hact σ
    have posDef_trivial_identity : ∀ a, ![a 0, t * a 1] ᵥ* g.1 = a := fun a =>
      he₂.1 (by rw [← h_sigma_7]; exact (h_witness_3_2 σ).1 hσ _ (zmod_p_hom_order_p e₂ a))
    rw [h_sigma_fixes_zeta, eigenvalue_forces_scalar_one g.2 posDef_trivial_identity, ZMod.val_one, pow_one]
  have h_mem_l : ζ ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun σ => fixing_subgroup_fixes σ.1 σ.2
  have h_is_primitive_root : IsPrimitiveRoot (⟨ζ, h_mem_l⟩ : L) p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L.val) Subtype.val_injective).mp hζ
  have := w.isMaximal
  obtain ⟨⟨P, hP, sup_tangent_det_pos⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  let w' : HeightOneSpectrum (𝓞 L) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P⟩
  have under_eq_p'' : w'.asIdeal.under (𝓞 F) = w.asIdeal := sup_tangent_det_pos.over.symm
  have hpP : ((p : ℕ) : 𝓞 L) ∉ w'.asIdeal := fun hmem =>
    valuation_six_p_not_in_ideal w p hw (under_eq_p'' ▸ Ideal.mem_comap.mpr (by simpa using hmem))
  let G := L ≃ₐ[F] L
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := G) w.asIdeal w'.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal G] at hcard
  have h_ratio_bound_2 : ¬ 3 ∣ w'.asIdeal.ramificationIdx (𝓞 F) := by
    intro h3
    rw [← hcard] at h3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have hx3 : orderOf (x : G) = 3 := by rw [Subgroup.orderOf_coe, hx]
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
      (E := AlgebraicClosure F) x.1
    obtain ⟨t, g, h_sigma_fixes_zeta, h_sigma_7, -⟩ := hact σ
    have hz : x.1 • h_is_primitive_root.toInteger - h_is_primitive_root.toInteger ∈ w'.asIdeal := Ideal.mem_inertia.mp x.2 _
    have hzt : x.1 • h_is_primitive_root.toInteger = h_is_primitive_root.toInteger ^ t.val := by
      apply RingOfIntegers.coe_injective
      apply Subtype.val_injective
      rw [← hσ]
      change ((AlgEquiv.restrictNormalHom L σ (⟨ζ, h_mem_l⟩ : L) : L) : AlgebraicClosure F) = _
      rw [AlgEquiv.restrictNormalHom_apply]
      exact h_sigma_fixes_zeta
    rw [hzt] at hz
    have ht : t = 1 := by
      have h := primitive_root_mod_ideal_eq w'.asIdeal hpP h_is_primitive_root.toInteger_isPrimitiveRoot t.val hz
      have h' := h_is_primitive_root.toInteger_isPrimitiveRoot.pow_inj (ZMod.val_lt t) hp.one_lt
        (h.trans (pow_one _).symm)
      exact ZMod.val_injective p (by rw [h', ZMod.val_one])
    subst ht
    have hg : ∀ b, galois_action_on_weierstrass_points W σ (e₂ b) = e₂ (b ᵥ* g.1) := fun b => by
      rw [h_sigma_7]
      congr 2
      ext i
      fin_cases i <;> simp
    have sigma_cube_fixes : σ ^ 3 ∈ L.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow, hσ, ← hx3,
        pow_orderOf_eq_one]
    have h_poly_ineq_2 : ∀ a, galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W σ (e₁ a))) = e₁ a := fun a => by
      rw [← gal_action_composition, ← gal_action_composition, ← pow_three']
      exact (h_witness_3_2 _).1 sigma_cube_fixes _ (zmod_p_hom_order_p e₁ a)
    obtain ⟨s, hs⟩ := hnorm σ
    have hfix := endomorphism_is_identity hp3 is_open_n e₁ e₂ he₁.1 he₂.1
      (fun b => by obtain ⟨a, ha⟩ := he₁.2 _ (zmod_p_hom_order_p e₂ b); exact ⟨a, ha.symm⟩)
      (fun a => by obtain ⟨b, hb⟩ := he₂.2 _ (zmod_p_hom_order_p e₁ a); exact ⟨b, hb.symm⟩)
      J left_kernel_of_one_minus_eps (galois_action_on_weierstrass_points W σ) s hs g.1 hg g.2 h_poly_ineq_2
    have h_sigma_f_alg_map : σ ∈ L.fixingSubgroup := (h_witness_3_2 σ).2 fun T hT => by
      obtain ⟨a, rfl⟩ := he₁.2 T hT
      exact hfix a
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, hσ] at h_sigma_f_alg_map
    rw [h_sigma_f_alg_map, orderOf_one] at hx3
    exact absurd hx3 (by norm_num)
  have h_lies_over_2 : w'.asIdeal.LiesOver w.asIdeal := sup_tangent_det_pos
  have h_aeval_equality : (W.baseChange L).Δ = algebraMap F L W.Δ := by simp [WeierstrassCurve.baseChange]
  have h_s_lt_j_plus_l : j_invariant_variant (W.baseChange L) = algebraMap F L (j_invariant_variant W) := by
    simp [j_invariant_variant, WeierstrassCurve.baseChange, map_div₀]
  have h_j_pow_eq_w_pow : w'.valuation L (6 * p : L) = 1 := by
    have h := HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L w w'
      (6 * p : F)
    rw [hw, one_pow, map_mul, map_natCast, map_ofNat] at h
    exact h.symm
  have h3 := hD L (W.baseChange L) p (by rw [h_aeval_equality]; exact (map_ne_zero _).2 hΔ) hp (by omega)
    (galois_fixes_torsion_over_intermediate_field W p L fun σ hσ => (h_witness_3_2 σ).1 hσ) w' h_j_pow_eq_w_pow
    (by rw [h_s_lt_j_plus_l, spectrum_restriction_valuation.valuation_eq_count_of_prime_factorization w w' _ under_eq_p'']; exact mul_nonneg (by positivity) hj)
  rw [h_aeval_equality, spectrum_restriction_valuation.valuation_eq_count_of_prime_factorization w w' _ under_eq_p''] at h3
  exact (Int.prime_three.dvd_or_dvd h3).resolve_left fun h => h_ratio_bound_2 (Int.natCast_dvd_natCast.mp h)

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
