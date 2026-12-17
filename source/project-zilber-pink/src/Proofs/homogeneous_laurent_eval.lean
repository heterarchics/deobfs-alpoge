module
public import Proofs.graded_localization_algebra
public import Proofs.nakayama_differential_complex
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem aeval_homogeneous_scaling_gaussian_theta_transformations_5 {S : Type} [CommRing S] [Algebra B S] {G : MvPolynomial ι B}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (x : ι → S) :
    aeval (fun a => r * x a) G = r ^ n * aeval x G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, hG.degree_eq_sum_deg_support hd]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

def ratio_localization (y : ι → K) (c a : ι) : p_adic_lift_bound B y c := ⟨y a / y c, ratio_in_valuation_ring_graded_localization_algebra y a c⟩

theorem aeval_ratio_homogeneous {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    ((aeval (ratio_localization (B := B) y c) G : p_adic_lift_bound B y c) : K) = (y c)⁻¹ ^ n * aeval y G := by
  have h := MvPolynomial.comp_aeval_apply (f := ratio_localization (B := B) y c) (p_adic_lift_bound B y c).val G
  simp only [Subalgebra.coe_val] at h
  rw [h, ← aeval_homogeneous_scaling_gaussian_theta_transformations_5 hG]
  congr 2
  funext a
  simp [ratio_localization, div_eq_inv_mul]

def laurent_polynomial_eval_map (y : ι → K) (c : ι) : MvPolynomial ι B →ₐ[B] LaurentPolynomial (p_adic_lift_bound B y c) :=
  aeval fun a => LaurentPolynomial.C (ratio_localization y c a) * LaurentPolynomial.T 1

theorem laurent_eval_homogeneous_formula {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    laurent_polynomial_eval_map y c G = LaurentPolynomial.T n * LaurentPolynomial.C (aeval (ratio_localization (B := B) y c) G) := by
  have h : (fun a => LaurentPolynomial.C (ratio_localization (B := B) y c a) * LaurentPolynomial.T 1) =
      fun a => LaurentPolynomial.T 1 * algebraMap (p_adic_lift_bound B y c) (LaurentPolynomial (p_adic_lift_bound B y c))
        (ratio_localization y c a) := by
    funext a
    rw [mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [laurent_polynomial_eval_map, h, aeval_homogeneous_scaling_gaussian_theta_transformations_5 hG, LaurentPolynomial.T_pow, mul_one,
    show (fun a => algebraMap (p_adic_lift_bound B y c) (LaurentPolynomial (p_adic_lift_bound B y c)) (ratio_localization y c a)) =
      algebraMap (p_adic_lift_bound B y c) (LaurentPolynomial (p_adic_lift_bound B y c)) ∘ ratio_localization y c from rfl,
    aeval_algebraMap_apply, LaurentPolynomial.C_eq_algebraMap]

theorem kernel_elem_maps_to_zero {y : ι → K} (hg : algebraically_independent_graded_localization_algebra B y) (c : ι) {G : MvPolynomial ι B}
    (hG : G ∈ RingHom.ker (aeval (R := B) y)) : laurent_polynomial_eval_map y c G = 0 := by
  rw [RingHom.mem_ker] at hG
  rw [← sum_homogeneousComponent G, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [laurent_eval_homogeneous_formula c (homogeneousComponent_isHomogeneous n G)]
  have h0 : aeval (ratio_localization (B := B) y c) (homogeneousComponent n G) = 0 := by
    apply Subtype.ext
    rw [aeval_ratio_homogeneous c (homogeneousComponent_isHomogeneous n G), hg G hG n, mul_zero]
    rfl
  rw [h0, map_zero, mul_zero]

theorem laurent_eval_dehomog_eq_aeval {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) (G : MvPolynomial ι B) :
    LaurentPolynomial.eval₂ (p_adic_lift_bound B y c).val.toRingHom (Units.mk0 (y c) (hy c)) (laurent_polynomial_eval_map y c G) = aeval y G := by
  have h : (LaurentPolynomial.eval₂ (p_adic_lift_bound B y c).val.toRingHom (Units.mk0 (y c) (hy c))).comp
      (laurent_polynomial_eval_map y c).toRingHom = (aeval (R := B) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [laurent_polynomial_eval_map, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, laurent_polynomial_eval_map,
        aeval_X, LaurentPolynomial.eval₂_C_mul_T, zpow_one, Units.val_mk0]
      simp [ratio_localization, div_mul_cancel₀ _ (hy c)]
  exact congrArg (fun f => f G) h

def dehomogenization_quotient_alg_hom {y : ι → K} (hg : algebraically_independent_graded_localization_algebra B y) (c : ι) :
    MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y) →ₐ[B] LaurentPolynomial (p_adic_lift_bound B y c) :=
  Ideal.Quotient.liftₐ _ (laurent_polynomial_eval_map y c) fun _ hG => kernel_elem_maps_to_zero hg c hG

theorem dehomog_quotient_mk_apply {y : ι → K} (hg : algebraically_independent_graded_localization_algebra B y) (c : ι) (G : MvPolynomial ι B) :
    dehomogenization_quotient_alg_hom hg c (Ideal.Quotient.mk _ G) = laurent_polynomial_eval_map y c G := rfl

theorem dehomog_quotient_injective {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : algebraically_independent_graded_localization_algebra B y) (c : ι) :
    Function.Injective (dehomogenization_quotient_alg_hom hg c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [dehomog_quotient_mk_apply] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← laurent_eval_dehomog_eq_aeval hy c, ha, map_zero]

theorem dehomog_quotient_isomorphism {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : algebraically_independent_graded_localization_algebra B y) (c : ι) :
    letI := (dehomogenization_quotient_alg_hom hg c).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))
      (LaurentPolynomial (p_adic_lift_bound B y c)) := by
  let := (dehomogenization_quotient_alg_hom hg c).toRingHom.toAlgebra
  have hX : algebraMap _ (LaurentPolynomial (p_adic_lift_bound B y c)) (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)) =
      LaurentPolynomial.T 1 := by
    change laurent_polynomial_eval_map y c (X c) = _
    have h1 : ratio_localization (B := B) y c c = 1 := Subtype.ext (div_self (hy c))
    rw [laurent_polynomial_eval_map, aeval_X, h1, map_one, one_mul]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hX]
    exact (LaurentPolynomial.isUnit_T 1).pow k
  · induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, hs⟩ := hp
      obtain ⟨⟨a', s'⟩, hs'⟩ := hq
      refine ⟨⟨a * s' + a' * s, s * s'⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs hs' ⊢
      rw [← hs, ← hs']
      ring
    | C_mul_T n t =>
      obtain ⟨N, hN⟩ := localization_elem_times_pow_mem_graded hy t.2
      obtain ⟨G, hG, h_aeval_ne_zero⟩ := graded_piece_iff_homogeneous_aeval.1 (hN (N + n.toNat) (by omega))
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, ((N + n.toNat : ℕ) - n).toNat, rfl⟩⟩, ?_⟩
      change _ * algebraMap _ _ (_ ^ _) = laurent_polynomial_eval_map y c G
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one, laurent_eval_homogeneous_formula c hG]
      have ht : aeval (ratio_localization (B := B) y c) G = t := by
        apply Subtype.ext
        rw [aeval_ratio_homogeneous c hG, h_aeval_ne_zero, mul_comm, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (hy c)), mul_one]
      rw [ht, mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
      congr 2
      omega
  · rw [dehomog_quotient_injective hy hg c hab]

theorem localization_away_flat {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : algebraically_independent_graded_localization_algebra B y) (c : ι)
    (hs : Algebra.Smooth B (p_adic_lift_bound B y c)) :
    Module.Flat B (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))) := by
  classical
  let := (dehomogenization_quotient_alg_hom hg c).toRingHom.toAlgebra
  have := dehomog_quotient_isomorphism hy hg c
  have : IsScalarTower B (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y))
      (LaurentPolynomial (p_adic_lift_bound B y c)) :=
    IsScalarTower.of_algebraMap_eq fun r => ((dehomogenization_quotient_alg_hom hg c).commutes r).symm
  have : Module.Flat B (LaurentPolynomial (p_adic_lift_bound B y c)) :=
    Module.Flat.of_linearEquiv ((AddMonoidAlgebra.coeffLinearEquiv B).trans (finsuppLequivDFinsupp B))
  exact Module.Flat.of_linearEquiv ((IsLocalization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (LaurentPolynomial (p_adic_lift_bound B y c))).restrictScalars B).toLinearEquiv


theorem uniform_bound_on_fiber_powers (h : hahn_series_homogeneous.nakayama_uniform_bound_statement) [IsNoetherianRing B] [Fintype ι] [LinearOrder ι]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : algebraically_independent_graded_localization_algebra B y) (hs : ∀ c, Algebra.Smooth B (p_adic_lift_bound B y c)) :
    ∃ n₀ : ℕ, ∀ (B' : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m := by
  obtain ⟨n₀, hn₀⟩ := h B ι (RingHom.ker (aeval (R := B) y))
    (fun G hG m => by
      rw [RingHom.mem_ker] at hG ⊢
      exact hg G hG m)
    fun c => localization_away_flat hy hg c (hs c)
  exact ⟨n₀, fun B' _ _ q m hm => hn₀ B' Unit q m hm⟩

abbrev aeval_range_submodule (y : ι → K) : Submodule B K := LinearMap.range (aeval (R := B) y).toLinearMap

theorem degree_m_submodule_le_aeval_range (y : ι → K) (m : ℕ) : span_power B y m ≤ aeval_range_submodule (B := B) y := by
  intro s hs
  obtain ⟨G, -, rfl⟩ := graded_piece_iff_homogeneous_aeval.1 hs
  exact ⟨G, rfl⟩

theorem homogeneous_eval_in_ideal_smul {y : ι → K} (I : Ideal B) {H : MvPolynomial ι B} {m : ℕ}
    (hH : H.IsHomogeneous m) (hI : ∀ d, H.coeff d ∈ I) : aeval y H ∈ I • span_power B y m := by
  classical
  rw [H.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h : monomial d (H.coeff d) = H.coeff d • monomial d (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  refine Submodule.smul_mem_smul (hI d) (graded_piece_iff_homogeneous_aeval.2 ⟨_, isHomogeneous_monomial _ ?_, rfl⟩)
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hd)

theorem ideal_smul_aeval_range_characterization {y : ι → K} (I : Ideal B) {v : K}
    (boolean_component_weight : v ∈ I • aeval_range_submodule (B := B) y) : ∃ H : MvPolynomial ι B, (∀ d, H.coeff d ∈ I) ∧ aeval y H = v := by
  refine Submodule.smul_induction_on boolean_component_weight (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨H, rfl⟩ := hs
    refine ⟨C r * H, fun d => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact I.mul_mem_right _ hr
    · rw [map_mul, aeval_C, Algebra.smul_def]
      rfl
  · obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨H', h_apply_11, rfl⟩ := hz
    exact ⟨H + H', fun d => by simpa using I.add_mem (hH d) (h_apply_11 d), map_add _ _ _⟩

theorem homogeneous_eval_ideal_filtration_refinement {y : ι → K} (hg : algebraically_independent_graded_localization_algebra B y) (I : Ideal B)
    {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) (boolean_component_weight : aeval y G ∈ I • aeval_range_submodule (B := B) y) :
    aeval y G ∈ I • span_power B y m := by
  classical
  obtain ⟨H, hH, hHG⟩ := ideal_smul_aeval_range_characterization I boolean_component_weight
  have h0 := hg (G - H) (by rw [map_sub, hHG, sub_self]) m
  rw [map_sub, homogeneousComponent_eq_self hG, map_sub, sub_eq_zero] at h0
  rw [h0]
  refine homogeneous_eval_in_ideal_smul I (homogeneousComponent_isHomogeneous m H) fun d => ?_
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hH d
  · exact I.zero_mem

theorem product_filtration_degree_additive {y : ι → K} (I : Ideal B) {m n : ℕ} {s w : K} (hs : s ∈ span_power B y n)
    (hw : w ∈ I • span_power B y m) : s * w ∈ I • span_power B y (n + m) := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (product_in_valuation_ring_graded_localization_algebra hs hu)
  · rw [mul_add]
    exact add_mem hx hz

theorem division_by_power_in_ideal_smul {y : ι → K} (I : Ideal B) {n : ℕ} {w : K} (hw : w ∈ I • span_power B y n) (c : ι) :
    w / y c ^ n ∈ I • (p_adic_lift_bound B y c).toSubmodule := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (graded_elem_div_pow_mem_localization hu c)
  · rw [add_div]
    exact add_mem hx hz

section section_scope_8

variable (y : ι → K) (I : Ideal B)

def quotient_tensor_finsupp_linear_map : MvPolynomial ι B →ₗ[B]
    (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I) :=
  (TensorProduct.mk B _ (Unit →₀ B ⧸ I)).flip (Finsupp.single () 1) ∘ₗ
    (Ideal.Quotient.mkₐ B (RingHom.ker (aeval (R := B) y))).toLinearMap

theorem to_quotient_tmul_one (G : MvPolynomial ι B) :
    quotient_tensor_finsupp_linear_map y I G = Ideal.Quotient.mk _ G ⊗ₜ Finsupp.single () 1 := rfl

theorem commutes_with_X_mul (c : ι) (G : MvPolynomial ι B) :
    hahn_series_homogeneous.mult_by_variable_endomorphism _ _ c (quotient_tensor_finsupp_linear_map y I G) = quotient_tensor_finsupp_linear_map y I (X c * G) := by
  simp [hahn_series_homogeneous.mult_by_variable_endomorphism, to_quotient_tmul_one]

theorem commutes_with_X_pow_mul (c : ι) (k : ℕ) (G : MvPolynomial ι B) :
    (hahn_series_homogeneous.mult_by_variable_endomorphism _ _ c ^ k) (quotient_tensor_finsupp_linear_map y I G) = quotient_tensor_finsupp_linear_map y I (X c ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, commutes_with_X_mul, ih, pow_succ, mul_assoc]

theorem commutes_with_list_prod_X_mul (l : List ι) (G : MvPolynomial ι B) :
    (l.map (hahn_series_homogeneous.mult_by_variable_endomorphism _ _)).prod (quotient_tensor_finsupp_linear_map y I G) = quotient_tensor_finsupp_linear_map y I ((l.map X).prod * G) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, commutes_with_X_mul,
      List.map_cons, List.prod_cons, mul_assoc]

theorem commutes_with_finset_prod_X_mul [LinearOrder ι] (J : Finset ι) (G : MvPolynomial ι B) :
    hahn_series_homogeneous.ordered_product_endomorphism (hahn_series_homogeneous.mult_by_variable_endomorphism _ _) J (quotient_tensor_finsupp_linear_map y I G) =
      quotient_tensor_finsupp_linear_map y I ((∏ j ∈ J, X j) * G) := by
  have left_kernel_of_one_minus_eps : ((J.sort (· ≤ ·)).map X).prod = ∏ j ∈ J, (X j : MvPolynomial ι B) :=
    ((Finset.sort_perm_toList J _).map X).prod_eq.trans (Finset.prod_map_toList J X)
  rw [hahn_series_homogeneous.ordered_product_endomorphism, commutes_with_list_prod_X_mul, left_kernel_of_one_minus_eps]

theorem commutes_with_finset_prod_X_pow_mul [LinearOrder ι] (J : Finset ι) (k : ℕ) (G : MvPolynomial ι B) :
    (hahn_series_homogeneous.ordered_product_endomorphism (hahn_series_homogeneous.mult_by_variable_endomorphism _ _) J ^ k) (quotient_tensor_finsupp_linear_map y I G) =
      quotient_tensor_finsupp_linear_map y I ((∏ j ∈ J, X j) ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, commutes_with_finset_prod_X_mul, ih, pow_succ, mul_assoc]

theorem vanishes_iff_in_smul_module (G : MvPolynomial ι B) :
    quotient_tensor_finsupp_linear_map y I G = 0 ↔ aeval y G ∈ I • aeval_range_submodule (B := B) y := by
  let A := MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)
  let u : (Unit →₀ B ⧸ I) ≃ₗ[B] B ⧸ I :=
    LinearEquiv.ofLinearMap (Finsupp.lapply ()) (Finsupp.lsingle ()) (by ext; simp) (by ext; simp)
  let e := (LinearEquiv.lTensor A u).trans (tensorQuotEquivQuotSMul A I)
  have he : e (quotient_tensor_finsupp_linear_map y I G) = Submodule.Quotient.mk (Ideal.Quotient.mk _ G) := by
    have h1 : u (Finsupp.single () 1) = Ideal.Quotient.mk I 1 := by simp [u]
    rw [LinearEquiv.trans_apply, to_quotient_tmul_one, LinearEquiv.lTensor_tmul, h1, tensorQuotEquivQuotSMul_tmul_mk,
      one_smul]
  let κ := (Ideal.kerLiftAlg (aeval (R := B) y)).toLinearMap
  have hr : LinearMap.range κ = aeval_range_submodule (B := B) y := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, rfl⟩
    · rintro _ ⟨G, rfl⟩
      exact ⟨Ideal.Quotient.mk _ G, rfl⟩
  rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, ← hr, LinearMap.range_eq_map,
    ← Submodule.map_smul'']
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨a, ha, hae⟩
    have h2 : Ideal.kerLiftAlg (aeval (R := B) y) a = Ideal.kerLiftAlg (aeval (R := B) y) (Ideal.Quotient.mk _ G) := by
      rw [Ideal.kerLiftAlg_mk]
      exact hae
    rwa [Ideal.kerLiftAlg_injective _ h2] at ha

theorem homogeneous_maps_to_degree_component {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) :
    quotient_tensor_finsupp_linear_map y I G ∈ hahn_series_homogeneous.homogeneous_component_submodule_tensor _ _ m :=
  ⟨⟨G, hG⟩ ⊗ₜ Finsupp.single () 1, rfl⟩

theorem graded_component_surjective {m : ℕ} {z : _}
    (hz : z ∈ hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I) m) :
    ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ quotient_tensor_finsupp_linear_map y I G = z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul g p =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p ())
    have hp : p = r • Finsupp.single () 1 := by
      ext
      simp [← hr, Algebra.smul_def]
    refine ⟨r • (g : MvPolynomial ι B), (homogeneousSubmodule ι B m).smul_mem r g.2, ?_⟩
    rw [hp, LinearMap.rTensor_tmul, tmul_smul, map_smul]
    rfl
  | add x z hx hz =>
    obtain ⟨G, hG, scaled_denominator_result⟩ := hx
    obtain ⟨G', hG', h_last_component_5⟩ := hz
    exact ⟨G + G', hG.add hG', by rw [map_add, scaled_denominator_result, h_last_component_5, map_add]⟩

end section_scope_8

theorem vanishing_degree_zero_implies_trivial [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : algebraically_independent_graded_localization_algebra B y) (I : Ideal B) {m : ℕ}
    (h : hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 0 m) : ideal_divisibility_condition B y I m := by
  intro b hb hc
  obtain ⟨G, hG, rfl⟩ := graded_piece_iff_homogeneous_aeval.1 hb
  obtain ⟨N', b', -, hb'⟩ := h 0 (fun _ => quotient_tensor_finsupp_linear_map y I G)
    (fun J _ => by simpa using homogeneous_maps_to_degree_component y I hG) fun J left_kernel_of_one_minus_eps => by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 left_kernel_of_one_minus_eps
      obtain ⟨N, hN⟩ := localized_ideal_elem_times_pow_mem_graded_smul hy I (hc j)
      refine ⟨N, ?_⟩
      simp only [hahn_series_homogeneous.alternating_sum_operator, Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ite_false,
        Finset.card_empty, pow_zero, one_smul, Module.End.one_apply]
      rw [commutes_with_finset_prod_X_pow_mul, vanishes_iff_in_smul_module, Finset.prod_singleton, map_mul, map_pow, aeval_X]
      have h1 := hN (m + N) (by omega)
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy j)), mul_comm] at h1
      exact Submodule.smul_mono le_rfl (degree_m_submodule_le_aeval_range y _) h1
  have h0 := hb' ∅ Finset.card_empty
  simp only [hahn_series_homogeneous.alternating_sum_operator, Finset.sum_empty] at h0
  rw [commutes_with_finset_prod_X_pow_mul, Finset.prod_empty, one_pow, one_mul, vanishes_iff_in_smul_module] at h0
  exact homogeneous_eval_ideal_filtration_refinement hg I hG h0

theorem cross_ratio_clearing_denominators {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {m N : ℕ} {t : ι → K}
    (h_step : ∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (p_adic_lift_bound B y c ⊔ p_adic_lift_bound B y c').toSubmodule)
    (a a' : ι) :
    ∃ N', (y a * y a') ^ N' * (y a ^ N * (t a' * y a' ^ (m + N)) - y a' ^ N * (t a * y a ^ (m + N))) ∈
      I • aeval_range_submodule (B := B) y := by
  obtain ⟨N₁, h₁⟩ := join_ideal_localization_ratio_power_exists hy I (h_step a a')
  obtain ⟨N₂, h₂⟩ := localized_ideal_elem_times_pow_mem_graded_smul hy I h₁
  refine ⟨N₁ + N₂, ?_⟩
  have h₃ := Submodule.neg_mem _
    (product_filtration_degree_additive I (power_in_valuation_ring y a' (N₂ + N)) (h₂ (N₁ + m + N₁ + N₂ + N) (by omega)))
  convert Submodule.smul_mono le_rfl (degree_m_submodule_le_aeval_range y _) h₃ using 1
  have := hy a
  have := hy a'
  rw [div_pow, div_pow]
  field_simp
  ring

theorem two_variable_determinant_formula [LinearOrder ι] {y : ι → K} (I : Ideal B) {N : ℕ} {G : ι → MvPolynomial ι B}
    {z : Finset ι → (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I)}
    (hz : ∀ a, z {a} = quotient_tensor_finsupp_linear_map y I (G a)) {a a' : ι} (hlt : a < a') :
    hahn_series_homogeneous.alternating_sum_operator (hahn_series_homogeneous.mult_by_variable_endomorphism _ _) N z {a, a'} = quotient_tensor_finsupp_linear_map y I (X a ^ N * G a' - X a' ^ N * G a) := by
  have e₁ : ({a, a'} : Finset ι).erase a = {a'} := Finset.erase_insert (by simpa using hlt.ne)
  have e₂ : ({a, a'} : Finset ι).erase a' = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hlt.ne')
  rw [hahn_series_homogeneous.alternating_sum_operator, Finset.sum_pair hlt.ne, e₁, e₂, hz, hz, commutes_with_X_pow_mul,
    commutes_with_X_pow_mul, map_sub]
  simp [Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt, sub_eq_add_neg]

theorem vanishing_degree_one_implies_trivial [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : algebraically_independent_graded_localization_algebra B y) (I : Ideal B) {m : ℕ}
    (h : hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 1 m) : approximation_property_graded_localization_algebra B y I m := by
  classical
  intro t ht h_step
  obtain ⟨N, hN⟩ : ∃ N, ∀ c, t c * y c ^ (m + N) ∈ span_power B y (m + N) := by
    choose N hN using fun c => localization_elem_times_pow_mem_graded hy (ht c)
    exact ⟨∑ c, N c, fun c => hN c _ (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (Nat.le_add_left _ _))⟩
  choose G hG h_g_exists using fun c => graded_piece_iff_homogeneous_aeval.1 (hN c)
  let z : Finset ι → _ := fun J => if J.card = 1 then quotient_tensor_finsupp_linear_map y I (∑ a ∈ J, G a) else 0
  have hz : ∀ a, z {a} = quotient_tensor_finsupp_linear_map y I (G a) := fun a => by simp [z]
  have h_lift_preserves_pair : ∀ a a', a < a' → ∃ N', (hahn_series_homogeneous.ordered_product_endomorphism (hahn_series_homogeneous.mult_by_variable_endomorphism _ _) {a, a'} ^ N')
      (hahn_series_homogeneous.alternating_sum_operator (hahn_series_homogeneous.mult_by_variable_endomorphism _ _) N z {a, a'}) = 0 := by
    intro a a' hlt
    obtain ⟨N', hN'⟩ := cross_ratio_clearing_denominators (N := N) hy I h_step a a'
    refine ⟨N', ?_⟩
    rw [two_variable_determinant_formula I hz hlt, commutes_with_finset_prod_X_pow_mul, vanishes_iff_in_smul_module]
    simpa [Finset.prod_pair hlt.ne, h_g_exists] using hN'
  obtain ⟨N', b', obtained_component_2, hb'⟩ := h N z (fun J left_kernel_of_one_minus_eps => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 left_kernel_of_one_minus_eps
      rw [hz, one_mul]
      exact homogeneous_maps_to_degree_component y I (hG a)) fun J left_kernel_of_one_minus_eps => by
    obtain ⟨a, a', kernel_nonzero, rfl⟩ := Finset.card_eq_two.1 left_kernel_of_one_minus_eps
    rcases kernel_nonzero.lt_or_gt with hlt | hlt
    · exact h_lift_preserves_pair a a' hlt
    · rw [Finset.pair_comm]
      exact h_lift_preserves_pair a' a hlt
  obtain ⟨G₀, hG₀, graded_component_surj⟩ := graded_component_surjective y I
    (by simpa using obtained_component_2 ∅ (by simp))
  refine ⟨aeval y G₀, graded_piece_iff_homogeneous_aeval.2 ⟨G₀, hG₀, rfl⟩, fun c => ?_⟩
  have h₁ := hb' {c} (Finset.card_singleton c)
  rw [hz, commutes_with_finset_prod_X_pow_mul, hahn_series_homogeneous.alternating_sum_operator, Finset.sum_singleton, Finset.erase_singleton, ← graded_component_surj,
    commutes_with_X_pow_mul] at h₁
  simp only [Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty, pow_zero, one_smul,
    Finset.prod_singleton] at h₁
  rw [← sub_eq_zero, ← map_sub, vanishes_iff_in_smul_module] at h₁
  have hd : (X c ^ N' * G c - X c ^ (N + N') * G₀).IsHomogeneous (m + N + N') := by
    refine IsHomogeneous.sub ?_ ?_
    · convert (isHomogeneous_X_pow c N').mul (hG c) using 1
      ring
    · convert (isHomogeneous_X_pow c (N + N')).mul hG₀ using 1
      ring
  have h₂ := Submodule.neg_mem _ (division_by_power_in_ideal_smul I (homogeneous_eval_ideal_filtration_refinement hg I hd h₁) c)
  convert h₂ using 1
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, h_g_exists]
  have := hy c
  field_simp
  ring

end bounded_height_framework.gaussian_theta_transformations
