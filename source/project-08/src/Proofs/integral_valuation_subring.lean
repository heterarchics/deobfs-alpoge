import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_integral_finite_generation

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem is_integral_mono_subalgebra_valuation_integral_finite_generation {R A : Subalgebra k K} (h : R ≤ A) {y : K} (hy : IsIntegral R y) :
    IsIntegral A y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem fiber_finite_height_one {A B : Subalgebra k K} (hAB : A ≤ B) [Algebra.FiniteType k B]
    (hint : ∀ b ∈ B, IsIntegral A b) :
    ∃ N : Submodule A K, N.FG ∧ ∀ y, y ∈ N ↔ y ∈ B := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  set S : Set K := Subtype.val '' (s : Set B) with hS
  have hSB : ∀ y ∈ S, y ∈ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  refine ⟨(Algebra.adjoin A S).toSubmodule,
    fg_adjoin_of_finite (s.finite_toSet.image _) (fun y hy => hint y (hSB y hy)), fun y => ?_⟩
  constructor
  · intro hy
    change y ∈ Algebra.adjoin A S at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hSB x hx
    | algebraMap a => exact hAB a.2
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  · intro hy
    have h1 : B = Algebra.adjoin k S := by
      rw [hS, ← Subalgebra.coe_val, Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
    have h2 : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [h1] at hy
    exact h2 hy

theorem valuation_unit_clearing_denominators {A B : Subalgebra k K} (W : ValuationSubring K) (hAB : A ≤ B)
    (h_wronskian_vanish : ∀ b ∈ B, b ∈ W) [Algebra.FiniteType k B] (hint : ∀ b ∈ B, IsIntegral A b)
    (p₁ p₂ : A) (h₁ : W.valuation (p₁ : K) < 1) (h₂ : W.valuation (p₂ : K) < 1)
    (hcov : ∀ b ∈ B, ∃ a ∈ A, ∃ β ∈ B, ∃ γ ∈ B, b = a + p₁ * β + p₂ * γ) :
    ∃ u ∈ A, W.valuation u = 1 ∧ ∀ b ∈ B, u * b ∈ A := by
  obtain ⟨N, h_noetherian, hN⟩ := fiber_finite_height_one hAB hint
  set P : Submodule A K := 1
  set I : Ideal A := Ideal.span {p₁, p₂}
  have hle : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, β, hβ, γ, hγ, rfl⟩ := hcov b ((hN b).1 hb)
    refine ⟨p₁ • β + p₂ • γ, Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN β).2 hβ))
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN γ).2 hγ)), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_one.2 ⟨⟨-a, A.neg_mem ha⟩, ?_⟩
    simp only [Algebra.smul_def]
    change -a = _
    simp
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (h_noetherian.map _) hle
  have implies_sum_bounds : ∀ c : A, W.valuation (c : K) ≤ 1 := fun c =>
    (W.valuation_le_one_iff _).2 (h_wronskian_vanish _ (hAB c.2))
  have hI : W.valuation ((r - 1 : A) : K) < 1 := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr1
    rw [← hcd]
    push_cast
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (implies_sum_bounds c)) h₁
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (implies_sum_bounds d)) h₂
  refine ⟨r, r.2, ?_, fun b hb => ?_⟩
  · have : (r : K) = 1 + ((r - 1 : A) : K) := by push_cast; ring
    rw [this, W.valuation.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  · have := hr _ (Submodule.mem_map_of_mem ((hN b).2 hb))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 this
    rw [Algebra.smul_def] at hy
    change _ = (r : K) * b at hy
    rw [← hy]
    exact y.2

theorem relation_descend {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem valuation_base_field_eq_one {P : ValuationSubring K} (hP : ∀ c : k, algebraMap k K c ∈ P) {c : k}
    (hc : c ≠ 0) : P.valuation (algebraMap k K c) = 1 := by
  have h1 := hP c
  have h2 := hP c⁻¹
  have hu : IsUnit (⟨algebraMap k K c, h1⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨_, h2⟩ : P) (Subtype.ext (by
      change algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.valuation_eq_one_iff _).1 hu

theorem inverse_not_in_valuation_subring {P : ValuationSubring K} {f : K} (hf : f ≠ 0) :
    f⁻¹ ∉ P ↔ P.valuation f < 1 := by
  rw [← P.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hf), inv_inv]

theorem valuation_eq_one_implies_nonzero {P : ValuationSubring K} {f : K} (h : P.valuation f = 1) : f ≠ 0 := by
  rintro rfl
  simp at h

variable [PerfectField k]

theorem adjoin_valuation_unit_existence (intro_hyp : transcendental_valuation_structure) (h_open_prop : dedekind_valuation_properties) (hPa : cone_module_product_expansion) (hPl : ramification_filtration)
    (h_prob : transcendental_extension_field_extension_valuation k K) (t : K) (W : ValuationSubring K) (ht : transcendental_separable_field_extension_valuation k t)
    (hW : Over k W) (h_local_bound_5 : t ∈ W) (w_ne_top : W ≠ ⊤) :
    ∃ x ∈ convex_closure k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      ∀ b ∈ convex_closure k t, u * b ∈ Algebra.adjoin k {t, x} := by
  classical
  set B := convex_closure k t with b_def
  obtain ⟨⟨h_periodic_affine, -, -⟩, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, -⟩ := intro_hyp k K h_prob t ht.1
  have h_wronskian_vanish : ∀ b ∈ B, b ∈ W := fun b hb => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat W hW).2 h_local_bound_5 hb
  have : Algebra.FiniteType k B := h_periodic_affine.finiteType
  have : IsDedekindDomain B := h_periodic_affine.is_dedekind_domain
  obtain ⟨h_obt, h_middle_component_2, h_fraction_result⟩ := h_open_prop K B.toSubring h_periodic_affine.is_dedekind_domain h_periodic_affine.fraction
  have h_teichmuller_lift : ∀ f : K, (∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → f ∈ P) → f ∈ B :=
    fun f h => h_obt B.toSubring le_rfl f h
  have bound_witness : (B.toSubring : Set K) ⊆ W := fun b hb => h_wronskian_vanish b hb
  have : IsDiscreteValuationRing W := (((hPl k K h_prob).2.2.2 W hW).1 w_ne_top).1
  obtain ⟨ϖ, h_mem_comap, h_varpi_ne_zero, deficiency_eq_one, hϖ⟩ : ∃ ϖ ∈ B, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      ∀ f : K, W.valuation f < 1 → ∃ w : K, W.valuation w ≤ 1 ∧ f = w * ϖ := by
    obtain ⟨pi_ne_zero_3, pi_ne_zero_2⟩ := IsDiscreteValuationRing.exists_irreducible W
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer pi_ne_zero_3).1 pi_ne_zero_2
    obtain ⟨s, hs, integrality_under_hasse_derivative_property, h_unit_valuation⟩ := (h_fraction_result W bound_witness).1 (pi_ne_zero_3 : K) pi_ne_zero_3.2
    have hs0 : s ≠ 0 := valuation_eq_one_implies_nonzero integrality_under_hasse_derivative_property
    have h_ne_zero_13 : (pi_ne_zero_3 : K) ≠ 0 := fun h => pi_ne_zero_2.ne_zero (Subtype.ext h)
    refine ⟨s * pi_ne_zero_3, h_unit_valuation, mul_ne_zero hs0 h_ne_zero_13, ?_, fun f hf => ?_⟩
    · rw [map_mul, integrality_under_hasse_derivative_property, one_mul]
      exact (W.valuation_lt_one_iff pi_ne_zero_3).1 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
    · have h_orthogonal_3 : f ∈ W := (W.valuation_le_one_iff f).1 hf.le
      have hm : (⟨f, h_orthogonal_3⟩ : W) ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff _).2 hf
      rw [hmax] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a * s⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv₀, integrality_under_hasse_derivative_property, inv_one, mul_one]
        exact (W.valuation_le_one_iff _).2 a.2
      · have : f = a * pi_ne_zero_3 := (congrArg Subtype.val ha).symm
        rw [this]
        field_simp
  have h_valuation_bound_3 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation ϖ := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := hϖ f hf
    rw [map_mul]
    exact mul_le_of_le_one_left' hw
  set φ : B →+* W := (B.val.toRingHom).codRestrict W (fun b => h_wronskian_vanish b b.2)
  set Q : Ideal B := (IsLocalRing.maximalIdeal W).comap φ
  have h_valuation_iff : ∀ b : B, b ∈ Q ↔ W.valuation (b : K) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  have h_q_maximal : Q.IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    have : (⟨ϖ, h_mem_comap⟩ : B) ∈ Q := (h_valuation_iff _).2 deficiency_eq_one
    rw [h, Ideal.mem_bot] at this
    exact h_varpi_ne_zero (congrArg Subtype.val this)
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  have : Algebra.IsSeparable k (B ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have main_conjunction_third_group_holds : ∀ (b : B) (p : k[X]),
      Ideal.Quotient.mk Q (aeval b p) = aeval (Ideal.Quotient.mk Q b) p :=
    fun b p => (aeval_algHom_apply (Ideal.Quotient.mkₐ k Q) b p).symm
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element k (B ⧸ Q)
  obtain ⟨α, h_adjoin_top, alpha_ne_zero⟩ : ∃ α : B ⧸ Q, k⟮α⟯ = ⊤ ∧ α ≠ 0 := by
    by_cases h : α0 = 0
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [IntermediateField.adjoin_one, ← hα0, h, IntermediateField.adjoin_zero]
    · exact ⟨α0, hα0, h⟩
  have hgen : ∀ z : B ⧸ Q, ∃ p : k[X], aeval α p = z := by
    intro z
    have : z ∈ (k⟮α⟯).toSubalgebra := by rw [h_adjoin_top]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set g := minpoly k α with g_def
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable k α
  have hg0 : g.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral α) alpha_ne_zero
  have adjoin_decomp_witness : aeval α g = 0 := minpoly.aeval k α
  have h_teichmuller_zero : t ∈ B := by
    rw [b_def, convex_closure, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
      (x := ⟨t, Algebra.subset_adjoin rfl⟩)
  set auxiliary_expr_a23 : B := ⟨t, h_teichmuller_zero⟩
  set gauss_theta_def := minpoly k (Ideal.Quotient.mk Q auxiliary_expr_a23)
  set lifting_map : K := aeval t gauss_theta_def with aeval_def_2
  have mem_b : lifting_map ∈ B := by
    rw [aeval_def_2, show t = (auxiliary_expr_a23 : K) from rfl, ← aeval_subalgebra_coe]
    exact (aeval auxiliary_expr_a23 gauss_theta_def).2
  have h_val_lt_one_12 : W.valuation lifting_map < 1 := by
    have : aeval auxiliary_expr_a23 gauss_theta_def ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, main_conjunction_third_group_holds]
      exact minpoly.aeval k _
    rw [h_valuation_iff, aeval_subalgebra_coe] at this
    exact this
  have h_nonzero_2 : lifting_map ≠ 0 := fun h0 =>
    ht.1 ⟨gauss_theta_def, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), h0⟩

  have h_irreducible_dim3 : ∀ b ∈ B, W.valuation b ≤ 1 := fun b hb => (W.valuation_le_one_iff b).2 (h_wronskian_vanish b hb)
  have hcoe : ∀ (b : B) (p : k[X]), ((aeval b p : B) : K) = aeval (b : K) p :=
    fun b p => aeval_subalgebra_coe p B b
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨x1, h_quotient_eq, hx1⟩ : ∃ x1 : B, Ideal.Quotient.mk Q x1 = α ∧
      ¬ W.valuation (aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    set h_set_b : B := ⟨ϖ, h_mem_comap⟩
    have mem_q : h_set_b ∈ Q := (h_valuation_iff _).2 deficiency_eq_one
    have e0 := hcon x0 hx0
    have e1 := hcon (x0 + h_set_b) (by rw [map_add, hx0, Ideal.Quotient.eq_zero_iff_mem.2 mem_q, add_zero])
    obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap k B)) x0 h_set_b
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
    have hc' := congrArg Subtype.val hc
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe] at hc' e1
    have key : aeval (x0 : K) (derivative g) * ϖ =
        aeval ((x0 : K) + ϖ) g - aeval (x0 : K) g - (c : K) * ϖ ^ 2 := by
      rw [hc']
      ring
    have hle : W.valuation (aeval (x0 : K) (derivative g)) * W.valuation ϖ ≤
        W.valuation ϖ * W.valuation ϖ := by
      rw [← map_mul, key, ← pow_two]
      refine W.valuation.map_sub_le (W.valuation.map_sub_le e1 e0) ?_
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_left' (h_irreducible_dim3 _ c.2)
    have homogeneous_poly_deriv_at_zero : W.valuation (aeval (x0 : K) (derivative g)) < 1 :=
      lt_of_le_of_lt (relation_descend (by simpa using h_varpi_ne_zero) hle) deficiency_eq_one
    have : Ideal.Quotient.mk Q (aeval x0 (derivative g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((h_valuation_iff _).2 (by rwa [hcoe]))
    rw [main_conjunction_third_group_holds, hx0] at this
    exact hsep.aeval_derivative_ne_zero adjoin_decomp_witness this

  have h_log_norm_eq : ∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → lifting_map ∈ P := fun P hP => hP mem_b
  set S : Finset (ValuationSubring K) := (h_middle_component_2 lifting_map⁻¹).toFinset with h_s_def_3
  have kernel_in_ideal : ∀ P, P ∈ S ↔ (B.toSubring : Set K) ⊆ P ∧ P.valuation lifting_map < 1 := by
    intro P
    rw [h_s_def_3, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, inverse_not_in_valuation_subring h_nonzero_2]
  have h_tau : W ∈ S := (kernel_in_ideal W).2 ⟨bound_witness, h_val_lt_one_12⟩
  have sq_ne_zero : lifting_map ^ 2 ≠ 0 := pow_ne_zero 2 h_nonzero_2
  obtain ⟨x, hxS, h_x_ne_zero⟩ := hPa K B.toSubring h_periodic_affine.is_dedekind_domain h_periodic_affine.fraction S
    (fun P => if P = W then (x1 : K) else 0) (lifting_map ^ 2)⁻¹ (fun P hP => ((kernel_in_ideal P).1 hP).1)
  have hsplit : ∀ P : ValuationSubring K, ∀ a : K,
      x - a = lifting_map ^ 2 * ((lifting_map ^ 2)⁻¹ * (x - a)) := fun P a => by field_simp
  have hxB : x ∈ B := h_teichmuller_lift x fun P hP => by
    by_cases h_weighted_homog_sum : P ∈ S
    · have h_in_annihilator : (if P = W then (x1 : K) else 0) ∈ P := by
        split_ifs
        · exact hP x1.2
        · exact P.zero_mem
      have := add_mem h_in_annihilator (mul_mem (pow_mem (h_log_norm_eq P hP) 2) (hxS P h_weighted_homog_sum))
      rwa [← hsplit P, add_sub_cancel] at this
    · exact h_x_ne_zero P h_weighted_homog_sum hP
  have hxW : W.valuation (x - x1) ≤ W.valuation ϖ ^ 2 := by
    have h1 := hxS W h_tau
    rw [if_pos rfl] at h1
    rw [hsplit W, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h1))
      (pow_le_pow_left' (h_valuation_bound_3 _ h_val_lt_one_12) 2)
  have hxP : ∀ P ∈ S, P ≠ W → P.valuation x < 1 := by
    intro P h_weighted_homog_sum h_meromorphic_entries
    have h1 := hxS P h_weighted_homog_sum
    rw [if_neg h_meromorphic_entries, sub_zero] at h1
    have : x = lifting_map ^ 2 * ((lifting_map ^ 2)⁻¹ * x) := by field_simp
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 h1))
      (pow_lt_one' ((kernel_in_ideal P).1 h_weighted_homog_sum).2 two_ne_zero)
  set hx_lower_bound : B := ⟨x, hxB⟩
  have h_exists_element : W.valuation ϖ ^ 2 < 1 := pow_lt_one' deficiency_eq_one two_ne_zero
  have h_x_exists_2 : Ideal.Quotient.mk Q hx_lower_bound = α := by
    rw [← h_quotient_eq, Ideal.Quotient.eq, h_valuation_iff]
    exact lt_of_le_of_lt hxW h_exists_element

  have h_nonvanishing_2 : ∀ p : k[X], aeval x p ∈ B := fun p => by
    rw [show x = (hx_lower_bound : K) from rfl, ← hcoe]
    exact (aeval hx_lower_bound p).2
  obtain ⟨hx, h_x_def⟩ : ∃ y : K, y = aeval x g := ⟨_, rfl⟩
  have hx_in_b : hx ∈ B := h_x_def ▸ h_nonvanishing_2 g
  have hdiff : W.valuation (hx - aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub hx_lower_bound x1 (g.map (algebraMap k B))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hd
    have hd' := congrArg Subtype.val hd
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe] at hd'
    rw [h_x_def, show x = (hx_lower_bound : K) from rfl, hd', map_mul]
    exact le_trans (mul_le_of_le_one_right' (h_irreducible_dim3 _ d.2)) hxW
  have h_val_lt_one_8 : W.valuation hx < 1 := by
    have : aeval hx_lower_bound g ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, main_conjunction_third_group_holds, h_x_exists_2, adjoin_decomp_witness]
    rw [h_valuation_iff, hcoe] at this
    rwa [h_x_def]
  have h_valuation_bound_16 : ¬ W.valuation hx ≤ W.valuation ϖ ^ 2 := fun h => hx1 (by
    have e : aeval (x1 : K) g = hx - (hx - aeval (x1 : K) g) := by ring
    rw [e]
    exact W.valuation.map_sub_le h hdiff)
  have h_hx_ne_zero : hx ≠ 0 := fun h0 => h_valuation_bound_16 (by rw [h0, map_zero]; exact zero_le')
  have valuation_max : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation hx := by
    obtain ⟨w, hw, hwe⟩ := hϖ hx h_val_lt_one_8
    have hw1 : W.valuation w = 1 := by
      refine le_antisymm hw (not_lt.1 fun hlt => h_valuation_bound_16 ?_)
      obtain ⟨w', hw', h_sum_eq_min⟩ := hϖ w hlt
      rw [hwe, h_sum_eq_min, map_mul, map_mul, pow_two, mul_assoc]
      exact mul_le_of_le_one_left' hw'
    intro f hf
    rw [hwe, map_mul, hw1, one_mul]
    exact h_valuation_bound_3 f hf
  have germ_hom_is_unit : ∀ P ∈ S, P ≠ W → P.valuation hx = 1 := by
    intro P h_weighted_homog_sum h_meromorphic_entries
    have hP := ((kernel_in_ideal P).1 h_weighted_homog_sum).1
    have h_degree_bound_11 : ∀ c : k, algebraMap k K c ∈ P := fun c => hP (B.algebraMap_mem c)
    have e := congrArg (aeval x) (divX_mul_X_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    rw [h_x_def, ← e]
    refine (P.valuation.map_add_eq_of_lt_right ?_).trans (valuation_base_field_eq_one h_degree_bound_11 hg0)
    rw [valuation_base_field_eq_one h_degree_bound_11 hg0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP (h_nonvanishing_2 _))))
      (hxP P h_weighted_homog_sum h_meromorphic_entries)

  have h_eventually_covered : ∀ q ∈ B, W.valuation q < 1 → ∃ β ∈ B, ∃ γ ∈ B, q = lifting_map * β + hx * γ := by
    intro q h_choose_property integral_valued_implies_bounded_denominator
    have neg_j_tau_product : ∀ P ∈ S, q / hx ∈ P := by
      intro P hP
      rw [← P.valuation_le_one_iff, map_div₀]
      by_cases h_meromorphic_entries : P = W
      · subst h_meromorphic_entries
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using h_hx_ne_zero))).2 (valuation_max q integral_valued_implies_bounded_denominator)
      · rw [germ_hom_is_unit P hP h_meromorphic_entries, div_one, P.valuation_le_one_iff]
        exact ((kernel_in_ideal P).1 hP).1 h_choose_property
    obtain ⟨γ, h_gamma_exists_3, h_gamma_exists⟩ := hPa K B.toSubring h_periodic_affine.is_dedekind_domain h_periodic_affine.fraction S
      (fun _ => q / hx) lifting_map⁻¹ (fun P hP => ((kernel_in_ideal P).1 hP).1)
    have gamma_in_basis : γ ∈ B := h_teichmuller_lift γ fun P hP => by
      by_cases h_weighted_homog_sum : P ∈ S
      · have e : γ = q / hx + lifting_map * (lifting_map⁻¹ * (γ - q / hx)) := by field_simp; ring
        rw [e]
        exact add_mem (neg_j_tau_product P h_weighted_homog_sum) (mul_mem (h_log_norm_eq P hP) (h_gamma_exists_3 P h_weighted_homog_sum))
      · exact h_gamma_exists P h_weighted_homog_sum hP
    refine ⟨(q - hx * γ) / lifting_map, h_teichmuller_lift _ fun P hP => ?_, γ, gamma_in_basis, by field_simp; ring⟩
    by_cases h_weighted_homog_sum : P ∈ S
    · have e : (q - hx * γ) / lifting_map = -hx * (lifting_map⁻¹ * (γ - q / hx)) := by field_simp; ring
      rw [e]
      exact mul_mem (neg_mem (hP hx_in_b)) (h_gamma_exists_3 P h_weighted_homog_sum)
    · have hinv : lifting_map⁻¹ ∈ P := by
        by_contra hc
        exact h_weighted_homog_sum ((kernel_in_ideal P).2 ⟨hP, (inverse_not_in_valuation_subring h_nonzero_2).1 hc⟩)
      rw [div_eq_mul_inv]
      exact mul_mem (sub_mem (hP h_choose_property) (mul_mem (hP hx_in_b) (hP gamma_in_basis))) hinv
  have hsx : ({x} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert_of_mem t rfl)
  have hst : ({t} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert t {x})
  have hAB : Algebra.adjoin k {t, x} ≤ B := Algebra.adjoin_le (by
    rintro y (rfl | rfl)
    exacts [h_teichmuller_zero, hxB])
  have hint : ∀ b ∈ B, IsIntegral (Algebra.adjoin k {t, x}) b := by
    intro b hb
    rw [b_def, convex_closure, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hb
    exact is_integral_mono_subalgebra_valuation_integral_finite_generation (Algebra.adjoin_mono hst) hb
  have hA1 : lifting_map ∈ Algebra.adjoin k {t, x} :=
    Algebra.adjoin_mono hst (aeval_mem_adjoin_singleton k t)
  have hA2 : hx ∈ Algebra.adjoin k {t, x} :=
    h_x_def ▸ Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x)
  obtain ⟨u, h_u_leq_abs_a, hu1, select_local_pick_structure⟩ := valuation_unit_clearing_denominators W hAB h_wronskian_vanish hint ⟨lifting_map, hA1⟩ ⟨hx, hA2⟩ h_val_lt_one_12 h_val_lt_one_8 (by
    intro b hb
    obtain ⟨p, hp⟩ := hgen (Ideal.Quotient.mk Q ⟨b, hb⟩)
    have hq : W.valuation (b - aeval x p) < 1 := by
      have : (⟨b, hb⟩ - aeval hx_lower_bound p : B) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, main_conjunction_third_group_holds, h_x_exists_2, hp, sub_self]
      have := (h_valuation_iff _).1 this
      rw [Subalgebra.coe_sub, hcoe] at this
      exact this
    obtain ⟨β, hβ, γ, hγ, h_approx_2⟩ := h_eventually_covered _ (B.sub_mem hb (h_nonvanishing_2 p)) hq
    refine ⟨aeval x p, Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x), β, hβ, γ, hγ, ?_⟩
    change b = aeval x p + lifting_map * β + hx * γ
    linear_combination h_approx_2)
  exact ⟨x, hxB, u, h_u_leq_abs_a, hu1, select_local_pick_structure⟩

end valuation_integral_finite_generation

theorem valuation_integral_finite_generation : intermediate_field_evaluation := by
  intro _ _ intro_hyp h_open_prop hPa hPl k K _ _ _ _ h_prob t W ht hW h_local_bound_5
  by_cases w_ne_top : W = ⊤
  · obtain ⟨W', hW', hinv⟩ : ∃ W' : ValuationSubring K, Over k W' ∧ t⁻¹ ∉ W' := by
      by_contra hcon
      push_neg at hcon
      exact ht.1 (IsAlgebraic.inv_iff.1 (((hPl k K h_prob).2.1 t⁻¹).1 hcon))
    have h_t_in_component : t ∈ W' := (W'.mem_or_inv_mem t).resolve_right hinv
    have h_ne_top : W' ≠ ⊤ := fun h => hinv (h ▸ trivial)
    obtain ⟨x, hx, u, hu, hu1, select_local_pick_structure⟩ :=
      valuation_integral_finite_generation.adjoin_valuation_unit_existence intro_hyp h_open_prop hPa hPl h_prob t W' ht hW' h_t_in_component h_ne_top
    refine ⟨x, hx, u, hu, ?_, select_local_pick_structure⟩
    subst w_ne_top
    have hu0 : u ≠ 0 := valuation_integral_finite_generation.valuation_eq_one_implies_nonzero hu1
    exact (ValuationSubring.valuation_eq_one_iff ⊤ ⟨u, trivial⟩).1
      (IsUnit.of_mul_eq_one (⟨u⁻¹, trivial⟩ : (⊤ : ValuationSubring K))
        (Subtype.ext (mul_inv_cancel₀ hu0)))
  · exact valuation_integral_finite_generation.adjoin_valuation_unit_existence intro_hyp h_open_prop hPa hPl h_prob t W ht hW h_local_bound_5 w_ne_top

end bounded_height_framework.smooth_proper_integral_curve
