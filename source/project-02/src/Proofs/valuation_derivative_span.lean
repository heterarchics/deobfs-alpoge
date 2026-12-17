import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace valuation_subring_derivative_span
open height_bound_conjectures_2 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem scalar_closure_of_R {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ submodule_span_differential F m (W : Set K)) : w • ω ∈ submodule_span_differential F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem top_mem_D (m : ℕ) (t s : K) :
    s • omega_tprod F m (D F K t) ∈ submodule_span_differential F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem unit_valuation_implies_inverse_in_subring_valuation_subring_derivative_span (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_one_iff_inverse_in_subring (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem valuation_of_algebraMap_is_one (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  valuation_one_iff_inverse_in_subring W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem constant_map_order_zero (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (valuation_adjoin_subalgebra j) F⸨X⸩ :=
  Submodule.span (valuation_adjoin_subalgebra j) (Set.range fun a : Fin m → valuation_adjoin_subalgebra j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem product_of_derivatives_in_S (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (valuation_adjoin_subalgebra j)
      (Set.range fun a : valuation_adjoin_subalgebra j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (product_of_derivatives_in_S j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem S_element_factorization (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : valuation_adjoin_subalgebra j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (house_pow_le_pow_house : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • omega_tprod F m (D F K t))
    (W : ValuationSubring K) (h_intro_var_34 : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • omega_tprod F m (D F K t) ∈ submodule_span_differential F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf differentiability_of_specific_matrix_map using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← differentiability_of_specific_matrix_map i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← house_pow_le_pow_house d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => h_intro_var_34 (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, differentiability_of_specific_matrix_map⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← differentiability_of_specific_matrix_map, map_mul, mul_assoc]
    · rw [mul_smul]; exact scalar_closure_of_R W (h_intro_var_34 hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem valuation_witness_in_subalgebra (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ valuation_adjoin_subalgebra j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (house_pow_le_pow_house : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • omega_tprod F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • omega_tprod F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • omega_tprod F m (D F K t) ∈ submodule_span_differential F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (omega_tprod F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • omega_tprod F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ submodule_span_differential F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, frame_derivative_formula, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, frame_derivative_formula, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, sc_property, hscv, h_local_bound_8⟩ := hloc c hc
    choose value_group_s h_group_val hsuv h_value_group using fun i => hloc (u i) (hu i)
    have h_abs_norm_eq : (∏ i, value_group_s i) ∈ R := Subalgebra.prod_mem R fun i _ => h_group_val i
    set index_three := sc * ∏ i, value_group_s i with corollary_Q
    have h_index_in_ring : index_three ∈ R := R.mul_mem sc_property h_abs_norm_eq
    have h_valuation_eq_one : W.valuation index_three = 1 := by
      rw [corollary_Q, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have idx3_c_in_r : index_three * c ∈ R := by
      rw [corollary_Q, mul_right_comm]; exact R.mul_mem h_local_bound_8 h_abs_norm_eq
    have h_index_three_mem : ∀ i, index_three * u i ∈ R := by
      intro i
      rw [corollary_Q, ← Finset.mul_prod_erase Finset.univ value_group_s (Finset.mem_univ i)]
      have : sc * (value_group_s i * ∏ k ∈ Finset.univ.erase i, value_group_s k) * u i =
          (value_group_s i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, value_group_s k) := by ring
      rw [this]
      exact R.mul_mem (h_value_group i) (R.mul_mem sc_property (Subalgebra.prod_mem R fun k _ => h_group_val k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep index_three
    choose block_index_injection explicit_5x5_matrix using fun i => hsep (index_three * u i)
    have hrel : ∀ i, index_three ^ 2 * d i = index_three * block_index_injection i - index_three * u i * e0 := by
      intro i
      have h1 : D F K (index_three * u i) = (index_three * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((explicit_5x5_matrix i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • omega_tprod F m (D F K t) := by
        simp_rw [hd]; rw [house_pow_le_pow_house, smul_smul]
      rw [this, he]
    refine ⟨index_three * index_three ^ (2 * m), R.mul_mem h_index_in_ring (R.pow_mem h_index_in_ring _), by
      rw [map_mul, map_pow, h_valuation_eq_one, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (index_three ^ 2 * d i) * dt ∈ Submodule.span (valuation_adjoin_subalgebra j)
        (Set.range fun a : valuation_adjoin_subalgebra j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (index_three ^ 2 * d i) * dt =
          (⟨j index_three, hRA _ h_index_in_ring⟩ : valuation_adjoin_subalgebra j) • LaurentSeries.derivative F (j (index_three * u i)) -
          (⟨j (index_three * u i), hRA _ (h_index_three_mem i)⟩ : valuation_adjoin_subalgebra j) • LaurentSeries.derivative F (j index_three) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (explicit_5x5_matrix i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (h_index_three_mem i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ h_index_in_ring⟩, rfl⟩))
    have H_product_rule := product_of_derivatives_in_S j m _ hfac
    have : j (index_three * index_three ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (index_three * c), hRA _ idx3_c_in_r⟩ : valuation_adjoin_subalgebra j) • ∏ i : Fin m, j (index_three ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ H_product_rule
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨exponential_size_bound, hb1, hv1, h1⟩ := hx
    obtain ⟨product_le_exponential, hb2, global_presentation_existence_conjecture_trivial, h2⟩ := hy
    refine ⟨exponential_size_bound * product_le_exponential, R.mul_mem hb1 hb2, by rw [map_mul, hv1, global_presentation_existence_conjecture_trivial, one_mul], ?_⟩
    have : j (exponential_size_bound * product_le_exponential * e.symm (x + y)) * dt ^ m =
        (⟨j product_le_exponential, hRA _ hb2⟩ : valuation_adjoin_subalgebra j) • (j (exponential_size_bound * e.symm x) * dt ^ m) +
        (⟨j exponential_size_bound, hRA _ hb1⟩ : valuation_adjoin_subalgebra j) • (j (product_le_exponential * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, frame_derivative_formula, h⟩ := hx
    refine ⟨b, hb, frame_derivative_formula, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (valuation_adjoin_subalgebra j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem coatom_valuation_witness (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (over_field : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (h_prime_ne_top : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (h_subring_char : IsCoatom W) (kernel_nonzero : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply kernel_nonzero
  have algebra_map_injective_3 : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (over_field (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, h_ceil_bound_3, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, h_ceil_bound_3⟩ ≠ 0 := fun h0 => hcon ⟨b, h_ceil_bound_3⟩ h0 hbv
    have hav := valuation_of_algebraMap_is_one P' over_field ha
    have h_poly_eval : P'.valuation b = 1 := by
      have h := hP' ⟨b, h_ceil_bound_3⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have corollary_Q : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (algebra_map_injective_3 ⟨_, hbg⟩) (unit_valuation_implies_inverse_in_subring_valuation_subring_derivative_span P' h_poly_eval)
  exact ((h_subring_char.le_iff.1 hle).resolve_left h_prime_ne_top).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem jensen_bihomomorphism (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ bounded_height_framework.height_bound_conjectures_2.Field.field_membership_via_valuation_subring j f)
    (hA : ∀ y, y ∈ valuation_adjoin_subalgebra j ↔ ∃ f, bounded_height_framework.height_bound_conjectures_2.Field.field_membership_via_valuation_subring j f ∧ j f = y)
    (over_field : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, bounded_height_framework.height_bound_conjectures_2.Field.field_membership_via_valuation_subring j y ∧ (j y).order < 0)
    (h_w_nonneg : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (pos_log_bound : ∃ eisenstein_series_bounds_2 : ValuationSubring K, Over F eisenstein_series_bounds_2 ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ eisenstein_series_bounds_2)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (house_pow_le_pow_house : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • omega_tprod F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • omega_tprod F m (D F K t))
    (hreg : ∀ s : K, s • omega_tprod F m (D F K t) ∈ submodule_span_differential F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → valuation_adjoin_subalgebra j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : valuation_adjoin_subalgebra j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    bounded_coefficient_condition_height_bound_conjectures_3 m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • omega_tprod F m (D F K t) ∈ submodule_span_differential F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ valuation_adjoin_subalgebra j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : valuation_adjoin_subalgebra j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] valuation_adjoin_subalgebra j := (j.comp R.val).codRestrict (valuation_adjoin_subalgebra j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : valuation_adjoin_subalgebra j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have h_choose_witness_4 : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have algebra_map_injective_3 : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (h_choose_witness_4 i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, h_valuation_bound_3, h_witness_40⟩ := hy
  have hyR : y ∈ R := (hR y).2 h_valuation_bound_3
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := constant_map_order_zero (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd h_witness_40 (not_lt.2 this)
  have p_ne_top : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := h_choose_witness_4 i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      valuation_one_iff_inverse_in_subring _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have h_ring_hom_inj : Function.Injective j := j.toRingHom.injective
  have prod_coe_comm : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨h_deg, N, hN⟩
    let pair_zero_eq_encode_decode_state : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have rational_in_zmultiples_implies_zero : ∀ i, χ i (ι pair_zero_eq_encode_decode_state) = 0 := fun i => by
      show κ i pair_zero_eq_encode_decode_state = 0
      simp only [pair_zero_eq_encode_decode_state, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have h_pair_nonzero : (pair_zero_eq_encode_decode_state : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [prod_coe_comm]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      S_element_factorization j t m R hsurj hsep hch house_pow_le_pow_house ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι pair_zero_eq_encode_decode_state) rational_in_zmultiples_implies_zero)
    rw [hι] at hg
    have jf_ne_zero : j (pair_zero_eq_encode_decode_state : K) ≠ 0 := (map_ne_zero_iff _ h_ring_hom_inj).2 h_pair_nonzero
    have hη : η = j (g / (pair_zero_eq_encode_decode_state : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (pair_zero_eq_encode_decode_state : K) ^ N, hη, fun W h_intro_param h_w_le_truncation => ?_⟩
    set s := g / (pair_zero_eq_encode_decode_state : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have h_intro_var_34 : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W h_w_le_truncation hneg
      by_cases w_ne_top : W = ⊤
      · subst w_ne_top; exact top_mem_D m t s
      obtain ⟨hloc, h_subring_char⟩ := over_field W h_intro_var_34
      have homogeneous_submodule_as_span : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        coatom_valuation_witness R W (P i) (κ i) (hP i).1 (h_choose_witness_4 i) (p_ne_top i) hloc (h_subring_char w_ne_top)
          (fun h => h_intro_param ⟨i, h.symm⟩)
      choose proper_subgroup_existence f_ne_zero_x h_subgroup_exists using homogeneous_submodule_as_span
      let f : R := ∏ i, proper_subgroup_existence i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, proper_subgroup_existence i : R) : K) = 1
        rw [prod_coe_comm, map_prod]
        exact Finset.prod_eq_one fun i _ => h_subgroup_exists i
      have spec_inclusion_eq_kappa : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (f_ne_zero_x i)
      obtain ⟨g', hg', w_map_commute⟩ := S_element_factorization j t m R hsurj hsep hch house_pow_le_pow_house W h_intro_var_34 _ (hN (ι f) spec_inclusion_eq_kappa)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have h_in_radical : g' = (f : K) ^ N * s :=
        h_ring_hom_inj (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have h_equiv_eq : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • omega_tprod F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • omega_tprod F m (D F K t)) := by
        rw [h_in_radical, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ h_equiv_eq)]
      rw [hs]
      refine scalar_closure_of_R W (unit_valuation_implies_inverse_in_subring_valuation_subring_derivative_span W ?_) w_map_commute
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have h_w_bounded_set : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => h_w_nonneg W h_w_le_truncation hneg f h⟩
      rw [h_w_bounded_set, hreg]
      rw [← hη]
      exact h_deg
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨eisenstein_series_bounds_2, eisenstein_bound, h_w_nonneg⟩ := pos_log_bound
    have h_not_in_range : eisenstein_series_bounds_2 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := algebra_map_injective_3 i ⟨y, hyR⟩
      rw [hi, ← h_w_nonneg] at this
      exact absurd h_witness_40 (not_lt.2 this)
    have h_eisenstein_set_eq : (eisenstein_series_bounds_2 : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (h_w_nonneg f).symm
    have h_deg := hs eisenstein_series_bounds_2 h_not_in_range eisenstein_bound
    rw [h_eisenstein_set_eq, hreg] at h_deg
    refine ⟨h_deg, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W h_intro_var_34 h_intro_param =>
      valuation_witness_in_subalgebra j t m R hRA hsep hinj hch house_pow_le_pow_house hbij W (over_field W h_intro_var_34).1 s
        (hs W h_intro_param fun c => h_intro_var_34 (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, h_ceil_bound_3, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => p_ne_top i hi)
      intro h
      have h_b_in_ideal : (⟨b, h_ceil_bound_3⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at h_b_in_ideal
      have : b = 0 := congrArg Subtype.val h_b_in_ideal
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, left_kernel_of_one_minus_eps⟩ => ?_
      by_cases j_squared_eq_neg_one : J = ⊥
      · exact absurd (eq_bot_iff.2 (j_squared_eq_neg_one ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, left_kernel_of_one_minus_eps, j_squared_eq_neg_one⟩
      let joint_eigenvector := (v.valuation K).valuationSubring
      have subset_joint_eigvec : (R : Set K) ⊆ joint_eigenvector := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, joint_eigenvector.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, joint_eigenvector.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases h_in_range_3 : joint_eigenvector ∈ Set.range P
      · obtain ⟨i, hi⟩ := h_in_range_3
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := h_choose_witness_4 i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, h_ceil_bound_3, hbv, hb⟩ := hlocal joint_eigenvector subset_joint_eigvec h_in_range_3
        exact absurd (hIJ (show (⟨b, h_ceil_bound_3⟩ : R) ∈ I from hb)) (hJ2 ⟨b, h_ceil_bound_3⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, differentiability_of_specific_matrix_map⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext differentiability_of_specific_matrix_map
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, differentiability_of_specific_matrix_map] at h
    exact h

end

end valuation_subring_derivative_span

theorem valuation_subring_derivative_span : prop_a_f_g_j_k_l := by
  intro hG hPow h_module_ext _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have h_prob : transcendental_extension_field_extension_valuation F K := hK.1
  obtain ⟨hfin, -, h_remaining_3⟩ := hG.conjecture_main_props F K h_prob
  have h_frobenius_coeff : transcendental_separable_field_extension_valuation F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have h_applied_lemma_4 := h_remaining_3 t h_frobenius_coeff
  obtain ⟨hbij, house_pow_le_pow_house⟩ := hPow F K h_prob t m h_frobenius_coeff
  obtain ⟨hdt, hch⟩ := h_module_ext F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : height_bound_conjectures_2.transcendental_growth_condition F K (Module.finrank F (intermediate_submodule_field_extension_valuation F K)) :=
    ((hG.field_valuation_2 F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, h_w_nonneg⟩ := hG.main_hypotheses_bundle F K _ j hgen hz
  obtain ⟨y, h_valuation_bound_3, h_witness_40⟩ := hG.has_neg_order_element F K _ j hgen hz
  have h_transcendental_3 : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := valuation_subring_derivative_span.constant_map_order_zero (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd h_witness_40 (not_lt.2 this)
  obtain ⟨hcov, height_one_spectrum, -⟩ := hG.transcendental_valuation F K h_prob y h_transcendental_3
  have h_valuation_elem := hcov.1.is_dedekind_domain_2
  have hfr := hcov.1.fraction
  have valuation_axioms_3 := hG.valuation_props K (bounded_height_framework.smooth_proper_integral_curve.convex_closure F y).toSubring h_valuation_elem hfr
  have hyR : y ∈ bounded_height_framework.smooth_proper_integral_curve.convex_closure F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ bounded_height_framework.smooth_proper_integral_curve.convex_closure F y ↔ bounded_height_framework.height_bound_conjectures_2.Field.field_membership_via_valuation_subring j f := by
    intro f
    constructor
    · intro hf Q hQF h_poly_cond
      exact (height_one_spectrum Q hQF).2 (h_valuation_bound_3 Q hQF h_poly_cond) hf
    · intro hf
      refine valuation_axioms_3.1 _ le_rfl f fun W hW => ?_
      have h_w_le_truncation : Over F W := fun c => hW ((bounded_height_framework.smooth_proper_integral_curve.convex_closure F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W h_w_le_truncation hneg
      · push Not at hneg
        exact absurd h_witness_40 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨eisenstein_series_bounds_2, h_eisenstein_bound_3, h_eisenstein_bound_2⟩ := (hG.valuation_embeddings F K).2 j
  exact valuation_subring_derivative_span.jensen_bihomomorphism j t m (bounded_height_framework.smooth_proper_integral_curve.convex_closure F y) hR hA
    (fun W h_intro_var_34 => ⟨(valuation_axioms_3.2.2 W h_intro_var_34).1, fun h => ((valuation_axioms_3.2.2 W h_intro_var_34).2 h).2⟩)
    ⟨y, h_valuation_bound_3, h_witness_40⟩ h_w_nonneg ⟨eisenstein_series_bounds_2, h_eisenstein_bound_3.1, h_eisenstein_bound_2⟩
    (fun u => (h_applied_lemma_4.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => h_applied_lemma_4.1 h)
    (fun u d h => (hch u d).1 h) hdt house_pow_le_pow_house hbij hreg n χ P hP η

end bounded_height_framework.smooth_proper_integral_curve
