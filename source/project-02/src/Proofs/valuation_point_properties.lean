import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace main_scheme_result

open bounded_height_framework.reduced_basis_valuation

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem valuation_alt_zero_maps_to_zero (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 0 = 0 := by
  have h : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hb hm
    omega
  simp [valuation_subring_data_reduced_basis_valuation.to_fin_conversion, h, P.R.zero_mem]

theorem height_one_valuation_one (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 1 = 0 := by
  simpa using hL.trivial_on_base k F P 1 one_ne_zero

theorem valuation_inv_negates (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) :
    P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have h := hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, height_one_valuation_one hL] at h
  omega

theorem valuation_nat_pow_scales (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.to_fin_conversion (a ^ n) = n * P.to_fin_conversion a := by
  induction n with
  | zero => simp [height_one_valuation_one hL]
  | succ n ih =>
    rw [pow_succ, hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem mem_R_iff_zero (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (a : F) : a ∈ P.R ↔ P.upper_tail_sup 0 a :=
  hL.valuation_ring_char k F P a

theorem field_valuation_mul (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {m n : ℤ} {a b : F} (ha : P.upper_tail_sup m a)
    (hb : P.upper_tail_sup n b) : P.upper_tail_sup (m + n) (a * b) := by
  rcases ha with ha | ha
  · left; simp [ha]
  rcases hb with hb | hb
  · left; simp [hb]
  by_cases ha0 : a = 0
  · left; simp [ha0]
  by_cases corollary_Q : b = 0
  · left; simp [corollary_Q]
  right
  rw [hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P a b ha0 corollary_Q]
  omega

theorem val_add_valuation_algebraic_properties_3 (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} {a b : F} (ha : P.upper_tail_sup n a)
    (hb : P.upper_tail_sup n b) : P.upper_tail_sup n (a + b) :=
  hL.multiplicative_to_additive_valuation k F P n a b ha hb

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem val_mono_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation k F) {m n : ℤ} {a : F} (ha : P.upper_tail_sup m a) (h : n ≤ m) : P.upper_tail_sup n a := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (le_trans h ha)

theorem zero_algebraMap (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (c : k) : P.upper_tail_sup 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [hL.trivial_on_base k F P c hc]

theorem algebraMap_mul (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} (c : k) {a : F}
    (ha : P.upper_tail_sup n a) : P.upper_tail_sup n (algebraMap k F c * a) := by
  simpa using field_valuation_mul hL P (zero_algebraMap hL P c) ha

theorem val_neg_valuation_algebraic_properties_3 (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} {a : F} (ha : P.upper_tail_sup n a) :
    P.upper_tail_sup n (-a) := by
  have h := algebraMap_mul hL P (-1) ha
  simpa using h

theorem val_sub_valuation_algebraic_properties_3 (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} {a b : F} (ha : P.upper_tail_sup n a)
    (hb : P.upper_tail_sup n b) : P.upper_tail_sup n (a - b) := by
  rw [sub_eq_add_neg]
  exact val_add_valuation_algebraic_properties_3 hL P ha (val_neg_valuation_algebraic_properties_3 hL P hb)

theorem valuation_sum_of_each_ge (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.upper_tail_sup n (f i)) : P.upper_tail_sup n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P.upper_tail_sup n) (fun _ _ ha hb => val_add_valuation_algebraic_properties_3 hL P ha hb) (Or.inl rfl) h

theorem one_plus_t_nonzero_and_vanishes (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {t : F} (ht : P.upper_tail_sup 1 t) :
    1 + t ≠ 0 ∧ P.to_fin_conversion (1 + t) = 0 := by
  have h1 : P.upper_tail_sup 0 (1 : F) := by simpa using zero_algebraMap hL P (1 : k)
  have kernel_nonzero : 1 + t ≠ 0 := by
    intro h0
    have ht' : t = -1 := by linear_combination h0
    rcases ht with ht | ht
    · rw [ht] at ht'; exact one_ne_zero (neg_eq_zero.mp ht'.symm)
    · rw [ht', show (-1 : F) = algebraMap k F (-1) by simp,
        hL.trivial_on_base k F P (-1) (by simp)] at ht
      omega
  refine ⟨kernel_nonzero, ?_⟩
  have h0 : P.upper_tail_sup 0 (1 + t) := val_add_valuation_algebraic_properties_3 hL P h1 (val_mono_valuation_algebraic_properties_3 P ht (by norm_num))
  rcases h0 with h0 | h0
  · exact absurd h0 kernel_nonzero
  by_contra hc
  have h2 : P.upper_tail_sup 1 (1 + t) := Or.inr (by omega)
  have h3 : P.upper_tail_sup 1 ((1 + t) - t) := val_sub_valuation_algebraic_properties_3 hL P h2 ht
  simp only [add_sub_cancel_right] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [height_one_valuation_one hL] at h3; omega

theorem inverse_in_R (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) (h : P.to_fin_conversion a = 0) :
    a⁻¹ ∈ P.R := by
  rw [mem_R_iff_zero hL]
  right
  rw [valuation_inv_negates hL P ha, h]
  simp

theorem unit_not_scalar (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (c : k) :
    z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, valuation_alt_zero_maps_to_zero] at hz; omega
  · rw [hL.trivial_on_base k F P c hc] at hz; omega

theorem germ_derivative_in_set (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (E : Derivation k F F) (hE : E z = 1) : ∀ f ∈ P.R, E f ∈ P.R := by
  have h := (hL.h_derivation_coeff_formula k F P z (E.restrictScalars ℤ) 0 hz (by intro c; simp)).1
  intro f hf
  have := h.mpr (by simp [hE]) f hf
  simpa using this

theorem derivation_order_one (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (E : Derivation k F F) (hE : E z = 1) {g : F} (hg : P.upper_tail_sup 2 g) : P.upper_tail_sup 1 (E g) := by
  by_cases hg0 : g = 0
  · left; simp [hg0]
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; rw [valuation_alt_zero_maps_to_zero] at hz; omega
  set h := g / z ^ 2 with hh
  have hgh : g = z ^ 2 * h := by rw [hh]; field_simp
  have height_bound_with_discriminant_height_and_lattice_definitions : h ∈ P.R := by
    rw [mem_R_iff_zero hL]
    right
    rcases hg with hg | hg
    · exact absurd hg hg0
    rw [hh, div_eq_mul_inv, hL.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hg0 (inv_ne_zero (pow_ne_zero _ norm_nonneg_z)),
      valuation_inv_negates hL P (pow_ne_zero _ norm_nonneg_z), valuation_nat_pow_scales hL P norm_nonneg_z, hz]
    push_cast
    omega
  have span_eps_eq_span_h : E h ∈ P.R := germ_derivative_in_set hL P hz E hE h height_bound_with_discriminant_height_and_lattice_definitions
  have h_upper_tail : P.upper_tail_sup 1 z := Or.inr (le_of_eq hz.symm)
  have group_convolution_form : E g = z * (algebraMap k F 2 * h + z * E h) := by
    rw [hgh, E.leibniz, E.leibniz_pow, hE]
    simp only [smul_eq_mul, map_ofNat]
    ring
  rw [group_convolution_form]
  have h1 : P.upper_tail_sup 0 (algebraMap k F 2 * h + z * E h) := by
    refine val_add_valuation_algebraic_properties_3 hL P (algebraMap_mul hL P 2 ((mem_R_iff_zero hL P h).mp height_bound_with_discriminant_height_and_lattice_definitions)) ?_
    simpa using field_valuation_mul hL P (val_mono_valuation_algebraic_properties_3 P h_upper_tail (by norm_num)) ((mem_R_iff_zero hL P _).mp span_eps_eq_span_h)
  simpa using field_valuation_mul hL P h_upper_tail h1

end Ord

section Lift

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F dual_algebraic_closure_Q K]

theorem algebraic_over_algebraic_closure : Algebra.IsAlgebraic F dual_algebraic_closure_Q := by
  constructor
  intro x
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F

theorem basis_image_in_span (hS : scheme_data_bundle) (h_le_hi : smooth_proper_integral_curve.purely_transcendental F K₀)
    (hadj : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤) (y : K) :
    y ∈ Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) := by
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := algebraic_over_algebraic_closure
  have hP := (hS.pushout_preserves F K₀ dual_algebraic_closure_Q K h_le_hi inferInstance hadj).1
  refine hP.out.inductionOn y ?_ ?_ ?_
  · intro m
    have : (IsScalarTower.toAlgHom F dual_algebraic_closure_Q K).toLinearMap m = m • (algebraMap K₀ K 1) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro s n hn
    rw [Algebra.smul_def]
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Submodule.subset_span ⟨s * t, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem exists_valuation_strict_on_ideal (W : ValuationSubring K₀) (hW : ∀ c : F, algebraMap F K₀ c ∈ W)
    (kernel_nonzero : W ≠ ⊤) : ∃ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, P.R.comap (algebraMap K₀ K) = W := by
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := algebraic_over_algebraic_closure
  set A := LocalSubring.map (algebraMap K₀ K) W.toLocalSubring with hA
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have h_mem_set_7 : ∀ a ∈ W, algebraMap K₀ K a ∈ A.toSubring := by
    intro a ha
    rw [hA, LocalSubring.map_toSubring]
    exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have h_zero_locus_prop : ∀ a ∈ W, algebraMap K₀ K a ∈ B := fun a ha => hle (h_mem_set_7 a ha)
  have hcomap : B.comap (algebraMap K₀ K) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha => ?_, fun ha => h_zero_locus_prop a ha⟩
    by_contra a_not_mem_w
    have ha0 : a ≠ 0 := by rintro rfl; exact a_not_mem_w W.zero_mem
    have hinv : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left a_not_mem_w
    have hu : IsUnit (Subring.inclusion hle ⟨_, h_mem_set_7 _ hinv⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K₀ K a, ha⟩ ?_
      apply Subtype.ext
      simp [Subring.inclusion, map_inv₀, ha0]
    have := hloc
    obtain ⟨v, frame_derivative_formula⟩ := (isUnit_of_map_unit (Subring.inclusion hle) _ hu).exists_right_inv
    have hv1 := congrArg Subtype.val frame_derivative_formula
    simp only [Subring.coe_mul, Subring.coe_one, map_inv₀] at hv1
    have hv' : (v : K) = algebraMap K₀ K a :=
      ((inv_mul_eq_one₀ (by simpa using ha0)).mp hv1).symm
    have h_exists_poly : (v : K) ∈ Subring.map (algebraMap K₀ K) W.toLocalSubring.toSubring := by
      have h2 := v.2
      simp only [hA, LocalSubring.map_toSubring] at h2
      exact h2
    obtain ⟨x, hx, hxv⟩ := Subring.mem_map.mp h_exists_poly
    rw [hv'] at hxv
    have hxa : x = a := (algebraMap K₀ K).injective hxv
    subst hxa
    exact a_not_mem_w hx
  have hF : ∀ c : F, algebraMap F K c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F K₀ K]; exact h_zero_locus_prop _ (hW c)
  have hQ : ∀ c : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q K c ∈ B := by
    intro c
    obtain ⟨p, pm_intertwining, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) c).isIntegral
    let g : F →+* B := (algebraMap F K).codRestrict B hF
    have hint : IsIntegral B (algebraMap dual_algebraic_closure_Q K c) := by
      refine ⟨p.map g, pm_intertwining.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hg : (algebraMap B K).comp g = (algebraMap dual_algebraic_closure_Q K).comp (algebraMap F dual_algebraic_closure_Q) := by
        ext x
        simp [g, ← IsScalarTower.algebraMap_apply]
      rw [hg, ← Polynomial.hom_eval₂, hp, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  refine ⟨{ R := B, h_algebra_map_mem_3 := hQ, ne_top := fun h => kernel_nonzero ?_ }, hcomap⟩
  rw [← hcomap, h]
  ext
  simp [ValuationSubring.mem_comap]

end Lift

section section_name_61

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F dual_algebraic_closure_Q K]

theorem coeff_b_i_l_in_A [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hy : ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R)
    (L : IntermediateField F dual_algebraic_closure_Q) [FiniteDimensional F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (k' : Fin n → K₀)
    (hrep : y = ∑ i, algebraMap dual_algebraic_closure_Q K (b i : dual_algebraic_closure_Q) * algebraMap K₀ K (k' i)) :
    ∀ i, algebraMap K₀ K (k' i) ∈ P.R := by
  classical
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := algebraic_over_algebraic_closure
  have : IsAlgClosure F dual_algebraic_closure_Q := IsAlgClosure.mk inferInstance inferInstance
  have : Normal F dual_algebraic_closure_Q := IsAlgClosure.normal F dual_algebraic_closure_Q
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  let ψ : (L →ₐ[F] dual_algebraic_closure_Q) → (K →ₐ[F] K) := fun τ =>
    Algebra.pushoutDesc K (IsScalarTower.toAlgHom F K₀ K)
      ((IsScalarTower.toAlgHom F dual_algebraic_closure_Q K).comp (τ.liftNormal dual_algebraic_closure_Q)) (fun _ _ => mul_comm _ _)
  have psi_d_b : ∀ τ a, ψ τ (algebraMap K₀ K a) = algebraMap K₀ K a := fun τ a => by
    simp [ψ, Algebra.pushoutDesc_left]
  have h_ideal_5 : ∀ τ (c : dual_algebraic_closure_Q),
      ψ τ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (τ.liftNormal dual_algebraic_closure_Q c) := by
    intro τ c
    simp [ψ, Algebra.pushoutDesc_right]
  have h_psi_inclusion_eq : ∀ τ (c : L), ψ τ (algebraMap dual_algebraic_closure_Q K (c : dual_algebraic_closure_Q)) = algebraMap dual_algebraic_closure_Q K (τ c) := by
    intro τ c
    rw [h_ideal_5]
    congr 1
    have := τ.liftNormal_commutes dual_algebraic_closure_Q c
    simpa using this
  have hmem : ∀ τ, ψ τ y ∈ P.R := by
    intro τ
    have hcomp : ((ψ τ : K →+* K)).comp (algebraMap K₀ K) = algebraMap K₀ K := by
      ext a; exact psi_d_b τ a
    let Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K :=
      { R := P.R.comap (ψ τ : K →+* K)
        h_algebra_map_mem_3 := fun c => by
          rw [ValuationSubring.mem_comap]
          have := h_ideal_5 τ c
          simp only [RingHom.coe_coe] at this ⊢
          rw [this]
          exact P.h_algebra_map_mem_3 _
        ne_top := fun h => hW (by
          have h2 := congrArg (fun V => ValuationSubring.comap V (algebraMap K₀ K)) h
          simp only [ValuationSubring.comap_comap, hcomp] at h2
          rw [h2]
          ext
          simp [ValuationSubring.mem_comap]) }
    have hQ : Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) := by
      simp only [Q, ValuationSubring.comap_comap, hcomp]
    exact hy Q hQ
  have hψ : ∀ τ, ψ τ y = ∑ i, algebraMap dual_algebraic_closure_Q K (τ (b i)) * algebraMap K₀ K (k' i) := by
    intro τ
    rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, h_psi_inclusion_eq, psi_d_b]
  have hcard : Fintype.card (L →ₐ[F] dual_algebraic_closure_Q) = n := by
    rw [AlgHom.card F L dual_algebraic_closure_Q, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (L →ₐ[F] dual_algebraic_closure_Q) := (Fintype.equivFinOfCardEq hcard).symm
  let M := Algebra.embeddingsMatrixReindex F dual_algebraic_closure_Q (⇑b) e
  have det_bound_divisibility : IsUnit M.det := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F dual_algebraic_closure_Q (⇑b) e
    have hd := Algebra.discr_not_zero_of_basis F b
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact hd ((map_eq_zero_iff _ (algebraMap F dual_algebraic_closure_Q).injective).mp h)
  let f := algebraMap dual_algebraic_closure_Q K
  let v : Fin n → K := fun i => algebraMap K₀ K (k' i)
  have frame_derivative_formula : Matrix.vecMul v (M.map f) = fun j => ψ (e j) y := by
    funext j
    rw [hψ]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, v, f,
      Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinv : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M det_bound_divisibility,
      Matrix.map_one f (map_zero f) (map_one f)]
  have global_presentation_existence_conjecture_trivial : v = Matrix.vecMul (Matrix.vecMul v (M.map f)) ((M⁻¹).map f) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  change v i ∈ P.R
  rw [global_presentation_existence_conjecture_trivial, frame_derivative_formula]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact sum_mem fun j _ => mul_mem (hmem (e j)) (P.h_algebra_map_mem_3 _)

theorem adjoin_root_element_decomposition [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hs : y ∈ Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)))
    (hy : ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R) :
    ∃ (n : ℕ) (β : Fin n → dual_algebraic_closure_Q) (k' : Fin n → K₀), (∀ i, algebraMap K₀ K (k' i) ∈ P.R) ∧
      y = ∑ i, algebraMap dual_algebraic_closure_Q K (β i) * algebraMap K₀ K (k' i) := by
  classical
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := algebraic_over_algebraic_closure
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let L := IntermediateField.adjoin F (c.frange : Set dual_algebraic_closure_Q)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have supported_by_k : ∀ j, c j ∈ L := by
    intro j
    by_cases h0 : c j = 0
    · rw [h0]; exact L.zero_mem
    · exact IntermediateField.subset_adjoin F _ (Finsupp.mem_frange.mpr ⟨h0, j, rfl⟩)
  let b := Module.finBasis F L
  let r : K₀ → Fin (Module.finrank F L) → F := fun j => b.repr ⟨c j, supported_by_k j⟩
  let k' : Fin (Module.finrank F L) → K₀ :=
    fun i => ∑ j ∈ c.support, algebraMap F K₀ (r j i) * j
  have hcj : ∀ j, c j = ∑ i, r j i • (b i : dual_algebraic_closure_Q) := by
    intro j
    have := congrArg (fun x : L => (x : dual_algebraic_closure_Q)) (b.sum_repr ⟨c j, supported_by_k j⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  have hrep : y = ∑ i, algebraMap dual_algebraic_closure_Q K (b i : dual_algebraic_closure_Q) * algebraMap K₀ K (k' i) := by
    rw [← hc, Finsupp.sum]
    simp only [k', map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hcj j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K,
      IsScalarTower.algebraMap_apply F K₀ K]
    ring
  exact ⟨_, fun i => (b i : dual_algebraic_closure_Q), k', coeff_b_i_l_in_A P hW y hy L b k' hrep, hrep⟩

variable [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]

theorem exists_prime_different_contraction (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame dual_algebraic_closure_Q K)
    (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) :
    ∃ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q.R.comap (algebraMap K₀ K) ≠ P.R.comap (algebraMap K₀ K) := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hnc : ∀ c : dual_algebraic_closure_Q, X.x ≠ algebraMap dual_algebraic_closure_Q K c := by
    intro c hc
    have := X.hD
    rw [hc, X.D.map_algebraMap] at this
    exact zero_ne_one this
  obtain ⟨g₀, h_g0_in_p, h_18⟩ : ∃ g₀ : K₀, algebraMap K₀ K g₀ ∈ P.R ∧
      ∀ c : dual_algebraic_closure_Q, algebraMap K₀ K g₀ ≠ algebraMap dual_algebraic_closure_Q K c := by
    by_cases hxP : X.x ∈ P.R
    · exact ⟨x₀, by rw [hx₀]; exact hxP, by rw [hx₀]; exact hnc⟩
    · refine ⟨x₀⁻¹, ?_, ?_⟩
      · rw [map_inv₀, hx₀]; exact (P.R.mem_or_inv_mem X.x).resolve_left hxP
      · intro c hc
        rw [map_inv₀, hx₀] at hc
        apply hnc c⁻¹
        rw [map_inv₀, ← hc, inv_inv]
  have hno : ¬ ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q.upper_tail_sup 0 (algebraMap K₀ K g₀) := by
    intro h
    obtain ⟨c, hc⟩ := hL.valuation_ring_implies_base_2 dual_algebraic_closure_Q K _ h
    exact h_18 c hc
  push Not at hno
  obtain ⟨Q, hQ⟩ := hno
  refine ⟨Q, fun h => hQ ?_⟩
  rw [← mem_R_iff_zero hL]
  have hg : g₀ ∈ P.R.comap (algebraMap K₀ K) := h_g0_in_p
  rw [← h] at hg
  exact hg

theorem unit_exists_in_ring [Algebra.IsPushout F K₀ dual_algebraic_closure_Q K] (hL : conjecture_bundle_reduced_basis_valuation)
    (h_deformation : ∀ y : K, y ∈ Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)))
    (X : Frame dual_algebraic_closure_Q K) (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) {z : K} (hz : P.to_fin_conversion z = 1)
    (E : Derivation dual_algebraic_closure_Q K K) (hE : E z = 1) :
    ∃ z₁ : K₀, algebraMap K₀ K z₁ ∈ P.R ∧ E (algebraMap K₀ K z₁) ≠ 0 ∧
      P.to_fin_conversion (E (algebraMap K₀ K z₁)) = 0 := by
  classical
  obtain ⟨Q₀, prod_monic⟩ := exists_prime_different_contraction hL X hx P
  have hQP : Q₀ ∉ ({P} : Finset (valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact prod_monic rfl
  obtain ⟨y, h_y_exists_8, ih_witness⟩ := hL.approx_one_extra_reg dual_algebraic_closure_Q K {P} Q₀ (fun _ => z) (fun _ => 2) hQP
  have hyz : P.upper_tail_sup 2 (y - z) := h_y_exists_8 P (Finset.mem_singleton_self P)
  have h_coord_2 : z ∈ P.R := by rw [mem_R_iff_zero hL]; right; rw [hz]; norm_num
  have hy : ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R := by
    intro Q hQ
    by_cases h_prime_le_2 : Q = P
    · rw [h_prime_le_2]
      have h_eval_pair : y = z + (y - z) := by ring
      rw [h_eval_pair]
      exact add_mem h_coord_2 ((mem_R_iff_zero hL _ _).mpr (val_mono_valuation_algebraic_properties_3 P hyz (by norm_num)))
    · rw [mem_R_iff_zero hL]
      refine ih_witness Q (by simpa using h_prime_le_2) ?_
      rintro rfl
      exact prod_monic hQ
  obtain ⟨n, β, k', hk', hrep⟩ := adjoin_root_element_decomposition (F := F) P hW y (h_deformation y) hy
  have h_eval_factorization_2 : E y = 1 + E (y - z) := by rw [map_sub, hE]; ring
  obtain ⟨kernel_nonzero, add_order_eq_n⟩ := one_plus_t_nonzero_and_vanishes hL P (derivation_order_one hL P hz E hE hyz)
  rw [← h_eval_factorization_2] at kernel_nonzero add_order_eq_n
  by_contra hcon
  push Not at hcon
  have cubic_diophantine_bound_for_helper_fn : ∀ i, P.upper_tail_sup 1 (E (algebraMap K₀ K (k' i))) := by
    intro i
    have h0 : P.upper_tail_sup 0 (E (algebraMap K₀ K (k' i))) :=
      (mem_R_iff_zero hL _ _).mp (germ_derivative_in_set hL P hz E hE _ (hk' i))
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · by_cases norm_nonneg_z : E (algebraMap K₀ K (k' i)) = 0
      · exact Or.inl norm_nonneg_z
      · right
        have := hcon (k' i) (hk' i) norm_nonneg_z
        omega
  have independent_on_Z : P.upper_tail_sup 1 (E y) := by
    rw [hrep, map_sum]
    refine valuation_sum_of_each_ge hL P _ _ fun i _ => ?_
    rw [E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    exact algebraMap_mul hL P _ (cubic_diophantine_bound_for_helper_fn i)
  rcases independent_on_Z with h | h
  · exact kernel_nonzero h
  · omega

theorem h_vanishes_on_U (hL : conjecture_bundle_reduced_basis_valuation) (hS : scheme_data_bundle) (h_le_hi : smooth_proper_integral_curve.purely_transcendental F K₀)
    (X : Frame dual_algebraic_closure_Q K) (d : Derivation F K₀ K₀)
    (hadj : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤)
    (hx : X.x ∈ Set.range (algebraMap K₀ K))
    (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) (w : ℕ) (φ : K₀) :
    is_wth_power_form d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 := by
  classical
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := algebraic_over_algebraic_closure
  have hP := (hS.pushout_preserves F K₀ dual_algebraic_closure_Q K h_le_hi inferInstance hadj).1
  have h_deformation := basis_image_in_span hS h_le_hi hadj
  have h_algebra_map_iff : algebraMap K₀ K φ ∈ X.R w 0 ↔ ∀ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, ∀ z : K, P.to_fin_conversion z = 1 →
      P.upper_tail_sup ((w : ℤ) * P.to_fin_conversion (X.D z)) (algebraMap K₀ K φ) := by
    rw [Frame.R, hL.valuation_ring_membership dual_algebraic_closure_Q K]
    constructor
    · intro h P z hz
      have := h P
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.frame_k_formula dual_algebraic_closure_Q K X P z hz] at this
      simpa using this
    · intro h P
      obtain ⟨z, hz⟩ := hL.h_val_surjective dual_algebraic_closure_Q K P
      have := h P z hz
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.frame_k_formula dual_algebraic_closure_Q K X P z hz]
      simpa using this
  rw [h_algebra_map_iff]
  have h_poly_comb_prop : ∀ (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (z : K), P.to_fin_conversion z = 1 → ∃ E : Derivation dual_algebraic_closure_Q K K,
      E z = 1 ∧ (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 := by
    intro P z hz
    obtain ⟨E, hE⟩ := hL.exists_derivation_unit dual_algebraic_closure_Q K z (unit_not_scalar hL P hz)
    have h1 := hL.derivation_scaling_value dual_algebraic_closure_Q K E X.D z hE
    have hDE : ∀ f, X.D f = X.D z * E f := fun f => by
      have := DFunLike.congr_fun h1 f
      simpa using this
    refine ⟨E, hE, hDE, fun h0 => ?_⟩
    have h2 := X.hD
    rw [hDE, h0, zero_mul] at h2
    exact zero_ne_one h2
  constructor
  · intro hreg P z hz
    obtain ⟨E, hE, hDE, hDz⟩ := h_poly_comb_prop P z hz
    obtain ⟨z₁, hz₁, c, hc, hφ⟩ := hreg (P.R.comap (algebraMap K₀ K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K]
      exact P.h_algebra_map_mem_3 _)
    rw [ValuationSubring.mem_comap] at hz₁ hc
    have group_convolution_form : algebraMap K₀ K φ =
        X.D z ^ w * (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) := by
      rw [hφ, map_mul, map_pow, ← hD, hDE]; ring
    rw [group_convolution_form]
    have h2 : P.upper_tail_sup 0 (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) :=
      (mem_R_iff_zero hL _ _).mp (mul_mem hc (P.R.pow_mem (germ_derivative_in_set hL P hz E hE _ hz₁) _))
    have h1 : P.upper_tail_sup ((w : ℤ) * P.to_fin_conversion (X.D z)) (X.D z ^ w) := Or.inr (by rw [valuation_nat_pow_scales hL P hDz])
    simpa using field_valuation_mul hL P h1 h2
  · intro h W hW
    by_cases h_tendsto_3 : W = ⊤
    · obtain ⟨x₀, hx₀⟩ := hx
      have moller_column_decomposition : d x₀ = 1 := by
        apply (algebraMap K₀ K).injective
        rw [← hD, hx₀, X.hD, map_one]
      refine ⟨x₀, by rw [h_tendsto_3]; exact ValuationSubring.mem_top _, φ,
        by rw [h_tendsto_3]; exact ValuationSubring.mem_top _, by rw [moller_column_decomposition]; simp⟩
    obtain ⟨P, h_meromorphic_entries⟩ := exists_valuation_strict_on_ideal (K := K) W hW h_tendsto_3
    obtain ⟨z, hz⟩ := hL.h_val_surjective dual_algebraic_closure_Q K P
    obtain ⟨E, hE, hDE, hDz⟩ := h_poly_comb_prop P z hz
    obtain ⟨z₁, hz₁, h_e_eq_zero, h_ideal_sheaf_order_3⟩ :=
      unit_exists_in_ring (F := F) hL h_deformation X hx P (by rw [h_meromorphic_entries]; exact h_tendsto_3) hz E hE
    have det_nonzero_2 : algebraMap K₀ K (d z₁) = X.D z * E (algebraMap K₀ K z₁) := by rw [← hD, hDE]
    have h_decode_ne_zero : d z₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at det_nonzero_2
      exact mul_ne_zero hDz h_e_eq_zero det_nonzero_2.symm
    refine ⟨z₁, by rw [← h_meromorphic_entries]; exact hz₁, φ / d z₁ ^ w, ?_,
      (div_mul_cancel₀ φ (pow_ne_zero w h_decode_ne_zero)).symm⟩
    have h1 : algebraMap K₀ K φ / X.D z ^ w ∈ P.R := by
      rw [mem_R_iff_zero hL]
      by_cases phi_bound : algebraMap K₀ K φ = 0
      · left; rw [phi_bound, zero_div]
      rcases h P z hz with h0 | h0
      · exact absurd h0 phi_bound
      right
      rw [div_eq_mul_inv, hL.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P _ _ phi_bound (inv_ne_zero (pow_ne_zero _ hDz)),
        valuation_inv_negates hL P (pow_ne_zero _ hDz), valuation_nat_pow_scales hL P hDz]
      linarith
    have h2 : (E (algebraMap K₀ K z₁))⁻¹ ^ w ∈ P.R := P.R.pow_mem (inverse_in_R hL P h_e_eq_zero h_ideal_sheaf_order_3) _
    have h3 : algebraMap K₀ K (φ / d z₁ ^ w) =
        (algebraMap K₀ K φ / X.D z ^ w) * (E (algebraMap K₀ K z₁))⁻¹ ^ w := by
      rw [map_div₀, map_pow, det_nonzero_2, mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ w)]
    rw [← h_meromorphic_entries, ValuationSubring.mem_comap, h3]
    exact mul_mem h1 h2

end section_name_61

end main_scheme_result

theorem main_scheme_result : scheme_prop_k := by
  intro hL hS F K₀ _ _ _ _ h_le_hi K _ _ _ _ _ _ _ _ X d hadj hx hD w φ
  exact main_scheme_result.h_vanishes_on_U hL hS h_le_hi X d hadj hx hD w φ

end bounded_height_framework.scheme_height_bounds.Scheme
