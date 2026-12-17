import Proofs.galois_height_valuation_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open NumberField IsDedekindDomain

section l_function_analytic
variable {K : Type} [Field K] [NumberField K]

private theorem valuation_multiplicative_number_field_height_closure (v : height_one_spectrum_number_field_height_closure K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    height_one_valuation_log v (y * z) = height_one_valuation_log v y + height_one_valuation_log v z := by
  unfold height_one_valuation_log
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

private theorem valuation_power_number_field_height_closure (v : height_one_spectrum_number_field_height_closure K) (y : K) (m : ℤ) : height_one_valuation_log v (y ^ m) = m *
    height_one_valuation_log v y := by
  unfold height_one_valuation_log
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem valuation_inverse_number_field_height_closure (v : height_one_spectrum_number_field_height_closure K) (y : K) : height_one_valuation_log v y⁻¹ = -height_one_valuation_log v y :=
    by
  simpa using valuation_power_number_field_height_closure v y (-1)

private theorem valuation_lt_one_iff_positive_number_field_height_closure (v : height_one_spectrum_number_field_height_closure K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < height_one_valuation_log v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold height_one_valuation_log
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private theorem finite_place_formula_number_field_height_closure (P : height_one_spectrum_number_field_height_closure K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-height_one_valuation_log P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -height_one_valuation_log P y := by
    unfold height_one_valuation_log
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    hu, toAdd_ofAdd, hl]
  push_cast
  rfl

private theorem pos_log_finite_place_inverse (P : height_one_spectrum_number_field_height_closure K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) =
      max (height_one_valuation_log P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [finite_place_formula_number_field_height_closure P (inv_ne_zero hx), valuation_inverse_number_field_height_closure, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

private theorem valuation_of_natural_in_ideal_positive (v : height_one_spectrum_number_field_height_closure K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < height_one_valuation_log v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (valuation_lt_one_iff_positive_number_field_height_closure v (Nat.cast_ne_zero.2 hq)).1 h1

end l_function_analytic

private theorem ramification_index_exists_number_field_height_closure {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (P : height_one_spectrum_number_field_height_closure F) (w : height_one_spectrum_number_field_height_closure L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → height_one_valuation_log w (ι y) = e * height_one_valuation_log P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_base_change_eq_one : height_one_valuation_log P π = 1 := by
    unfold height_one_valuation_log
    rw [hπ, WithZero.log_exp]
    norm_num
  have hpos : ∀ u : F, u ≠ 0 → (0 < height_one_valuation_log w (ι u) ↔ 0 < height_one_valuation_log P u) := fun u hu => by
    rw [← valuation_lt_one_iff_positive_number_field_height_closure w ((map_ne_zero ι).2 hu), ← hS,
      valuation_lt_one_iff_positive_number_field_height_closure P hu]
  have hunit : ∀ u : F, u ≠ 0 → height_one_valuation_log P u = 0 → height_one_valuation_log w (ι u) = 0 := fun u hu h0 => by
    have h1 := hpos u hu
    have h2 := hpos u⁻¹ (inv_ne_zero hu)
    rw [map_inv₀, valuation_inverse_number_field_height_closure, valuation_inverse_number_field_height_closure] at h2
    omega
  refine ⟨height_one_valuation_log w (ι π), (hpos π pi_ne_zero_2).2 (by omega), fun y hy => ?_⟩
  set k := height_one_valuation_log P y
  have h_graded_reduction : π ^ (-k) ≠ 0 := zpow_ne_zero _ pi_ne_zero_2
  have norm_nonneg_z : y * π ^ (-k) ≠ 0 := mul_ne_zero hy h_graded_reduction
  have hzw := hunit _ norm_nonneg_z (by rw [valuation_multiplicative_number_field_height_closure P hy h_graded_reduction, valuation_power_number_field_height_closure, h_base_change_eq_one]; ring)
  have hy' : y * π ^ (-k) * π ^ k = y := by
    rw [mul_assoc, ← zpow_add₀ pi_ne_zero_2, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [← hy']
  rw [map_mul, valuation_multiplicative_number_field_height_closure w ((map_ne_zero ι).2 norm_nonneg_z) ((map_ne_zero ι).2 (zpow_ne_zero _ pi_ne_zero_2)),
    hzw, map_zpow₀, valuation_power_number_field_height_closure]
  ring

private theorem prime_factor_in_prime_ideal_number_field_height_closure {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {m : ℕ} (hm : m ≠ 0) (hmem : (m : R) ∈ I) : ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd rfl hm
  | one => exact absurd ((Ideal.eq_top_iff_one I).2 (by simpa using hmem)) hI.ne_top
  | prime_pow_mul a p n hp _ _ ih =>
    rw [Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨p, hp, hI.mem_of_pow_mem n (by simpa using h)⟩
    · exact ih (by rintro rfl; simp at hm) h

private theorem unique_prime_in_prime_ideal {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) :
    q = q' := by
  by_contra kernel_nonzero
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 kernel_nonzero)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← Int.cast_one, ← huv]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

section valuation_transfer_main
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem infinite_place_sum_reindex (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

omit [IsGalois ℚ L] in
private theorem embedding_count_le_finrank [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  let : Algebra F L := (σ : F →+* L).toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  let : Algebra F ℂ := φ.toAlgebra
  have : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := fun g g' h =>
    Subtype.ext (AlgEquiv.ext fun y => τ.injective (DFunLike.congr_fun h y))
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, AlgHom.card F L ℂ] at hle
  rw [← Module.finrank_mul_finrank ℚ F L]
  exact Nat.mul_le_mul_left _ hle

private theorem embedding_count_eq_finrank [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (embedding_count_le_finrank σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L))
    (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ h_sum_finrank : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => embedding_count_le_finrank σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ,
    Embeddings.card F ℂ, smul_eq_mul] at h2
  exact lt_irrefl _ h2

private theorem embedding_sum_scaling_number_field_height_closure (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast embedding_count_eq_finrank σ τ φ

private theorem log_sum_galois_embedding_identity (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have log_height_bound : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := fun g => by
    rw [show ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ by simp,
      norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun g _ => log_height_bound g,
    embedding_sum_scaling_number_field_height_closure σ τ (fun φ => Real.posLog ‖φ x⁻¹‖),
    infinite_place_sum_reindex (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end valuation_transfer_main

section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem places_eq_of_valuation_eq {P P' : height_one_spectrum_number_field_height_closure F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

private theorem prime_in_ideal_of_ring_of_integers (P : height_one_spectrum_number_field_height_closure F) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal :=
  haveI := P.isPrime
  prime_factor_in_prime_ideal_number_field_height_closure P.asIdeal
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm P)).ne'
    (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
private theorem finite_place_log_galois_sum (h_transpose_commute : valuation_count_identity_number_field_height_closure_3) (σ : F →ₐ[ℚ] L) (w : height_one_spectrum_number_field_height_closure L) (q : ℕ)
    (hw : prime_in_valuation_ideal w q) (P : height_one_spectrum_number_field_height_closure F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (valuation_ratio w q (g (σ x))) 0 * Real.log q := by
  have h_pos_base_change : (0 : ℝ) < height_one_valuation_log P (q : F) := by
    exact_mod_cast valuation_of_natural_in_ideal_positive P hw.1.ne_zero hq
  have prime_spec_base_iff : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      valuation_ratio w q (g (σ x)) = (height_one_valuation_log P x : ℝ) / height_one_valuation_log P (q : F) := fun g hg => by
    obtain ⟨e, he, add_order_eq_n⟩ :=
      ramification_index_exists_number_field_height_closure P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 : height_one_valuation_log w (g (σ x)) = e * height_one_valuation_log P x := add_order_eq_n x hx
    have h2 : height_one_valuation_log w (q : L) = e * height_one_valuation_log P (q : F) := by
      simpa using add_order_eq_n (q : F) (Nat.cast_ne_zero.2 hw.1.ne_zero)
    have coroot_commutes_with_other_e : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold valuation_ratio
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ coroot_commutes_with_other_e]
  have result_2 := h_transpose_commute L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at result_2
  have hm : max ((height_one_valuation_log P x : ℝ) / height_one_valuation_log P (q : F)) 0 * height_one_valuation_log P (q : F) = max
      (height_one_valuation_log P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ h_pos_base_change.le, div_mul_cancel₀ _ h_pos_base_change.ne', zero_mul]
  rw [pos_log_finite_place_inverse P hx, Finset.sum_congr rfl fun g hg => by rw [prime_spec_base_iff g hg],
    Finset.sum_const, nsmul_eq_mul]
  linear_combination (-(max ((height_one_valuation_log P x : ℝ) / height_one_valuation_log P (q : F)) 0)) * result_2 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

private theorem double_sum_injection_bound {α β γ : Type} [Fintype β]
    (T : Finset α) (S : α → Finset β) (option_elim_nat : α → γ) (H : γ → β → ℝ) (Q : Finset γ)
    (hH : ∀ q g, 0 ≤ H q g) (hQ : ∀ v ∈ T, option_elim_nat v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → option_elim_nat v₁ = option_elim_nat v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (option_elim_nat v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  classical
  have sigma_inj_on : Set.InjOn (fun p : (Σ _ : α, β) => (option_elim_nat p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    obtain ⟨hq, rfl⟩ := Prod.mk.inj h
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    obtain rfl := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    rfl
  have hsub : (T.sigma S).image (fun p => (option_elim_nat p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (option_elim_nat v) g = ∑ p ∈ T.sigma S, H (option_elim_nat p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (option_elim_nat p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (option_elim_nat p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) sigma_inj_on).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _

omit [IsGalois ℚ L] in
private theorem support_finite_prime_sum (σ : F →ₐ[ℚ] L) (w : Nat.Primes → height_one_spectrum_number_field_height_closure L)
    (hw : ∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (valuation_ratio (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have finite_place_injective : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      simpa only [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h
    have : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := h' ▸ (hw q₂).2
    exact Subtype.ext (unique_prime_in_prime_ideal (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  refine (Set.finite_iUnion fun g => Set.Finite.preimage finite_place_injective.injOn
    (FinitePlace.hasFiniteMulSupport (hgx g))).subset fun q hq => ?_
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  change FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have prime_spec_base_iff : 0 < valuation_ratio (w q) q (g (σ x)) := by
    by_contra hle
    exact hg (by rw [max_eq_right (not_lt.1 hle), zero_mul])
  have h_base_change_pos : (0 : ℝ) < height_one_valuation_log (w q) ((q : ℕ) : L) := by
    exact_mod_cast valuation_of_natural_in_ideal_positive (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < height_one_valuation_log (w q) (g (σ x)) := by
    unfold valuation_ratio at prime_spec_base_iff
    exact (div_pos_iff_of_pos_right h_base_change_pos).1 prime_spec_base_iff
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [finite_place_formula_number_field_height_closure _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

private theorem finite_place_log_sum_bound_number_field_height_closure (h_transpose_commute : valuation_count_identity_number_field_height_closure_3) (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → height_one_spectrum_number_field_height_closure L) (hw : ∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q) {x : F} (hx : x ≠ 0)
        :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (valuation_ratio (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have h_finite_sum_eq : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) =
      ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => ?_
    rw [Set.Finite.coe_toFinset]
    intro h1
    exact boolean_component_weight (by beta_reduce at h1 ⊢; rw [h1, Real.posLog_one])
  generalize hTfin.toFinset = T at h_finite_sum_eq
  have hex : ∀ v : FinitePlace F,
      ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (prime_in_ideal_of_ring_of_integers _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose prime_power_norm hqm using hex
  set c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => max (valuation_ratio (w q) q (g (σ x))) 0 * Real.log q
    with hc
  have c0 : ∀ q g, 0 ≤ c q g := fun q g =>
    mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (prime_power_norm v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) =
        Module.finrank ℚ F * ∑ g ∈ A, c (prime_power_norm v) g := fun v => by
    have h := finite_place_log_galois_sum h_transpose_commute σ (w (prime_power_norm v)) (prime_power_norm v) (hw (prime_power_norm v))
      (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have h_support_finite := support_finite_prime_sum σ w hw hx
  rw [h_finite_sum_eq, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := h_support_finite.toFinset ∪ T.image prime_power_norm)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (h_support_finite.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine double_sum_injection_bound T A prime_power_norm c _ c0
    (fun v boolean_component_weight => Finset.mem_union_right _ (Finset.mem_image_of_mem _ boolean_component_weight)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    places_eq_of_valuation_eq fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem height_lower_bound_proof : height_lower_bound_number_field_height_closure := by
  intro h_transpose_commute L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := finite_place_log_sum_bound_number_field_height_closure h_transpose_commute σ w hw hx
  have hinf := log_sum_galois_embedding_identity σ τ x
  unfold diophantine_approximation_height_bounds.ht averaged_log_height
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end multivariate_polynomial_homogeneous.number_field_height_closure
