module
public import Proofs.height_bound_degree_split
import Proofs.mv_polynomial_l1_norm_2
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial IsDedekindDomain bounded_height_framework.effective_nullstellensatz_projective

section Helpers
variable {k : Type} [Field k] {r : ℕ}

private def vanishing_and_derivative_ideal (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L) :
    Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {p | aeval x p = 0 ∧ ∑ l, y l * aeval x (pderiv l p) = 0}
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨by simp [hp, hq], ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp', hq', add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro a p ⟨hp, hp'⟩
    have h : ∀ l, aeval x (pderiv l (a * p)) = aeval x a * aeval x (pderiv l p) := by
      intro l; simp [Derivation.leibniz, hp]
    refine ⟨by simp [hp], ?_⟩
    simp only [smul_eq_mul, h, mul_left_comm _ (aeval x a), ← Finset.mul_sum, hp', mul_zero]

private lemma span_eq_ideal_membership_equiv {R : Type} [CommSemiring R] {ι ι' : Type} {ρ : ι → R}
    {ρ' : ι' → R} (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) (J : Ideal R) :
    (∀ i, ρ i ∈ J) ↔ ∀ j, ρ' j ∈ J := by
  have key : ∀ {κ : Type} (σ : κ → R), (∀ i, σ i ∈ J) ↔ Ideal.span (Set.range σ) ≤ J :=
    fun σ => by rw [Ideal.span_le, Set.range_subset_iff]; rfl
  rw [key, key, h]

private lemma span_eq_preserves_implicit_function_jacobian_condition {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι' → MvPolynomial (Fin (r + 1)) k}
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {L : Type} [Field L]
    [Algebra k L] (x y : Fin (r + 1) → L) : trivial_square_zero_spec ρ x y ↔ trivial_square_zero_spec ρ' x y :=
  and_congr_right' (span_eq_ideal_membership_equiv h (vanishing_and_derivative_ideal L x y))

private lemma scalar_multiple_preserves_span {ι : Type} (σ : ι → MvPolynomial (Fin (r + 1)) k) {m : k}
    (hm : m ≠ 0) : Ideal.span (Set.range fun i => C m * σ i) = Ideal.span (Set.range σ) := by
  simp_rw [← smul_eq_mul, ← Set.smul_set_range]
  exact Submodule.span_smul_eq_of_isUnit _ _ ((isUnit_iff_ne_zero.mpr hm).map C)

private lemma finite_subset_span {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ s : Finset ι, Ideal.span (Set.range fun i : s => ρ i) = Ideal.span (Set.range ρ) := by
  have hc := (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian (Ideal.span (Set.range ρ)))
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup (fun i => Ideal.span {ρ i})
    (by rw [Ideal.span, Submodule.span_range_eq_iSup])
  refine ⟨s, le_antisymm (Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)) (hs.trans ?_)⟩
  exact iSup₂_le fun i hi => Ideal.span_mono (by rintro _ rfl; exact ⟨⟨i, hi⟩, rfl⟩)

private lemma map_additive_derivations_and_power_series_independence (θ : k) (p q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    eval_poly_ring_hom θ (p + q) = eval_poly_ring_hom θ p + eval_poly_ring_hom θ q :=
  map_add _ _ _

private lemma map_multiplicative_derivations_and_power_series_independence (θ : k) (p q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    eval_poly_ring_hom θ (p * q) = eval_poly_ring_hom θ p * eval_poly_ring_hom θ q :=
  map_mul _ _ _

private lemma map_nat_cast_mul (θ : k) (n : ℕ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    eval_poly_ring_hom θ (C (n : ℤ) * q) = C (n : k) * eval_poly_ring_hom θ q := by
  simp [eval_poly_ring_hom, map_natCast]

private lemma clear_denominator_element [NumberField k] (θ : k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (x : k) : ∃ m : ℕ, 0 < m ∧
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, eval_poly_ring_hom θ q = C ((m : k) * x) := by
  have hx : x ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ θ), hθ]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, one_pos, X none, by simp [eval_poly_ring_hom]⟩
  | algebraMap c =>
    refine ⟨c.den, c.den_pos, C c.num, ?_⟩
    have hc : (c.den : k) * algebraMap ℚ k c = (c.num : k) := by
      rw [eq_ratCast]; exact_mod_cast Rat.den_mul_eq_num c
    rw [hc]
    simp [eval_poly_ring_hom]
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, p, hp⟩ := hx
    obtain ⟨n, hn, q, hq⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * p + C (m : ℤ) * q, ?_⟩
    rw [map_additive_derivations_and_power_series_independence, map_nat_cast_mul, map_nat_cast_mul, hp, hq, ← C_mul, ← C_mul,
      ← C_add]
    congr 1
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, p, hp⟩ := hx
    obtain ⟨n, hn, q, hq⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, p * q, ?_⟩
    rw [map_multiplicative_derivations_and_power_series_independence, hp, hq, ← C_mul]
    congr 1
    push_cast
    ring

private lemma clear_denominator_polynomial_derivations_and_power_series_independence [NumberField k] (θ : k)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (P : MvPolynomial (Fin (r + 1)) k) :
    ∃ m : ℕ, 0 < m ∧
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, eval_poly_ring_hom θ q = C (m : k) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨m, hm, q, hq⟩ := clear_denominator_element (r := r) θ hθ a
    exact ⟨m, hm, q, by rw [hq, C_mul]⟩
  | add P Q hP hQ =>
    obtain ⟨m, hm, p, hp⟩ := hP
    obtain ⟨n, hn, q, hq⟩ := hQ
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * p + C (m : ℤ) * q, ?_⟩
    rw [map_additive_derivations_and_power_series_independence, map_nat_cast_mul, map_nat_cast_mul, hp, hq]
    push_cast
    simp only [C_mul]
    ring
  | mul_X P l hP =>
    obtain ⟨m, hm, p, hp⟩ := hP
    refine ⟨m, hm, p * X (some l), ?_⟩
    rw [map_multiplicative_derivations_and_power_series_independence, hp, mul_assoc]
    simp [eval_poly_ring_hom]

private lemma exists_common_denominator_for_polynomials [NumberField k] {τ : Type} [Finite τ]
    (θ : k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (P : τ → MvPolynomial (Fin (r + 1)) k) :
    ∃ m : ℕ, 0 < m ∧ ∀ j,
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, eval_poly_ring_hom θ q = C (m : k) * P j := by
  classical
  have := Fintype.ofFinite τ
  choose m hm q hq using fun j => clear_denominator_polynomial_derivations_and_power_series_independence θ hθ (P j)
  refine ⟨∏ j, m j, Finset.prod_pos fun j _ => hm j,
    fun j => ⟨C ((∏ i ∈ Finset.univ.erase j, m i : ℕ) : ℤ) * q j, ?_⟩⟩
  rw [map_nat_cast_mul, hq j, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc,
    ← C_mul]
  push_cast
  rfl

end Helpers

section Transfer
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ρ' : ι' → MvPolynomial (Fin (r + 1)) k}

private def gluing_data.transfer (ω : gluing_data ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) (m : k) (hm : m ≠ 0) :
    gluing_data ρ' where
  M := ω.M
  g := ω.g
  c a b l := C m * ω.c a b l
  homogeneous a b l := by simpa using (ω.homogeneous a b l).C_mul m
  glue L _ _ x y hxy a b b' := by
    have := ω.glue L x y ((span_eq_preserves_implicit_function_jacobian_condition h x y).2 hxy) a b b'
    simp only [map_mul, aeval_C, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm, this, mul_left_comm]
  cone_log_separation L _ _ x y hxy := by
    have hm' : algebraMap k L m ≠ 0 := (map_ne_zero_iff _ (algebraMap k L).injective).mpr hm
    simp only [map_mul, aeval_C, mul_assoc, ← Finset.mul_sum, mul_eq_zero, hm', false_or]
    exact ω.cone_log_separation L x y ((span_eq_preserves_implicit_function_jacobian_condition h x y).2 hxy)

private lemma gluing_data.transfer_preserves_property (ω : gluing_data ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {m : k} (hm : m ≠ 0)
    (hω : ω.ring_like_structure_on_relation) : (ω.transfer h m hm).ring_like_structure_on_relation := by
  intro L _ _ x y y' hy hy' a b hb hyb h_extra_hyp_2
  have := hω L x y y' ((span_eq_preserves_implicit_function_jacobian_condition h x y).2 hy)
    ((span_eq_preserves_implicit_function_jacobian_condition h x y').2 hy') a b hb hyb h_extra_hyp_2
  simp only [gluing_data.transfer, pderiv_C_mul, map_mul, aeval_C, mul_assoc, ← Finset.mul_sum, this,
    mul_zero]

private lemma gluing_data.transfer_preserves_witness (ω : gluing_data ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {m : k} (hm : m ≠ 0) {E : Type}
    [Field E] [Algebra k E] {z : Fin (r + 1) → E} (hz : (ω.transfer h m hm).schneider_transcendence_height z) :
    ω.schneider_transcendence_height z := by
  obtain ⟨b, K, _, _, ξ, hzb, hξ, hadj, hρ, hG, hpos, h_deformation⟩ := hz
  unfold gluing_data.schneider_transcendence_height
  refine ⟨b, K, inferInstance, inferInstance, ξ, hzb, hξ, hadj, ?_, hG, hpos, ?_⟩
  · have := span_eq_ideal_membership_equiv h
      (RingHom.ker ((aeval ξ).toRingHom.comp (map (algebraMap k E))))
    simp only [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      at this
    exact this.2 hρ
  · have he : algebraMap k E m ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).mpr hm
    have frame_derivative_formula : (fun a => ∑ l, aeval ξ (map (algebraMap k E) ((ω.transfer h m hm).c a b l)) •
        KaehlerDifferential.D E K (ξ l)) = fun a => algebraMap k E m • ∑ l,
          aeval ξ (map (algebraMap k E) (ω.c a b l)) • KaehlerDifferential.D E K (ξ l) := by
      funext a
      simp only [gluing_data.transfer, map_mul, map_C, aeval_C, mul_smul, Finset.smul_sum,
        algebraMap_smul]
    rw [frame_derivative_formula] at h_deformation
    change finrank E (Submodule.span E (Set.range fun a : Fin ω.g => algebraMap k E m • ∑ l,
      aeval ξ (map (algebraMap k E) (ω.c a b l)) • KaehlerDifferential.D E K (ξ l))) = _ at h_deformation
    rwa [← Set.smul_set_range,
      Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr he)] at h_deformation

end Transfer

section Count
open IsDedekindDomain.HeightOneSpectrum

private lemma log_norm_bound_by_degree {F : Type} [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 0 < m)
    (hT : ∀ v ∈ T, (m : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * Real.log m := by
  have kernel_nonzero : ∀ v ∈ T, ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≠ 0 := fun v _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [← Real.log_prod kernel_nonzero, ← Real.log_pow]
  have hdvd : ∏ v ∈ T, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) fun v frame_derivative_formula => ?_
    · have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hT v frame_derivative_formula
  have hle := Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hle
  apply Real.log_le_log
    (Finset.prod_pos fun v frame_derivative_formula => lt_of_le_of_ne (Nat.cast_nonneg _) (kernel_nonzero v frame_derivative_formula).symm)
  exact_mod_cast hle

private lemma height_scaling_inequality_derivations_and_power_series_independence {r : ℕ} {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (t : F) (e : ℕ) {m : ℕ} (hm : 0 < m) :
    aux_h_list_length_sum z ((m : F) * t) e ≤ aux_h_list_length_sum z t e + finrank ℚ F * Real.log m := by
  classical
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set A := {v : HeightOneSpectrum (𝓞 F) |
    ∃ b, v.valuation F ((m : F) * t) < v.valuation F (z b) ^ e}
  set B := {v : HeightOneSpectrum (𝓞 F) | ∃ b, v.valuation F t < v.valuation F (z b) ^ e}
  have hf : ∀ v, 0 ≤ f v := fun v => Real.log_natCast_nonneg _
  have nonvanishing_log_representation : 0 ≤ finrank ℚ F * Real.log m :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hBA : B ⊆ A := by
    rintro v ⟨b, hb⟩
    refine ⟨b, lt_of_le_of_lt ?_ hb⟩
    rw [map_mul]
    exact mul_le_of_le_one_left' (by
      rw [← map_natCast (algebraMap (𝓞 F) F)]; exact v.valuation_le_one _)
  have hAB : ∀ v ∈ A, v ∉ B → (m : 𝓞 F) ∈ v.asIdeal := by
    rintro v ⟨b, hb⟩ frame_derivative_formula
    rw [← valuation_lt_one_iff_mem (K := F)]
    by_contra h1
    have h_coeff_eq_15 : 1 ≤ v.valuation F (m : F) := by simpa using not_lt.mp h1
    apply frame_derivative_formula
    refine ⟨b, lt_of_le_of_lt ?_ hb⟩
    rw [map_mul]
    exact le_mul_of_one_le_left' h_coeff_eq_15
  change ∑ᶠ v ∈ A, f v ≤ ∑ᶠ v ∈ B, f v + _
  have hB0 : 0 ≤ ∑ᶠ v ∈ B, f v := finsum_nonneg fun v => finsum_nonneg fun _ => hf v
  by_cases hA : A.Finite
  · have hBf := hA.subset hBA
    rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hBf,
      ← Finset.sum_sdiff ((Set.Finite.toFinset_subset_toFinset (hs := hBf) (ht := hA)).mpr hBA),
      add_comm]
    gcongr
    refine log_norm_bound_by_degree _ hm fun v frame_derivative_formula => ?_
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at frame_derivative_formula
    exact hAB v frame_derivative_formula.1 frame_derivative_formula.2
  · have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun v => by
      have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
      have h1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    rw [finsum_mem_eq_zero_of_infinite (by rwa [hsupp, Set.inter_univ])]
    linarith

end Count

section approximation_condition_weighted_triple_approximation

private def size {σ : Type} (q : MvPolynomial σ ℤ) : ℕ :=
  q.totalDegree + bounded_height_framework.V.algebraic_independence_bounding.mv_polynomial_l1_norm_polynomial_l1_norm_height q

private lemma size_bound_implies_coefficient_bound {σ : Type} {q : MvPolynomial σ ℤ} {g : ℕ} (h : size q ≤ g) :
    bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q := by
  unfold size at h
  have := Nat.lt_two_pow_self (n := g)
  exact bounded_height_framework.V.algebraic_independence_bounding.bounded_iff_degree_and_coeff_sum.mpr ⟨by omega, by omega⟩

private lemma factor_through_valuation (k : Type) [Field k] [NumberField k] :
    ∃ θ : k, IntermediateField.adjoin ℚ {θ} = ⊤ ∧
      ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aeval (fun _ => θ) μ = 0 := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (IsAlgebraic.of_finite ℚ θ)
  refine ⟨θ, hθ, (uniqueAlgEquiv ℤ Unit).symm p,
    (map_ne_zero_iff _ (uniqueAlgEquiv ℤ Unit).symm.injective).mpr hp0, ?_⟩
  rw [MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv_symm, ← Polynomial.aeval_def, hp]

private lemma exists_finite_subset_with_good_transfer {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (hμ : aeval (fun _ => θ) μ = 0) (ω : gluing_data ρ)
    (g₀ : ℕ) :
    ∃ (S : Finset ι) (m₁ : ℕ) (h_deformation : Ideal.span (Set.range ρ) =
        Ideal.span (Set.range fun i : S => C (m₁ : k) * ρ i)) (m : k) (hm : m ≠ 0) (g : ℕ),
      g₀ ≤ g ∧ bounded_complexity_condition_derivation_height_main g θ (fun i : S => C (m₁ : k) * ρ i) (ω.transfer h_deformation m hm) := by
  classical
  obtain ⟨S, hS⟩ := finite_subset_span ρ
  obtain ⟨m₁, hm₁, hq₁⟩ := exists_common_denominator_for_polynomials θ hθ fun i : S => ρ i
  choose q₁ hq₁ using hq₁
  obtain ⟨m₂, hm₂, hq₂⟩ := exists_common_denominator_for_polynomials θ hθ
    fun x : Fin ω.g × Fin (r + 1) × Fin (r + 1) => ω.c x.1 x.2.1 x.2.2
  choose q₂ hq₂ using hq₂
  have h_deformation : Ideal.span (Set.range ρ) =
      Ideal.span (Set.range fun i : S => C (m₁ : k) * ρ i) := by
    rw [scalar_multiple_preserves_span _ (Nat.cast_ne_zero.mpr hm₁.ne'), hS]
  let g := g₀ + size μ + ∑ i, size (q₁ i) + ∑ x, size (q₂ x) + S.card + (r + 1) + ω.M + ω.g
  have h₁ : ∀ i, size (q₁ i) ≤ g := fun i => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q₁ j))) (Finset.mem_univ i)
    omega
  have h₂ : ∀ x, size (q₂ x) ≤ g := fun x => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q₂ j))) (Finset.mem_univ x)
    omega
  refine ⟨S, m₁, h_deformation, m₂, Nat.cast_ne_zero.mpr hm₂.ne', g, by omega, hθ,
    ⟨μ, hμ0, size_bound_implies_coefficient_bound (by omega), hμ⟩, by simp only [Fintype.card_coe]; omega,
    by omega, by simp only [gluing_data.transfer]; omega, by simp only [gluing_data.transfer]; omega,
    fun i => ⟨q₁ i, size_bound_implies_coefficient_bound (h₁ i), hq₁ i⟩,
    fun a b l => ⟨q₂ (a, b, l), size_bound_implies_coefficient_bound (h₂ _), hq₂ (a, b, l)⟩⟩

end approximation_condition_weighted_triple_approximation

theorem theorem_derivations_and_power_series_independence_2 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (h : height_bound_with_degree_split A B) :
    main_height_bound_statement_derivations_and_power_series_independence := by
  classical
  intro k _ _ r ι ρ deg total_coeff_degree ⟨ω⟩ s e he hs d
  obtain ⟨θ, hθ, μ, hμ0, hμ⟩ := factor_through_valuation k
  obtain ⟨m₃, h_common_multiple, q₃, hq3_2⟩ := clear_denominator_polynomial_derivations_and_power_series_independence θ hθ s
  obtain ⟨S, m₁, h_deformation, m, hm, g, hg, h_condition_5⟩ := exists_finite_subset_with_good_transfer hθ hμ0 hμ ω (size q₃ + e)
  have hhom : (eval_poly_ring_hom θ q₃).IsHomogeneous e := by rw [hq3_2]; exact hs.C_mul _
  refine ⟨A g + A g * d * Real.log m₃ + B g d, fun F _ _ _ h_exists_f_3 z hz log_height_upper_bound_height_bounds_and_monotonicity => ?_⟩
  have complex_sign_to_zmod2 : aeval z (eval_poly_ring_hom θ q₃) = (m₃ : F) * aeval z s := by simp [hq3_2]
  have hsz' : aeval z (eval_poly_ring_hom θ q₃) ≠ 0 := by
    rw [complex_sign_to_zmod2]; exact mul_ne_zero (Nat.cast_ne_zero.mpr h_common_multiple.ne') log_height_upper_bound_height_bounds_and_monotonicity
  have log_bound_2 := h g k θ r S (fun i : S => C (m₁ : k) * ρ i) (fun i => deg i)
    (fun i => (total_coeff_degree i).C_mul _) (ω.transfer h_deformation m hm) h_condition_5 q₃ e
    (size_bound_implies_coefficient_bound (by omega)) he (by omega) hhom F z (fun i => by simp [hz]) hsz'
  have h_factorization_11 := height_scaling_inequality_derivations_and_power_series_independence z (aeval z s) e h_common_multiple
  rw [complex_sign_to_zmod2] at log_bound_2
  rw [h_exists_f_3] at log_bound_2 h_factorization_11
  have hL := nonneg_log_discriminant F
  have morphism_evaluation_at_points := discriminant_form_nonneg z (aeval z s) e
  have hlm : 0 ≤ Real.log m₃ := Real.log_natCast_nonneg _
  have hA : (0 : ℝ) ≤ A g := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B g d := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have normalized_cross_term : 0 ≤ (A g : ℝ) * d * Real.log m₃ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h_factorization_11 hA, mul_nonneg normalized_cross_term (add_nonneg morphism_evaluation_at_points hL),
    mul_nonneg hA (add_nonneg morphism_evaluation_at_points hL), mul_nonneg hB morphism_evaluation_at_points, mul_nonneg hA morphism_evaluation_at_points]

theorem theorem_derivations_and_power_series_independence_3 (B : ℕ → ℕ → ℕ) (h : height_upper_bound_statement B) : auxiliary_height_bound_statement_derivations_and_power_series_independence := by
  classical
  intro k _ _ r ι ρ deg total_coeff_degree ω hω d
  obtain ⟨θ, hθ, μ, hμ0, hμ⟩ := factor_through_valuation k
  obtain ⟨S, m₁, h_deformation, m, hm, g, -, h_condition_5⟩ := exists_finite_subset_with_good_transfer hθ hμ0 hμ ω 0
  refine ⟨B g d, fun F _ _ _ h_exists_f_3 z norm_nonneg_z hz homogeneous_submodule_as_span => ?_⟩
  have log_bound_2 := h g k θ r S (fun i : S => C (m₁ : k) * ρ i) (fun i => deg i)
    (fun i => (total_coeff_degree i).C_mul _) (ω.transfer h_deformation m hm) (ω.transfer_preserves_property h_deformation hm hω) h_condition_5 F
    z norm_nonneg_z (fun i => by simp [hz]) fun h' => homogeneous_submodule_as_span (ω.transfer_preserves_witness h_deformation hm h')
  rwa [h_exists_f_3] at log_bound_2

end valuation_height_bounds_3.derivations_and_power_series_independence
