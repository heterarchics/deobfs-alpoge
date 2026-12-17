import Proofs.finite_place_conductor
import Proofs.valuation_subring_bounds_2
import Proofs.different_discriminant_divisibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open NumberField Height Module E291425 ENNReal
noncomputable section

structure number_field_data where
  F : IntermediateField ℚ dual_algebraic_closure_Q
  fin : FiniteDimensional ℚ F
instance (K : number_field_data) : NumberField K.F := { to_finiteDimensional := K.fin }
def number_field_data.gen {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) : number_field_data := ⟨IntermediateField.adjoin ℚ (Set.range x),
  IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral⟩
theorem number_field_data.mem_3 {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) (i : ι) : x i ∈ (number_field_data.gen x).F :=
  IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
def number_field_data.sup_2 (K K' : number_field_data) : number_field_data := ⟨K.F ⊔ K'.F, by have := K.fin; have := K'.fin; infer_instance⟩

def weighted_sum_sieve_parameters_and_approximation {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) : ℝ :=
  logHeight (fun i => (⟨x i, number_field_data.mem_3 x i⟩ : (number_field_data.gen x).F)) / finrank ℚ (number_field_data.gen x).F

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
theorem product_formula_mul_height_reduction_valuation_roth {α K : Type*} [Field K] [NumberField K] (a : α → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (a i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (a i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (a i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      ⨆ i, ‖φ (a i)‖ = ⨆ i, w (a i) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem norm_composition_product_reduction_valuation_roth {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : (K →+* ℂ) → ℝ) :
    ∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L)) = (∏ φ : K →+* ℂ, f φ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => DFunLike.congr_fun ψ.2 r }
      invFun := fun g => ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun ψ => rfl
      right_inv := fun g => rfl }

theorem mul_height_extension_reduction_valuation_roth {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight a ^ finrank K L := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose b hb using hc
  have hc0 : ((c : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.2
  set d : K := ((c : 𝓞 K) : K)
  have h_derivative_bound_2 : (fun i => ((b i : 𝓞 K) : K)) = d • a := by
    funext i
    simpa [Algebra.smul_def] using hb i
  have hbL : (fun i => algebraMap K L (b i)) =
      algebraMap K L d • fun i => algebraMap K L (a i) := by
    funext i
    have hi := congr_fun h_derivative_bound_2 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hK0 : (fun i => ((b i : 𝓞 K) : K)) ≠ 0 := by
    rw [h_derivative_bound_2]
    exact smul_ne_zero hc0 ha
  have corollary_Q : b ≠ 0 := fun h => hK0 (by simp [h]; rfl)
  let b' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (b i)
  have l_pos : (fun i => ((b' i : 𝓞 L) : L)) ≠ 0 := by
    intro h
    refine hK0 (funext fun i => (algebraMap K L).injective ?_)
    have hi : ((b' i : 𝓞 L) : L) = 0 := congr_fun h i
    rw [Pi.zero_apply, map_zero]
    exact hi
  have h_basis_prop_2 : b' ≠ 0 := fun h => l_pos (by simp [h]; rfl)
  have h_deformation : Ideal.span (Set.range b') =
      (Ideal.span (Set.range b)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have eK := absNorm_mul_finprod_finitePlace_eq_one corollary_Q
  have eL := absNorm_mul_finprod_finitePlace_eq_one h_basis_prop_2
  rw [h_deformation, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at eL
  rw [← mulHeight_smul_eq_mulHeight a hc0, ← h_derivative_bound_2,
    ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0), ← hbL]
  change mulHeight (fun i => ((b' i : 𝓞 L) : L)) = _
  rw [NumberField.mulHeight_eq l_pos, NumberField.mulHeight_eq hK0,
    eq_inv_of_mul_eq_one_right eK, eq_inv_of_mul_eq_one_right eL,
    product_formula_mul_height_reduction_valuation_roth, product_formula_mul_height_reduction_valuation_roth]
  have gauss_theta_result := norm_composition_product_reduction_valuation_roth (L := L) (fun φ : K →+* ℂ => ⨆ i, ‖φ (b i)‖)
  change ∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖ = _ at gauss_theta_result
  change (∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖) * _ = _
  rw [gauss_theta_result]
  push_cast
  rw [mul_pow, inv_pow]

theorem log_height_extension_reduction_valuation_roth {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    logHeight (fun i => algebraMap K L (a i)) = finrank K L * logHeight a := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mul_height_extension_reduction_valuation_roth,
    Real.log_pow]

theorem norm_compatible_with_embedding (K : number_field_data) (x : ι → K.F) :
    weighted_sum_sieve_parameters_and_approximation (fun i => (x i : dual_algebraic_closure_Q)) = logHeight x / finrank ℚ K.F := by
  set K₀ := number_field_data.gen (fun i => (x i : dual_algebraic_closure_Q))
  have hle : K₀.F ≤ K.F :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2)
  let _ : Algebra K₀.F K.F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₀.F K.F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hx : (fun i => algebraMap K₀.F K.F ⟨x i, number_field_data.mem_3 _ i⟩) = x :=
    funext fun i => Subtype.ext rfl
  have h1 := log_height_extension_reduction_valuation_roth (K := K₀.F) (L := K.F)
    (fun i => (⟨x i, number_field_data.mem_3 _ i⟩ : K₀.F))
  rw [hx] at h1
  have hpos : (0 : ℝ) < finrank K₀.F K.F := Nat.cast_pos.mpr Module.finrank_pos
  have h_diag_im_lower_bound : (0 : ℝ) < finrank ℚ K₀.F := Nat.cast_pos.mpr Module.finrank_pos
  have : Module.Free K₀.F K.F := Module.Free.of_divisionRing _ _
  change logHeight (fun i => (⟨x i, number_field_data.mem_3 _ i⟩ : K₀.F)) / (finrank ℚ K₀.F : ℝ) = _
  rw [h1, ← Module.finrank_mul_finrank ℚ K₀.F K.F]
  push_cast
  field_simp
theorem abs_log_height_nonneg (x : ι → dual_algebraic_closure_Q) : 0 ≤ weighted_sum_sieve_parameters_and_approximation x :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem height_smul_invariant_reduction_valuation_roth (x : ι → dual_algebraic_closure_Q) {c : dual_algebraic_closure_Q} (hc : c ≠ 0) : weighted_sum_sieve_parameters_and_approximation (c • x) = weighted_sum_sieve_parameters_and_approximation x := by
  let y : Option ι → dual_algebraic_closure_Q := fun o => o.elim c x
  let K := number_field_data.gen y
  let x' : ι → K.F := fun i => ⟨x i, number_field_data.mem_3 y (some i)⟩
  let c' : K.F := ⟨c, number_field_data.mem_3 y none⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h1 := norm_compatible_with_embedding K (c' • x')
  have h2 := norm_compatible_with_embedding K x'
  rw [Height.logHeight_smul_eq_logHeight x' hc'] at h1
  exact h1.trans h2.symm
theorem height_pow_reduction_valuation_roth (x : ι → dual_algebraic_closure_Q) (n : ℕ) : weighted_sum_sieve_parameters_and_approximation (fun i => x i ^ n) = n * weighted_sum_sieve_parameters_and_approximation x := by
  let y : ι → (number_field_data.gen x).F := fun i => ⟨x i, number_field_data.mem_3 x i⟩
  have h := norm_compatible_with_embedding (number_field_data.gen x) (y ^ n)
  simp only [Pi.pow_apply, IntermediateField.coe_pow, logHeight_pow] at h
  rw [h, mul_div_assoc]
  rfl
theorem height_const_zero (c : dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [weighted_sum_sieve_parameters_and_approximation, logHeight_eq_zero_of_subsingleton, zero_div]
  · set y : (number_field_data.gen fun _ : ι => c).F := ⟨c, number_field_data.mem_3 _ i₀⟩
    have hy : (fun i => (⟨c, number_field_data.mem_3 (fun _ : ι => c) i⟩ : (number_field_data.gen fun _ : ι => c).F)) = y • 1 :=
      funext fun i => Subtype.ext (by simp [y])
    rw [weighted_sum_sieve_parameters_and_approximation, hy]
    rcases eq_or_ne y 0 with hc | hc
    · rw [hc, zero_smul, logHeight_zero, zero_div]
    · rw [logHeight_smul_eq_logHeight _ hc, logHeight_one, zero_div]
theorem height_mul_additive {x : ι → dual_algebraic_closure_Q} {y : ι' → dual_algebraic_closure_Q} (hx : x ≠ 0) (hy : y ≠ 0) :
    weighted_sum_sieve_parameters_and_approximation (fun p : ι × ι' => x p.1 * y p.2) = weighted_sum_sieve_parameters_and_approximation x + weighted_sum_sieve_parameters_and_approximation y := by
  set K : number_field_data := (number_field_data.gen x).sup_2 (number_field_data.gen y)
  have max_valuation : ∀ i, x i ∈ K.F := fun i => (le_sup_left : (number_field_data.gen x).F ≤ _) (number_field_data.mem_3 x i)
  have my : ∀ j, y j ∈ K.F := fun j => (le_sup_right : (number_field_data.gen y).F ≤ _) (number_field_data.mem_3 y j)
  set x' : ι → K.F := fun i => ⟨x i, max_valuation i⟩
  set y' : ι' → K.F := fun j => ⟨y j, my j⟩
  have hx' : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  have hy' : y' ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨j, fun h => hj (congrArg Subtype.val h)⟩
  have e1 : weighted_sum_sieve_parameters_and_approximation x = logHeight x' / finrank ℚ K.F := norm_compatible_with_embedding K x'
  have e2 : weighted_sum_sieve_parameters_and_approximation y = logHeight y' / finrank ℚ K.F := norm_compatible_with_embedding K y'
  have phi_preserves_sum_condition : weighted_sum_sieve_parameters_and_approximation (fun p : ι × ι' => x p.1 * y p.2) =
      logHeight (fun p : ι × ι' => x' p.1 * y' p.2) / finrank ℚ K.F :=
    norm_compatible_with_embedding K (fun p : ι × ι' => x' p.1 * y' p.2)
  rw [e1, e2, phi_preserves_sum_condition, logHeight_fun_mul_eq hx' hy', add_div]
end

def proper_valuation_subring : Type := {O : ValuationSubring dual_algebraic_closure_Q // O ≠ ⊤}
abbrev proper_valuation_subring.v (O : proper_valuation_subring) := O.1.valuation
def proper_valuation_subring.negation_equiv (O : proper_valuation_subring) : ℕ := sInf {n : ℕ | 0 < n ∧ O.v (n : dual_algebraic_closure_Q) < 1}
theorem integral_valuation_le_one_reduction_valuation_roth (O : ValuationSubring dual_algebraic_closure_Q) {x : dual_algebraic_closure_Q}
    (hx : IsIntegral ℤ x) : O.valuation x ≤ 1 := by
  have h : IsIntegral O x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact O.valuation_le_one y

theorem valuation_subring_height_one_spectrum (K : number_field_data) (O : proper_valuation_subring) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F),
      ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : dual_algebraic_closure_Q) < 1 := by
  have hle (a : 𝓞 K.F) : O.v ((a : K.F) : dual_algebraic_closure_Q) ≤ 1 :=
    integral_valuation_le_one_reduction_valuation_roth O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F dual_algebraic_closure_Q))
  let φ : 𝓞 K.F →+* O.1 :=
    ((algebraMap K.F dual_algebraic_closure_Q).comp (algebraMap (𝓞 K.F) K.F)).codRestrict O.1.toSubring
      fun a => (O.1.valuation_le_one_iff _).mp (hle a)
  let P : Ideal (𝓞 K.F) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hP (a : 𝓞 K.F) : a ∈ P ↔ O.v ((a : K.F) : dual_algebraic_closure_Q) < 1 := O.1.valuation_lt_one_iff (φ a)
  obtain ⟨x, hx⟩ : ∃ x : dual_algebraic_closure_Q, x ∉ O.1 := by
    by_contra! h
    exact O.2 (top_unique fun x _ => h x)
  obtain ⟨n, quadratic_form_real_part_nonnegativity, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hlt : O.v (n : dual_algebraic_closure_Q) < 1 := by
    have h1 := integral_valuation_le_one_reduction_valuation_roth O.1 hn
    have h2 : 1 < O.v x := by
      rw [← not_le, O.1.valuation_le_one_iff]; exact hx
    rw [zsmul_eq_mul, map_mul] at h1
    by_contra! h3
    exact absurd (h1.trans_lt' (h2.trans_le (le_mul_of_one_le_left' h3))) (lt_irrefl _)
  refine ⟨⟨P, Ideal.comap_isPrime φ _, fun h => ?_⟩, hP⟩
  have : (n : 𝓞 K.F) ∈ P := (hP _).mpr (by simpa using hlt)
  rw [h, Ideal.mem_bot] at this
  exact quadratic_form_real_part_nonnegativity (by exact_mod_cast this)

theorem valuation_order_equivalence_reduction_valuation_roth (K : number_field_data) (O : proper_valuation_subring) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F))
    (ratio_le_sum_cross : ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : dual_algebraic_closure_Q) < 1) (x y : K.F) :
    O.v (x : dual_algebraic_closure_Q) ≤ O.v (y : dual_algebraic_closure_Q) ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  let w := O.1.valuation.comap (algebraMap K.F dual_algebraic_closure_Q)
  have hw (z : K.F) : w z = O.v (z : dual_algebraic_closure_Q) := rfl
  have hle (a : 𝓞 K.F) : w (algebraMap (𝓞 K.F) K.F a) ≤ 1 :=
    integral_valuation_le_one_reduction_valuation_roth O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F dual_algebraic_closure_Q))
  have hsub : (v.valuation K.F).valuationSubring ≤ w.valuationSubring := by
    intro z hz
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K.F) z hz
    have moller_column_decomposition : w (algebraMap (𝓞 K.F) K.F d) = 1 :=
      le_antisymm (hle d) (not_lt.mp fun h => hd ((ratio_le_sum_cross d).mpr h))
    have h := congrArg w hnd
    rw [map_mul, moller_column_decomposition, mul_one] at h
    show w z ≤ 1
    rw [h]
    exact hle n
  have htop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    refine (w.valuationSubring_eq_top_iff.mp h) ⟨⟨algebraMap (𝓞 K.F) K.F a, ?_, ((ratio_le_sum_cross a).mp ha).ne⟩⟩
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K.F) K.F)).mpr ha0
  have : Ring.KrullDimLE 1 (v.valuation K.F).valuationSubring :=
    inferInstanceAs (Ring.KrullDimLE 1 (v.valuation K.F).integer)
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub htop
  exact (((v.valuation K.F).isEquiv_iff_valuationSubring w).mpr heq x y).symm

theorem finite_place_mk_le_iff_valuation_le (K : number_field_data) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) (x y : K.F) :
    FinitePlace.mk v x ≤ FinitePlace.mk v y ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem height_one_spectrum_membership_iff_valuation_lt_one (K : number_field_data) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) :
    ∃ O : proper_valuation_subring, ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : dual_algebraic_closure_Q) < 1 := by
  let f : (v.valuation K.F).integer →+* dual_algebraic_closure_Q :=
    (algebraMap K.F dual_algebraic_closure_Q).comp (v.valuation K.F).integer.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key (a : 𝓞 K.F) : a ∈ v.asIdeal ↔ B.valuation ((a : K.F) : dual_algebraic_closure_Q) < 1 := by
    have ha : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ 1 := v.valuation_le_one a
    let b : (v.valuation K.F).integer := ⟨_, ha⟩
    rw [← v.valuation_lt_one_iff_mem (K := K.F) a]
    have h1 : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) < 1 ↔ ¬ IsUnit b := by
      rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
      exact and_iff_right ha
    have h2 : B.valuation ((a : K.F) : dual_algebraic_closure_Q) < 1 ↔ ¬ IsUnit (f.codRestrict B.toSubring hB b) := by
      change B.valuation ((f.codRestrict B.toSubring hB b : B) : dual_algebraic_closure_Q) < 1 ↔ _
      rw [← B.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2, isUnit_map_iff]
  refine ⟨⟨B, fun h => ?_⟩, key⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine (B.eq_top_iff.mp h) ⟨⟨((a : K.F) : dual_algebraic_closure_Q), ?_, ((key a).mp ha).ne⟩⟩
  rw [Valuation.ne_zero_iff]
  exact_mod_cast ha0

theorem exists_map_embedding (K : number_field_data) : ∃ ρ : proper_valuation_subring → FinitePlace K.F, Function.Surjective ρ ∧
    ∀ O (x y : K.F), ρ O x ≤ ρ O y ↔ O.v x ≤ O.v y := by
  choose v ratio_le_sum_cross using valuation_subring_height_one_spectrum K
  refine ⟨fun O => FinitePlace.mk (v O), fun w => ?_, fun O x y => ?_⟩
  · obtain ⟨O, hO⟩ := height_one_spectrum_membership_iff_valuation_lt_one K (FinitePlace.maximalIdeal w)
    refine ⟨O, (congrArg FinitePlace.mk ?_).trans (FinitePlace.mk_maximalIdeal w)⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => (ratio_le_sum_cross O a).trans (hO a).symm)
  · exact (finite_place_mk_le_iff_valuation_le K (v O) x y).trans (valuation_order_equivalence_reduction_valuation_roth K O (v O) (ratio_le_sum_cross O) x y).symm
def number_field_data.project_x (K : number_field_data) : proper_valuation_subring → FinitePlace K.F := (exists_map_embedding K).choose
theorem number_field_data.finite_place_map_surjective (K : number_field_data) : Function.Surjective K.project_x := (exists_map_embedding K).choose_spec.1
theorem number_field_data.finite_place_map_le_iff_valuation_le (K : number_field_data) (O : proper_valuation_subring) (x y : K.F) : K.project_x O x ≤ K.project_x O y ↔ O.v x ≤ O.v y := (exists_map_embedding K).choose_spec.2 O x y
theorem number_field_data.finite_place_map_nat_lt_one_iff_valuation_lt_one (K : number_field_data) (O : proper_valuation_subring) (n : ℕ) :
    K.project_x O (n : K.F) < 1 ↔ O.v (n : dual_algebraic_closure_Q) < 1 := by
  have h := K.finite_place_map_le_iff_valuation_le O 1 (n : K.F)
  rw [map_one] at h
  have hc : (((n : K.F) : dual_algebraic_closure_Q)) = (n : dual_algebraic_closure_Q) := by simp
  have h1 : (((1 : K.F) : dual_algebraic_closure_Q)) = 1 := by simp
  rw [hc, h1, map_one] at h
  rw [← not_le, ← not_le, h]

theorem number_field_data.finite_place_map_underlying_prime_eq (K : number_field_data) (O : proper_valuation_subring) : finite_place_conductor (K.project_x O) = O.negation_equiv := by
  unfold finite_place_conductor proper_valuation_subring.negation_equiv
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, number_field_data.finite_place_map_nat_lt_one_iff_valuation_lt_one]
theorem proper_valuation_subring.valuation_subring_exists_positive_nat_lt_one (O : proper_valuation_subring) : ∃ n : ℕ, 0 < n ∧ O.v (n : dual_algebraic_closure_Q) < 1 := by
  by_contra h
  push Not at h
  apply O.2
  rw [eq_top_iff]
  intro x _
  have ratio_le_sum_cross : ∀ n : ℕ, 0 < n → O.v (n : dual_algebraic_closure_Q) = 1 := fun n hn =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)) (h n hn)
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, hm, hint⟩ := hx.exists_integral_multiple
  have hO : IsIntegral O.1 (m • x) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  have h_deriv_on_ratfunc : O.v (m • x) ≤ 1 := by
    rw [← hy]
    exact O.1.valuation_le_one y
  have hvm : O.v (m : dual_algebraic_closure_Q) = 1 := by
    rcases Int.natAbs_eq m with h' | h'
    · rw [h', Int.cast_natCast]
      exact ratio_le_sum_cross _ (Int.natAbs_pos.2 hm)
    · rw [h', Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
      exact ratio_le_sum_cross _ (Int.natAbs_pos.2 hm)
  rw [zsmul_eq_mul, map_mul, hvm, one_mul] at h_deriv_on_ratfunc
  exact (O.1.valuation_le_one_iff x).1 h_deriv_on_ratfunc

theorem proper_valuation_subring.valuation_subring_prime_char (O : proper_valuation_subring) : O.negation_equiv.Prime ∧ ∀ n : ℕ, O.v (n : dual_algebraic_closure_Q) < 1 ↔ O.negation_equiv ∣ n := by
  have hle : ∀ n : ℕ, O.v (n : dual_algebraic_closure_Q) ≤ 1 := fun n =>
    (O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)
  have hmem : O.negation_equiv ∈ {n : ℕ | 0 < n ∧ O.v (n : dual_algebraic_closure_Q) < 1} :=
    Nat.sInf_mem (proper_valuation_subring.valuation_subring_exists_positive_nat_lt_one O)
  have hdvd : ∀ n : ℕ, O.v (n : dual_algebraic_closure_Q) < 1 ↔ O.negation_equiv ∣ n := by
    intro n
    constructor
    · intro hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      have hlt : n % O.negation_equiv < O.negation_equiv := Nat.mod_lt _ hmem.1
      have ratio_le_sum_cross : O.v ((n % O.negation_equiv : ℕ) : dual_algebraic_closure_Q) < 1 := by
        have hsub : ((n % O.negation_equiv : ℕ) : dual_algebraic_closure_Q) = n - O.negation_equiv * (n / O.negation_equiv : ℕ) := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast Nat.mod_add_div n O.negation_equiv
        rw [hsub]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hmem.2
      exact (not_le.2 hlt) (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, ratio_le_sum_cross⟩)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle k)) hmem.2
  refine ⟨Nat.prime_iff.2 ⟨hmem.1.ne', ?_, ?_⟩, hdvd⟩
  · rw [Nat.isUnit_iff]
    intro h1
    have h2 := hmem.2
    rw [h1, Nat.cast_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro a b hab
    rw [← hdvd, Nat.cast_mul, map_mul] at hab
    rw [← hdvd, ← hdvd]
    by_contra hc
    push Not at hc
    rw [le_antisymm (hle a) hc.1, le_antisymm (hle b) hc.2, one_mul] at hab
    exact lt_irrefl _ hab
instance : Nonempty proper_valuation_subring := by
  let K : number_field_data := number_field_data.gen fun _ : Unit => (0 : dual_algebraic_closure_Q)
  obtain ⟨ρ, hρ, -⟩ := exists_map_embedding K
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K.F)
  obtain ⟨O, -⟩ := hρ (FinitePlace.mk ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩)
  exact ⟨O⟩
theorem norm_le_one_clears_denominator (c : dual_algebraic_closure_Q) : ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring dual_algebraic_closure_Q, (N : dual_algebraic_closure_Q) * c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun O => ?_⟩
  have habs : IsIntegral ℤ (|y| • c) := by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hint
    · simpa [neg_smul] using hint.neg
  have hN : IsIntegral ℤ ((y.natAbs : dual_algebraic_closure_Q) * c) := by
    rwa [zsmul_eq_mul, ← Int.natCast_natAbs, Int.cast_natCast] at habs
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hN.tower_top (A := O))
  rw [← hx]
  exact x.2

def number_field_data.wt (K : number_field_data) (W : Finset (FinitePlace K.F)) : ℝ := (∑ w ∈ W, mapped_generator w) / finrank ℚ K.F
def matrix_content (T : Set proper_valuation_subring) : ℝ≥0∞ :=
  ⨅ (K : number_field_data) (W : Finset (FinitePlace K.F)) (_ : ∀ O ∈ T, K.project_x O ∈ W), ENNReal.ofReal (K.wt W)
theorem number_field_data.finite_place_order_determines_place {F : Type} [Field F] [NumberField F] {w₁ w₂ : FinitePlace F}
    (h : ∀ x y : F, w₁ x ≤ w₁ y ↔ w₂ x ≤ w₂ y) : w₁ = w₂ := by
  have hlt : ∀ x : F, w₁ x < 1 ↔ w₂ x < 1 := fun x => by
    have := h 1 x
    rw [map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have hmem : ∀ (w : FinitePlace F) (r : 𝓞 F), r ∈ w.maximalIdeal.asIdeal ↔ w (algebraMap (𝓞 F) F r) < 1 :=
    fun w r => by
      rw [← FinitePlace.norm_lt_one_iff_mem (K := F) w.maximalIdeal r, FinitePlace.norm_embedding_eq]
  rw [← FinitePlace.maximalIdeal_inj]
  ext r
  rw [hmem, hmem, hlt]

theorem number_field_data.weight_preserved_under_field_extension {K K' : number_field_data} (h : K.F ≤ K'.F) (W : Finset (FinitePlace K.F)) :
    ∃ W' : Finset (FinitePlace K'.F), (∀ O, K'.project_x O ∈ W' ↔ K.project_x O ∈ W) ∧ K'.wt W' = K.wt W := by
  classical
  let _ : Algebra K.F K'.F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hcoe : ∀ x : K.F, ((algebraMap K.F K'.F x : K'.F) : dual_algebraic_closure_Q) = x := fun _ => rfl
  obtain ⟨ρ, m, hm, hs⟩ := finite_place_decomposition (F := K.F) (F' := K'.F)
  choose s hs1 pfaffian_as_determinant_of_submatrix using hs
  have hρ : ∀ O : proper_valuation_subring, ρ (K'.project_x O) = K.project_x O := fun O => by
    apply number_field_data.finite_place_order_determines_place
    intro x y
    rw [number_field_data.finite_place_map_le_iff_valuation_le, ← hcoe x, ← hcoe y, ← number_field_data.finite_place_map_le_iff_valuation_le, (hm _).2, (hm _).2]
    exact (pow_le_pow_iff_left₀ (apply_nonneg (ρ (K'.project_x O)) x) (apply_nonneg (ρ (K'.project_x O)) y)
      (hm _).1.ne').symm
  have h_log_height_9 : ∀ w', mapped_generator w' = m w' * mapped_generator (ρ w') := fun w' => by
    have hn : ∀ n : ℕ, w' (n : K'.F) = ρ w' (n : K.F) ^ m w' := fun n => by
      rw [← map_natCast (algebraMap K.F K'.F) n, (hm w').2]
    have hch : finite_place_conductor w' = finite_place_conductor (ρ w') := by
      unfold finite_place_conductor
      congr 1
      exact Set.ext fun n => and_congr_right fun _ => by
        rw [hn, pow_lt_one_iff_of_nonneg (apply_nonneg _ _) (hm w').1.ne']
    unfold mapped_generator
    rw [hch, hn, Real.log_pow]
    ring
  refine ⟨W.biUnion s, fun O => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, hs1]
    rw [hρ]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  · have hdisj : (W : Set (FinitePlace K.F)).PairwiseDisjoint s := fun w _ w₂ _ kernel_nonzero =>
      Finset.disjoint_left.2 fun w' h1 h2 => kernel_nonzero (((hs1 w w').1 h1).symm.trans ((hs1 w₂ w').1 h2))
    have hsum : ∑ w' ∈ W.biUnion s, mapped_generator w' = finrank K.F K'.F * ∑ w ∈ W, mapped_generator w := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← pfaffian_as_determinant_of_submatrix w, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [h_log_height_9, (hs1 w w').1 hw']
    have h_fiber_product : finrank ℚ K.F * finrank K.F K'.F = finrank ℚ K'.F := Module.finrank_mul_finrank ℚ K.F K'.F
    have hpos : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_diag_im_lower_bound : (0 : ℝ) < finrank K.F K'.F := by exact_mod_cast Module.finrank_pos
    unfold number_field_data.wt
    rw [hsum, ← h_fiber_product, Nat.cast_mul]
    field_simp
theorem measure_of_finite_places_set (K : number_field_data) (W : Finset (FinitePlace K.F)) : matrix_content {O | K.project_x O ∈ W} = ENNReal.ofReal (K.wt W) := by
  apply le_antisymm
  · exact iInf₂_le_of_le K W (iInf_le_of_le (fun O hO => hO) le_rfl)
  · refine le_iInf fun K' => le_iInf fun W' => le_iInf fun hW' => ?_
    obtain ⟨U, hU, h_u_first⟩ := number_field_data.weight_preserved_under_field_extension (K' := K.sup_2 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
    obtain ⟨U', hU', weight_preserved⟩ := number_field_data.weight_preserved_under_field_extension (K' := K.sup_2 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
    rw [← h_u_first, ← weight_preserved]
    apply ENNReal.ofReal_le_ofReal
    have hsub : U ⊆ U' := by
      intro w hw
      obtain ⟨O, rfl⟩ := (K.sup_2 K').finite_place_map_surjective w
      exact (hU' O).2 (hW' O ((hU O).1 hw))
    unfold number_field_data.wt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (log_value_bounds w).2.2.le
theorem measure_mono_reduction_valuation_roth {T T' : Set proper_valuation_subring} (h : T ⊆ T') : matrix_content T ≤ matrix_content T' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hW => ⟨fun O hO => hW O (h hO), le_rfl⟩
theorem weight_union_subadditive (K : number_field_data) [DecidableEq (FinitePlace K.F)]
    (W₁ W₂ : Finset (FinitePlace K.F)) : K.wt (W₁ ∪ W₂) ≤ K.wt W₁ + K.wt W₂ := by
  unfold number_field_data.wt
  rw [← add_div]
  gcongr
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => (log_value_bounds w).2.2.le)

theorem measure_union_subadditive (T T' : Set proper_valuation_subring) : matrix_content (T ∪ T') ≤ matrix_content T + matrix_content T' := by
  classical
  simp only [matrix_content]
  refine ENNReal.le_iInf_add_iInf fun K K' => ENNReal.le_iInf_add_iInf fun W W' =>
    ENNReal.le_iInf_add_iInf fun hW hW' => ?_
  obtain ⟨W₁, hW₁, e₁⟩ := number_field_data.weight_preserved_under_field_extension (K' := K.sup_2 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
  obtain ⟨W₂, hW₂, e₂⟩ := number_field_data.weight_preserved_under_field_extension (K' := K.sup_2 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
  have hcover : ∀ O ∈ T ∪ T', (K.sup_2 K').project_x O ∈ W₁ ∪ W₂ := by
    rintro O (hO | hO)
    · exact Finset.mem_union_left _ ((hW₁ O).2 (hW O hO))
    · exact Finset.mem_union_right _ ((hW₂ O).2 (hW' O hO))
  refine le_trans (iInf_le_of_le (K.sup_2 K') (iInf_le_of_le (W₁ ∪ W₂) (iInf_le _ hcover))) ?_
  rw [← e₁, ← e₂]
  exact (ENNReal.ofReal_le_ofReal (weight_union_subadditive _ W₁ W₂)).trans ENNReal.ofReal_add_le
theorem measure_empty_2 : matrix_content ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (number_field_data.gen (Fin.elim0 : Fin 0 → dual_algebraic_closure_Q))).trans ?_
  refine (iInf_le _ ∅).trans ?_
  refine (iInf_le _ (fun O h => h.elim)).trans ?_
  simp [number_field_data.wt]
theorem measure_nonunit_set_finite {N : ℕ} (h : 0 < N) : matrix_content {O | O.v (N : dual_algebraic_closure_Q) ≠ 1} ≠ ⊤ := by
  let K : number_field_data := number_field_data.gen (fun _ : Fin 0 => (0 : dual_algebraic_closure_Q))
  have hN : (N : K.F) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace K.F => w (N : K.F)).Finite :=
    FinitePlace.hasFiniteMulSupport hN
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K.wt hfin.toFinset)) ?_
  refine iInf_le_of_le K (iInf_le_of_le hfin.toFinset (iInf_le_of_le ?_ le_rfl))
  intro O hO
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have h_weight_cond_3 : O.v ((N : K.F) : dual_algebraic_closure_Q) < 1 := by
    have hle : O.v (N : dual_algebraic_closure_Q) ≤ 1 := O.1.valuation_le_one_iff _ |>.mpr (natCast_mem O.1 N)
    simpa using lt_of_le_of_ne hle hO
  have hlt : ¬ K.project_x O 1 ≤ K.project_x O (N : K.F) := by
    rw [K.finite_place_map_le_iff_valuation_le]
    simpa using h_weight_cond_3
  rw [map_one] at hlt
  exact (ne_of_lt (lt_of_not_ge hlt))

def proper_valuation_subring.good_data_structure_galois_lattice_torsion (O : proper_valuation_subring) : Subfield dual_algebraic_closure_Q := (existence_of_special_subfield O.1 O.negation_equiv O.valuation_subring_prime_char.1 ((O.valuation_subring_prime_char.2 _).2 dvd_rfl)).choose
theorem proper_valuation_subring.integral_closure_subfield_spec (O : proper_valuation_subring) : (∀ a ∈ O.good_data_structure_galois_lattice_torsion, O.v a < 1 → O.v a ≤ O.v (O.negation_equiv : dual_algebraic_closure_Q)) ∧
    ∀ (χ : Polynomial dual_algebraic_closure_Q) a, χ.Monic → (∀ i, χ.coeff i ∈ O.good_data_structure_galois_lattice_torsion ∧ χ.coeff i ∈ O.1) → χ.eval a = 0 →
      O.v (χ.derivative.eval a) = 1 → a ∈ O.good_data_structure_galois_lattice_torsion :=
  (existence_of_special_subfield O.1 O.negation_equiv O.valuation_subring_prime_char.1 ((O.valuation_subring_prime_char.2 _).2 dvd_rfl)).choose_spec
theorem valuation_subring_mul_divisibility {O : ValuationSubring dual_algebraic_closure_Q} {M N : ℕ} {c : dual_algebraic_closure_Q}
    (hM : (M : dual_algebraic_closure_Q) * c ∈ O) (h : M ∣ N) : (N : dual_algebraic_closure_Q) * c ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (M : dual_algebraic_closure_Q), mul_assoc]
  exact mul_mem (natCast_mem O k) hM

theorem valuation_subring_unit_cancellation {O : ValuationSubring dual_algebraic_closure_Q} {N : ℕ} {c : dual_algebraic_closure_Q}
    (hc : (N : dual_algebraic_closure_Q) * c ∈ O) (hN : O.valuation (N : dual_algebraic_closure_Q) = 1) : c ∈ O := by
  rw [← O.valuation_le_one_iff] at hc ⊢
  rwa [map_mul, hN, one_mul] at hc

theorem uniform_denominator_exists_reduction_valuation_roth {ι : Type} (s : Finset ι) (c : ι → dual_algebraic_closure_Q) :
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring dual_algebraic_closure_Q), ∀ i ∈ s, (N : dual_algebraic_closure_Q) * c i ∈ O := by
  choose f rational_in_zmultiples_implies_zero hf using norm_le_one_clears_denominator
  exact ⟨∏ i ∈ s, f (c i), Finset.prod_pos fun i _ => rational_in_zmultiples_implies_zero _, fun O i hi =>
    valuation_subring_mul_divisibility (hf (c i) O) (Finset.dvd_prod_of_mem (fun i => f (c i)) hi)⟩

theorem integral_closure_denominator_exists (a : dual_algebraic_closure_Q) : ∃ N : ℕ, 0 < N ∧ ∀ O : proper_valuation_subring, O.v (N : dual_algebraic_closure_Q) = 1 → a ∈ O.good_data_structure_galois_lattice_torsion := by
  have hint : IsIntegral ℚ a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set χ : Polynomial dual_algebraic_closure_Q := (minpoly ℚ a).map (algebraMap ℚ dual_algebraic_closure_Q) with hχ
  set d : dual_algebraic_closure_Q := χ.derivative.eval a with hd
  have moller_character_formula : d ≠ 0 := by
    rw [hd, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  obtain ⟨N₁, hN₁, h₁⟩ := uniform_denominator_exists_reduction_valuation_roth χ.support χ.coeff
  obtain ⟨N₂, hN₂, h₂⟩ := norm_le_one_clears_denominator d
  obtain ⟨N₃, hN₃, h₃⟩ := norm_le_one_clears_denominator d⁻¹
  refine ⟨N₁ * N₂ * N₃, by positivity, fun O hO => ?_⟩
  have hc : ∀ i, χ.coeff i ∈ O.1 := by
    intro i
    by_cases hi : i ∈ χ.support
    · exact valuation_subring_unit_cancellation (valuation_subring_mul_divisibility (h₁ O.1 i hi)
        (dvd_mul_of_dvd_left (dvd_mul_right N₁ N₂) N₃)) hO
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact O.1.zero_mem
  have h_derivation_vanishes_2 : d ∈ O.1 := valuation_subring_unit_cancellation
    (valuation_subring_mul_divisibility (h₂ O.1) (dvd_mul_of_dvd_left (dvd_mul_left N₂ N₁) N₃)) hO
  have h_inv_in_subring_2 : d⁻¹ ∈ O.1 := valuation_subring_unit_cancellation
    (valuation_subring_mul_divisibility (h₃ O.1) (dvd_mul_left N₃ _)) hO
  have ratio_le_sum_cross : O.v d = 1 := by
    apply le_antisymm ((O.1.valuation_le_one_iff d).2 h_derivation_vanishes_2)
    calc _ = O.v d * O.v d⁻¹ := by rw [← map_mul, mul_inv_cancel₀ moller_character_formula, map_one]
      _ ≤ O.v d * 1 := by gcongr; exact (O.1.valuation_le_one_iff _).2 h_inv_in_subring_2
      _ = O.v d := mul_one _
  refine O.integral_closure_subfield_spec.2 χ a ((minpoly.monic hint).map _) (fun i => ⟨?_, hc i⟩) ?_ ratio_le_sum_cross
  · rw [hχ, Polynomial.coeff_map, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  · rw [hχ, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ a

def conductor_measure (a : dual_algebraic_closure_Q) : ℝ := (matrix_content {O | a ∉ O.good_data_structure_galois_lattice_torsion}).toReal
theorem nonintegral_set_measure_finite (a : dual_algebraic_closure_Q) : matrix_content {O | a ∉ O.good_data_structure_galois_lattice_torsion} ≠ ⊤ := by
  obtain ⟨N, hN, hU⟩ := integral_closure_denominator_exists a
  refine ne_top_of_le_ne_top (measure_nonunit_set_finite hN) (measure_mono_reduction_valuation_roth ?_)
  intro O hO h1
  exact hO (hU O h1)

theorem conductor_measure_ennreal_eq (a : dual_algebraic_closure_Q) : ENNReal.ofReal (conductor_measure a) = matrix_content {O | a ∉ O.good_data_structure_galois_lattice_torsion} :=
  ENNReal.ofReal_toReal (nonintegral_set_measure_finite a)
theorem measure_biUnion_le_sum {ι : Type} (s : Finset ι) (T : ι → Set proper_valuation_subring) :
    matrix_content (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, matrix_content (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measure_empty_2]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measure_union_subadditive _ _).trans (add_le_add le_rfl ih)

theorem measure_of_nonopen_set_bound {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) :
    matrix_content {O | ∃ i, x i ∉ O.good_data_structure_galois_lattice_torsion} ≤ ENNReal.ofReal (∑ i, conductor_measure (x i)) := by
  have h_set_eq_singleton : {O : proper_valuation_subring | ∃ i, x i ∉ O.good_data_structure_galois_lattice_torsion} = ⋃ i ∈ (Finset.univ : Finset ι), {O : proper_valuation_subring | x i ∉ O.good_data_structure_galois_lattice_torsion} := by
    ext O
    simp
  calc matrix_content {O | ∃ i, x i ∉ O.good_data_structure_galois_lattice_torsion}
      ≤ ∑ i, matrix_content {O | x i ∉ O.good_data_structure_galois_lattice_torsion} := h_set_eq_singleton ▸ measure_biUnion_le_sum _ _
    _ = ∑ i, ENNReal.ofReal (conductor_measure (x i)) := by simp only [conductor_measure_ennreal_eq]
    _ = ENNReal.ofReal (∑ i, conductor_measure (x i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
theorem height_subfield_membership_bound {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) {a : dual_algebraic_closure_Q} (h : ∀ E : Subfield dual_algebraic_closure_Q, (∀ i, x i ∈ E) → a ∈ E) :
    conductor_measure a ≤ ∑ i, conductor_measure (x i) := by
  have hsub : {O : proper_valuation_subring | a ∉ O.good_data_structure_galois_lattice_torsion} ⊆ {O : proper_valuation_subring | ∃ i, x i ∉ O.good_data_structure_galois_lattice_torsion} := by
    intro O hO
    by_contra kernel_nonzero
    exact hO (h O.good_data_structure_galois_lattice_torsion fun i => by
      by_contra hi
      exact kernel_nonzero ⟨i, hi⟩)
  have hle : ENNReal.ofReal (conductor_measure a) ≤ ENNReal.ofReal (∑ i, conductor_measure (x i)) := by
    rw [conductor_measure_ennreal_eq]
    exact (measure_mono_reduction_valuation_roth hsub).trans (measure_of_nonopen_set_bound x)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).1 hle
theorem height_bounded_on_finite_ext (K : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ K] : ∃ C, ∀ a ∈ K, conductor_measure a ≤ C := by
  let b := Module.finBasis ℚ K
  refine ⟨∑ i, conductor_measure (b i : dual_algebraic_closure_Q), fun a ha => height_subfield_membership_bound (fun i => (b i : dual_algebraic_closure_Q)) fun E hE => ?_⟩
  have key : a = ∑ i, ((b.repr ⟨a, ha⟩ i : ℚ) : dual_algebraic_closure_Q) * (b i : dual_algebraic_closure_Q) := by
    have h := congrArg (fun y : K => (y : dual_algebraic_closure_Q)) (b.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [key]
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hE i)
theorem discriminant_bound_via_generator {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) : Real.log |(discr (number_field_data.gen x).F : ℝ)| ≤
    (finrank ℚ (number_field_data.gen x).F : ℝ) ^ 3 * ∑ i, conductor_measure (x i) := by
  classical
  have hx : ∀ (E : Subfield dual_algebraic_closure_Q), (∀ i, x i ∈ E) → ∀ a ∈ (number_field_data.gen x).F, a ∈ E := fun E h a ha =>
    (IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by simp)).2 (Set.range_subset_iff.2 h) ha
  generalize number_field_data.gen x = K at hx ⊢
  have norm_quotient_bound := Int.natAbs_ne_zero.2 (discr_ne_zero K.F)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (discr K.F).natAbs.primeFactors := ⟨_, rfl⟩
  have sp : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hs ▸ h)
  have m0 := Finset.prod_pos fun p h => (sp p h).pos
  have h1 := Int.natAbs_dvd_natAbs.2 (malle_conjecture_number_field_counting.forward_invariant_set_structure.main_theorem_26 K.F _ m0 fun p hp h => Finset.dvd_prod_of_mem _
    (hs ▸ Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, norm_quotient_bound⟩))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero norm_quotient_bound)) (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos m0 _) h1))
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p h => Nat.cast_ne_zero.2 (sp p h).ne_zero, ← Finset.sum_coe_sort] at h2
  choose w y e1 e2 phi_preserves_sum_condition using fun p : s => ramified_prime_exists_small_element (F := K.F) (sp p p.2)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors (hs ▸ p.2)))
  have h3 := (measure_of_finite_places_set K (Finset.univ.image w)).ge.trans ((measure_mono_reduction_valuation_roth fun O hO => by_contra fun e => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hO
    have a1 : O.v (y p) < 1 := not_le.1 fun l => (e2 p).not_ge (by
      simpa [hp] using (K.finite_place_map_le_iff_valuation_le O 1 (y p)).2 (by simpa using l))
    have a2 := O.integral_closure_subfield_spec.1 _ (hx _ (fun i => not_not.1 fun h => e ⟨i, h⟩) _ (y p).2) a1
    rw [← K.finite_place_map_underlying_prime_eq O, ← hp, e1] at a2
    exact (phi_preserves_sum_condition p).not_ge (hp ▸ (K.finite_place_map_le_iff_valuation_le O (y p) (p : ℕ)).2 (by simpa using a2))).trans (measure_of_nonopen_set_bound x))
  replace h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).1 h3
  rw [number_field_data.wt, div_le_iff₀ d0,
    Finset.sum_image fun p _ q _ e => Subtype.ext (by rw [← e1 p, ← e1 q, e])] at h3
  have h4 : ∑ p : s, Real.log (p : ℕ) ≤ ∑ p, mapped_generator (w p) := Finset.sum_le_sum fun p _ =>
    (by rw [← e1 p]; exact (log_value_bounds (w p)).2.1.trans (log_value_bounds (w p)).1)
  refine h2.trans ((mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [conductor_measure]; push_cast; ring


end
end reduction_valuation_roth
