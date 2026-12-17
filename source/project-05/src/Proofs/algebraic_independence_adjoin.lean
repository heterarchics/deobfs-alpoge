module
public import Proofs.algebraic_independence_bounding_2
public import Proofs.eval_ratio_localization
public import Proofs.derivation_transcendence_basis_4

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Filter

private theorem eventually_property_holds_for_polynomials {σ : Type} (H : MvPolynomial σ ℤ) :
    ∀ᶠ g in atTop, bounded_height_number_field_structure g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

private theorem finite_set_of_polynomials_with_property (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | bounded_height_number_field_structure e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_nat_degree_bound : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_structure e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_structure e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_apply_4 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound H' h_apply_4 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem element_is_ratio_of_polynomials {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have coefficients_realizable_as_mvpolynomials : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w :=
    fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := coefficients_realizable_as_mvpolynomials r hr
  obtain ⟨b, rfl⟩ := coefficients_realizable_as_mvpolynomials s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

private theorem clearing_denominator_finite_family {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {N : ℕ} (f : Fin N → K) :
    ∃ (b : MvPolynomial ι ℤ) (p : Fin N → MvPolynomial ι ℤ), aeval x b ≠ 0 ∧
      ∀ i, aeval x b * f i = aeval x (p i) := by
  classical
  choose a b hb hab using fun i => element_is_ratio_of_polynomials hx (f i)
  refine ⟨∏ i, b i, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
    ring

private theorem derivation_vanishes_on_algebraic_algebraic_independence_derivations_2 {K ι : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {z : ι → K} (hz : ∀ i, D (z i) = 0) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : D y = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range z)
  have hL : ∀ c : L, D (c : K) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial L,
      D (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hL c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply]
      ring
  have h := key (minpoly L y)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L y))

private theorem algebraic_element_satisfies_polynomial {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra kernel_nonzero
  have morphism_evaluation_at_points : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => kernel_nonzero ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (morphism_evaluation_at_points.extendScalars ℚ)).2 hy

private theorem adjoin_eq_top_implies_algebraic {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hx ▸ IntermediateField.mem_top (x := y))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => hs0 ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hs0]

private theorem exists_algebraically_independent_reindexing (P : Pair) :
    ∃ T : Fin P.n → Fin (P.M + 1), AlgebraicIndependent ℚ (P.x ∘ T) ∧
      ∀ y : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) y := by
  classical
  have := adjoin_eq_top_implies_algebraic P.adjoin_eq_top_4
  obtain ⟨t, height_one_spectrum_of_maximal, hT⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range P.x)
  have : Finite t := ((Set.finite_range P.x).subset height_one_spectrum_of_maximal).to_subtype
  have := Fintype.ofFinite t
  have hcard : Nat.card t = P.n := by
    refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · let emb : Fin (P.n + 1) → t := fun i => (Finite.equivFin t).symm (Fin.castLE h i)
      have h_next_component : Function.Injective emb := fun i j hij =>
        Fin.castLE_injective h ((Finite.equivFin t).symm.injective hij)
      exact homogeneous_aeval_and_localization.derivations_bound_algebraic_independence P.shift_deriv _ (hT.1.comp emb h_next_component)
    · let ev : Derivation ℚ P.K P.K →ₗ[P.K] t → P.K :=
        { toFun := fun D u => D u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro D hD
        ext y
        exact derivation_vanishes_on_algebraic_algebraic_independence_derivations_2 D (fun u => congrFun hD u)
          (hT.isAlgebraic_field.isAlgebraic y)
      have := Module.Finite.of_basis P.shift_deriv
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_eq_card_basis P.shift_deriv, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card] at this
  choose idx hidx using fun u : t => height_one_spectrum_of_maximal u.2
  let e := (Finite.equivFinOfCardEq hcard).symm
  have h_prod_ne_zero_2 : P.x ∘ (idx ∘ e) = Subtype.val ∘ e := funext fun i => hidx (e i)
  refine ⟨idx ∘ e, ?_, fun y => ?_⟩
  · rw [h_prod_ne_zero_2]
    exact hT.1.comp e e.injective
  · rw [h_prod_ne_zero_2, e.surjective.range_comp]
    exact hT.isAlgebraic.isAlgebraic y

theorem edge_property_implies_height_and_growth_bound : edge_property_implies_growth_bound := by
  intro e card_le_pow_self hV P m k N f hf ε hε
  classical
  obtain ⟨T, hind, halg⟩ := exists_algebraically_independent_reindexing P
  let 𝒞 := (chart_data_matrix_quadratic_forms.decomposition_exists_under_growth_condition P m k N f hf).some
  obtain ⟨b, p, hb, hp⟩ := clearing_denominator_finite_family P.adjoin_eq_top_4 f
  have hquot : ∀ w : P.K, ∀ᶠ g in atTop, bounded_rational_expression g P.x w := fun w => by
    obtain ⟨a, a', ha', ha⟩ := element_is_ratio_of_polynomials P.adjoin_eq_top_4 w
    exact ((eventually_property_holds_for_polynomials a).and (eventually_property_holds_for_polynomials a')).mono
      fun g h => ⟨a, a', h.1, h.2, ha', ha⟩
  have hrel : ∀ l, ∀ᶠ g in atTop, bounded_dependence_with_constant g (P.x ∘ T) (P.x l) := fun l => by
    obtain ⟨H, h_alg_indep_apply, hH⟩ := algebraic_element_satisfies_polynomial (halg (P.x l))
    exact (eventually_property_holds_for_polynomials H).mono fun g h => ⟨H, h_alg_indep_apply, h, hH⟩
  have hε' : ∀ᶠ g : ℕ in atTop, 1 / (g + 1 : ℝ) ≤ ε :=
    (eventually_ge_atTop ⌈ε⁻¹⌉₊).mono fun g hg => by
      rw [one_div]
      refine inv_le_of_inv_le₀ hε ?_
      have : (⌈ε⁻¹⌉₊ : ℝ) ≤ g := by exact_mod_cast hg
      linarith [Nat.le_ceil ε⁻¹]
  obtain ⟨g, ⟨⟨hM, hrel, h_deg_le_2⟩, hC, hsr, hc, hu⟩, hpg, h_coeff_eq_7⟩ : ∃ g, ((P.M + P.r ≤ g ∧
      (∀ l, bounded_dependence_with_constant g (P.x ∘ T) (P.x l)) ∧ ∀ j, bounded_height_number_field_structure g (P.g j)) ∧
      (m + k + N + 𝒞.finsupp_from_box + 𝒞.pseudo_rank_sum + 𝒞.den ≤ g ∧
        (∀ t, bounded_height_number_field_structure g (𝒞.s t) ∧ bounded_height_number_field_structure g (𝒞.r t)) ∧ (∀ t i a, bounded_height_number_field_structure g (𝒞.c t i a)) ∧
        ∀ t a l i, bounded_rational_expression g P.x (𝒞.u t a l i))) ∧
      (∀ i, bounded_height_number_field_structure g (p i)) ∧ 1 / (g + 1 : ℝ) ≤ ε :=
    ((((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => eventually_property_holds_for_polynomials (P.g j)))).and ((eventually_ge_atTop _).and
      ((eventually_all.2 fun t => (eventually_property_holds_for_polynomials _).and (eventually_property_holds_for_polynomials _)).and
      ((eventually_all.2 fun t => eventually_all.2 fun i => eventually_all.2 fun a =>
        eventually_property_holds_for_polynomials _).and
      (eventually_all.2 fun t => eventually_all.2 fun a => eventually_all.2 fun l =>
        eventually_all.2 fun i => hquot _))))).and
      ((eventually_all.2 fun i => eventually_property_holds_for_polynomials (p i)).and hε')).exists
  have hS := finite_set_of_polynomials_with_property (Fin P.n) (e g)
  let gen : Set P.K := Set.range P.x ∪ Set.range f ∪
    insert (aeval P.x b)⁻¹ ((fun H => (aeval P.x (rename T H))⁻¹) '' {H | bounded_height_number_field_structure (e g) H})
  have hgen : gen.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union ((hS.image _).insert _)
  let U : P.FinitelyGeneratedSubalgebra f := ⟨Algebra.adjoin ℚ gen, ⟨hgen.toFinset, by rw [hgen.coe_toFinset]⟩,
    fun i => Algebra.subset_adjoin (by simp [gen]), fun i => Algebra.subset_adjoin (by simp [gen])⟩
  refine ⟨U, fun d => ⟨card_le_pow_self g d, fun F _ _ hd φ => ?_⟩⟩
  subst hd
  let z : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.x_map_in_span_singleton i⟩
  let y : Fin (P.M + 1) → F := fun i => φ (z i)
  have complex_sign_to_zmod2 : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, ((aeval z Q : U.A) : P.K) = aeval P.x Q :=
    fun Q => comp_aeval_apply (f := z) (U.A.val.restrictScalars ℤ) Q
  have hφ : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, φ (aeval z Q) = aeval y Q :=
    fun Q => comp_aeval_apply (f := z) (φ.restrictScalars ℤ) Q
  have hunit : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, (aeval P.x Q)⁻¹ ∈ U.A →
      aeval P.x Q ≠ 0 → aeval y Q ≠ 0 := fun Q hmem kernel_nonzero h => by
    have h1 : (⟨_, hmem⟩ : U.A) * aeval z Q = 1 :=
      Subtype.ext (by simp [complex_sign_to_zmod2, inv_mul_cancel₀ kernel_nonzero])
    have h2 := congrArg φ h1
    rw [map_mul, hφ, h, mul_zero, map_one] at h2
    exact zero_ne_one h2
  have hspec : structure_equivalence_under_substitution P.x y := fun Q hQ => by
    rw [← hφ, show aeval z Q = 0 from Subtype.ext (by rw [complex_sign_to_zmod2, hQ]; rfl), map_zero]
  rcases hV g P T m k N f 𝒞 p (aeval P.x b) ⟨hM, hind, hrel, h_deg_le_2⟩ ⟨hC, hsr, hc, hu⟩ hpg hp F y
    hspec with ⟨H, h_alg_indep_apply, h_prod_nonneg, hH⟩ | hineq
  · refine absurd (by rwa [aeval_rename]) (hunit (rename T H) (Algebra.subset_adjoin ?_) ?_)
    · exact Or.inr (Or.inr ⟨H, h_prod_nonneg, rfl⟩)
    · rw [aeval_rename]
      have morphism_evaluation_at_points := hind.restrictScalars (algebraMap ℤ ℚ).injective_int
      exact fun h => h_alg_indep_apply (morphism_evaluation_at_points.eq_zero_of_aeval_eq_zero H h)
  · have hb' : aeval y b ≠ 0 := hunit b (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) hb
    have h_sum_elim_eq_2 : (fun i => aeval y (p i)) = aeval y b • fun i => φ ⟨f i, U.curve_coeff_in_ring i⟩ :=
      funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hφ, ← hφ, ← map_mul]
        congr 1
        exact Subtype.ext (by rw [complex_sign_to_zmod2, MulMemClass.coe_mul, complex_sign_to_zmod2, hp])
    rw [h_sum_elim_eq_2, logHeight_smul_eq_logHeight _ hb'] at hineq
    have h0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    refine hineq.trans ?_
    gcongr

end bounded_height_framework.V.algebraic_independence_bounding
