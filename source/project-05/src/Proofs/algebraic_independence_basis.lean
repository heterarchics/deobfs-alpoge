module
public import Proofs.valuation_dominance_properties
public import Proofs.height_bound_conjecture
public import Proofs.log_height_decomposition
public import Proofs.derivation_transcendence_basis_4
public import Proofs.wronskian_transcendence_independence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.def_main_prop_2
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Filter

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

private theorem dual_basis_for_derivations (h_matrix_identity_2 : dual_exists) (group_morphism_eq_of_hom_eq : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (derivation_logarithmic_matrix.wronskian_transcendence_independence.transcendence_basis_bot_iff t).2 ht
  obtain ⟨D, -, hD⟩ := h_matrix_identity_2 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [derivation_logarithmic_matrix.wronskian_transcendence_independence.sum_derivation_apply, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine group_morphism_eq_of_hom_eq K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem jacobian_determinant_relation_algebraic_independence_derivations_2 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.determinant_ratio u = { P with shift_deriv := b }.determinant_ratio u * (b.toMatrix P.shift_deriv).det := by
  rw [Pair.determinant_ratio, Pair.determinant_ratio, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.shift_deriv j]
  rw [derivation_logarithmic_matrix.wronskian_transcendence_independence.sum_derivation_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma valuation_commutes_with_aeval_algebraic_independence_derivations_2 {ι K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_spec_map_eq : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_spec_map_eq P : K) = aeval w P := comp_aeval_apply h_spec_map_eq z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_spec_map_eq P) = aeval (fun l ↦ z.φ (h_spec_map_eq l)) P :=
    comp_aeval_apply h_spec_map_eq z.φ.toIntAlgHom P
  have boolean_component_weight : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [pointed_stalk_hom.val]
  refine ⟨h1 ▸ (aeval h_spec_map_eq P).2, ?_⟩
  rw [← h1, boolean_component_weight, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (boolean_component_weight (h_spec_map_eq l)).symm)

private lemma valuation_preserves_multiplication_algebraic_independence_derivations_2 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [pointed_stalk_hom.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valuation_preserves_one_algebraic_independence_derivations_2 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  simp only [pointed_stalk_hom.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma valuation_nonzero_on_invertible_pair {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← valuation_preserves_one_algebraic_independence_derivations_2 z, ← mul_inv_cancel₀ h0, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem main_result_algebraic_independence_derivations_2 (h_matrix_identity_2 : dual_exists) (group_morphism_eq_of_hom_eq : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {G : ℕ → ℕ}
    (hF : valuation_derivation_height_inequality G) : def_main_prop_2 := by
  classical
  intro d P B _ u hu left_kernel_of_one_minus_eps ε hε
  obtain ⟨T, hind, halg⟩ := exists_algebraically_independent_reindexing P
  obtain ⟨b, hb⟩ := dual_basis_for_derivations h_matrix_identity_2 group_morphism_eq_of_hom_eq (hind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨halg⟩)
  let P' : Pair := { P with shift_deriv := b }
  set c := (b.toMatrix P.shift_deriv).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.shift_deriv).ne_zero
  have height_sum_bound_3 : ∀ β, P.determinant_ratio (u β) = P'.determinant_ratio (u β) * c :=
    fun β => jacobian_determinant_relation_algebraic_independence_derivations_2 P b (u β)
  have hJ' : ∀ β, P'.determinant_ratio (u β) ≠ 0 := fun β h => left_kernel_of_one_minus_eps β (by rw [height_sum_bound_3 β, h, zero_mul])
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
  obtain ⟨g, ⟨hM, h_g_bound_3, h_deg_le_2⟩, hB, hu', h_coeff_eq_7⟩ : ∃ g, (P.M + P.r ≤ g ∧
      (∀ l, bounded_dependence_with_constant g (P.x ∘ T) (P.x l)) ∧ ∀ j, bounded_height_number_field_structure g (P.g j)) ∧ Fintype.card B ≤ g ∧
      (∀ β i, bounded_rational_expression g P.x (u β i)) ∧ 1 / (g + 1 : ℝ) ≤ ε :=
    (((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => eventually_property_holds_for_polynomials (P.g j)))).and ((eventually_ge_atTop _).and
      ((eventually_all.2 fun β => eventually_all.2 fun i => hquot _).and hε'))).exists
  obtain ⟨h_full_equiv, -, h_gen_iterate⟩ := hF g P' T B u ⟨hM, hind, h_g_bound_3, h_deg_le_2⟩ (fun i j => hb i j) hB hu' hJ'
  have hS := finite_set_of_polynomials_with_property (Fin P.n) (G g)
  let gen : Set P.K := Set.range P.x ∪ {c, c⁻¹} ∪ Set.range (fun β => P'.determinant_ratio (u β)) ∪
    Set.range (fun β => (P.determinant_ratio (u β))⁻¹) ∪ Set.range (fun p : B × Fin P.n => u p.1 p.2) ∪
    Set.range (fun p : B × Fin P.n => (u p.1 p.2)⁻¹) ∪
    ((fun H => (aeval (P.x ∘ T) H)⁻¹) '' {H | bounded_height_number_field_structure (G g) H})
  have hgen : gen.Finite :=
    (((((((Set.finite_range _).union (Set.toFinite _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union (hS.image _))
  refine ⟨h_full_equiv ∪ hgen.toFinset, fun d' hd' => ⟨G (g + d) + d, fun F _ _ h_g_bound_4 z hz _ a b' => ?_⟩⟩
  obtain rfl : d' = d := hd'
  have hmem : ∀ y ∈ gen, y ∈ z.A := fun y hy => hz y (Finset.mem_union_right _ (hgen.mem_toFinset.2 hy))
  have hx : ∀ l, P.x l ∈ z.A := fun l => hmem _ (by simp [gen])
  have hermitian_matrix_eq : c ∈ z.A := hmem _ (by simp [gen])
  have decode_ne_c : c⁻¹ ∈ z.A := hmem _ (by simp [gen])
  have h_det_in_set : ∀ β, P'.determinant_ratio (u β) ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩)))))
  have comap_eq_p : ∀ β, P.determinant_ratio (u β) ∈ z.A := fun β => height_sum_bound_3 β ▸ mul_mem (h_det_in_set β) hermitian_matrix_eq
  have h_inv_rho_j_in_o : ∀ β, (P.determinant_ratio (u β))⁻¹ ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))
  have h_u_leq_abs_a : ∀ β i, u β i ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inl (Or.inr ⟨(β, i), rfl⟩)))
  have u_inv_in_o : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inr ⟨(β, i), rfl⟩))
  rcases h_gen_iterate F z fun f hf => hz f (Finset.mem_union_left _ hf) with ⟨H, h_alg_indep_apply, h_prod_nonneg, hH⟩ | hineq
  · exfalso
    obtain ⟨h_log_height_bound_6, boolean_component_weight⟩ := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z (P.x ∘ T) (fun i => hx (T i)) H
    have kernel_nonzero : aeval (P.x ∘ T) H ≠ 0 := fun h =>
      h_alg_indep_apply ((hind.restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h)
    exact valuation_nonzero_on_invertible_pair z h_log_height_bound_6 (hmem _ (Or.inr ⟨H, h_prod_nonneg, rfl⟩)) kernel_nonzero (boolean_component_weight.trans hH)
  set γ := z.val c
  have hγ : γ ≠ 0 := valuation_nonzero_on_invertible_pair z hermitian_matrix_eq decode_ne_c hc0
  have hj : ∀ β, γ⁻¹ * z.val (P.determinant_ratio (u β)) = z.val (P'.determinant_ratio (u β)) := fun β => by
    rw [height_sum_bound_3 β, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (h_det_in_set β) hermitian_matrix_eq, mul_comm, mul_assoc, mul_inv_cancel₀ hγ, mul_one]
  obtain ⟨a', b'', hle⟩ := bounded_height_framework.V.height_bound_algebraic_independence.height_comparison_inequality_instance F B B (Fin P.n) (Fin P.n) Empty
    (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i))
    (fun β => z.val (P'.determinant_ratio (u β))) (fun β i => z.val (u β i)) Empty.elim γ⁻¹ 1 (inv_ne_zero hγ)
    (fun β => valuation_nonzero_on_invertible_pair z (comap_eq_p β) (h_inv_rho_j_in_o β) (left_kernel_of_one_minus_eps β)) (fun β i => valuation_nonzero_on_invertible_pair z (h_u_leq_abs_a β i) (u_inv_in_o β i) (hu β i))
    (fun w μ hμ _ β => ⟨β, fun i' => ⟨i', rfl⟩, by
      rw [hj β, Nat.cast_one, one_mul]
      exact le_mul_of_one_le_left (w.nonneg _) hμ, fun _ => by
      rw [hj β]
      exact le_mul_of_one_le_left (w.nonneg _) hμ⟩) a b'
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_one, mul_one] at hle
  have h_height_inequality_2 := hineq a' b''
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this)
  have hH : 0 ≤ logHeight fun i => z.val (P.x i) := logHeight_nonneg _
  have log_height_nonneg : 1 / (g + 1 : ℝ) * logHeight (fun i => z.val (P.x i)) ≤ ε * logHeight fun i => z.val (P.x i) :=
    mul_le_mul_of_nonneg_right h_coeff_eq_7 hH
  subst h_g_bound_4
  show _ ≤ _ + (_ + _) * _
  nlinarith [hle, h_height_inequality_2, log_height_nonneg, hL, (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ _)]

end valuation_height_bounds_4.derivation_height_main.def_main_prop_2
