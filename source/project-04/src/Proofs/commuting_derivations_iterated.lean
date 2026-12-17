import Proofs.apply_derivations_along_list
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ : ℕ}

def pairwise_orthogonality (D : ι → Derivation k K K) : Prop := ∀ a b g, D a (D b g) = D b (D a g)
theorem commuting_derivations_permutation_invariance {D : ι → Derivation k K K} (h : pairwise_orthogonality D) {l l' : List ι} (p : l.Perm l') (g : K) :
    shift_deriv D l g = shift_deriv D l' g := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
    simp only [shift_deriv, List.foldr_cons] at ih ⊢
    rw [ih]
  | swap x y l =>
    simp only [shift_deriv, List.foldr_cons]
    exact h y x _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem iterated_derivation_nil_reduction_valuation_roth_2 (D : ι → Derivation k K K) (g : K) : shift_deriv D [] g = g := rfl

theorem iterated_derivation_cons_reduction_valuation_roth_2 (D : ι → Derivation k K K) (i : ι) (l : List ι) (g : K) :
    shift_deriv D (i :: l) g = D i (shift_deriv D l g) := rfl

theorem iterated_derivation_cons_reduction_valuation_roth_3 (D : ι → Derivation k K K) (l : List ι) (i : ι) (g : K) :
    shift_deriv D (l ++ [i]) g = shift_deriv D l (D i g) := by
  unfold shift_deriv
  rw [List.foldr_append]
  rfl

theorem iterated_derivation_add_reduction_valuation_roth_2 (D : ι → Derivation k K K) (l : List ι) (a b : K) :
    shift_deriv D l (a + b) = shift_deriv D l a + shift_deriv D l b := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [iterated_derivation_cons_reduction_valuation_roth_2, iterated_derivation_cons_reduction_valuation_roth_2, iterated_derivation_cons_reduction_valuation_roth_2, ih, map_add]

theorem iterated_derivation_zero_reduction_valuation_roth (D : ι → Derivation k K K) (l : List ι) : shift_deriv D l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [iterated_derivation_cons_reduction_valuation_roth_2, ih, map_zero]

theorem iterated_derivation_one_reduction_valuation_roth (D : ι → Derivation k K K) (l : List ι) :
    shift_deriv D l 1 = if l = [] then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [iterated_derivation_cons_reduction_valuation_roth_2, ih]
    by_cases hl : l = [] <;> simp [hl, Derivation.map_one_eq_zero]

theorem char_zero_of_algebra (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap k K).injective

theorem iterated_derivation_finsupp_single_add {D : ι → Derivation k K K} (h : pairwise_orthogonality D) (α : ι →₀ ℕ) (i : ι) (g : K) :
    shift_deriv D (α + Finsupp.single i 1).toMultiset.toList g = shift_deriv D α.toMultiset.toList (D i g) := by
  rw [← iterated_derivation_cons_reduction_valuation_roth_3]
  apply commuting_derivations_permutation_invariance h
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,
    Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, Multiset.coe_singleton]

theorem factorial_prod_ne_zero (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) ≠ 0 := by
  have := char_zero_of_algebra k K
  rw [Nat.cast_ne_zero, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _

theorem factorial_prod_single_succ [Fintype ι] (β : ι →₀ ℕ) (i : ι) :
    ((β + Finsupp.single i 1).prod fun _ n => n.factorial : ℕ) = (β i + 1) * (β.prod fun _ n => n.factorial) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ => rfl), Finsupp.prod_fintype _ _ (fun _ => rfl),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (β j).factorial) (Finset.mem_univ i),
    Finset.prod_congr rfl (fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)), add_zero])]
  simp [Nat.factorial_succ, mul_assoc]

theorem coeff_X_mul_2 (f : MvPowerSeries ι K) (i : ι) (α : ι →₀ ℕ) (hα : α i ≠ 0) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * f) = MvPowerSeries.coeff (α - Finsupp.single i 1) f := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul,
    if_pos (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hα)), one_mul]

theorem coeff_X_mul_T_derivation [Fintype ι] {D : ι → Derivation k K K} (h : pairwise_orthogonality D) (T : K → MvPowerSeries ι K)
    (hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      shift_deriv D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K)) (i : ι) (g : K) (α : ι →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * T (D i g)) = (α i : K) * MvPowerSeries.coeff α (T g) := by
  by_cases hα : α i = 0
  · have hle : ¬ Finsupp.single i 1 ≤ α := by rw [Finsupp.single_le_iff]; omega
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_neg hle, hα, Nat.cast_zero, zero_mul]
  · have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hα)
    obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single i 1 := ⟨α - Finsupp.single i 1, (tsub_add_cancel_of_le hle).symm⟩
    rw [coeff_X_mul_2 _ _ _ hα, add_tsub_cancel_right, hT, hT, iterated_derivation_finsupp_single_add h,
      factorial_prod_single_succ]
    have h1 := factorial_prod_ne_zero k K β
    have h2 : ((β i : K) + 1) ≠ 0 := by
      have := char_zero_of_algebra k K
      exact_mod_cast Nat.succ_ne_zero (β i)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    field_simp

theorem T_preserves_multiplication [Fintype ι] {D : ι → Derivation k K K} (h : pairwise_orthogonality D) (T : K → MvPowerSeries ι K)
    (hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      shift_deriv D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K))
    (h_coeff_additive : ∀ a b α, MvPowerSeries.coeff α (T (a + b)) = MvPowerSeries.coeff α (T a) + MvPowerSeries.coeff α (T b))
    (α : ι →₀ ℕ) : ∀ a b, MvPowerSeries.coeff α (T (a * b)) = MvPowerSeries.coeff α (T a * T b) := by
  classical
  have := char_zero_of_algebra k K
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  intro a b
  by_cases h0 : α = 0
  · subst h0
    rw [MvPowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, hT, hT, hT]
    simp [iterated_derivation_nil_reduction_valuation_roth_2]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hlt : α - Finsupp.single i 1 < α := by
      refine lt_of_le_of_ne tsub_le_self fun he => ?_
      have := congrArg (fun f => f i) he
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
      omega
    have hK : (α i : K) ≠ 0 := Nat.cast_ne_zero.mpr hi
    apply mul_left_cancel₀ hK
    rw [← coeff_X_mul_T_derivation h T hT, coeff_X_mul_2 _ _ _ hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      h_coeff_additive, ih _ hlt, ih _ hlt, ← coeff_X_mul_2 _ _ _ hi, ← coeff_X_mul_2 _ _ _ hi,
      show MvPowerSeries.X i * (T a * T (D i b)) = T a * (MvPowerSeries.X i * T (D i b)) by ring,
      show MvPowerSeries.X i * (T b * T (D i a)) = (MvPowerSeries.X i * T (D i a)) * T b by ring,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_X_mul_T_derivation h T hT, coeff_X_mul_T_derivation h T hT]
    have hs : α i = p.1 i + p.2 i := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Finsupp.add_apply]
    rw [hs]
    push_cast
    ring

theorem exists_ring_hom_exp [Fintype ι] {D : ι → Derivation k K K} (h : pairwise_orthogonality D) : ∃ T : K →+* MvPowerSeries ι K, ∀ g α,
    ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) = shift_deriv D α.toMultiset.toList g := by
  have := char_zero_of_algebra k K
  let T : K → MvPowerSeries ι K := fun g α =>
    shift_deriv D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K)
  have hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      shift_deriv D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun _ _ => rfl
  have h_coeff_additive : ∀ a b α, MvPowerSeries.coeff α (T (a + b)) =
      MvPowerSeries.coeff α (T a) + MvPowerSeries.coeff α (T b) := by
    intro a b α
    rw [hT, hT, hT, iterated_derivation_add_reduction_valuation_roth_2, add_div]
  classical
  refine ⟨{ toFun := T, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · ext α
    rw [hT, iterated_derivation_one_reduction_valuation_roth, MvPowerSeries.coeff_one]
    by_cases hα : α = 0
    · simp [hα]
    · simp only [hα, Multiset.toList_eq_nil, if_false]
      rw [if_neg (fun h' => hα (by simpa using congrArg Multiset.toFinsupp h')), zero_div]
  · intro a b
    ext α
    exact T_preserves_multiplication h T hT h_coeff_additive α a b
  · ext α
    rw [hT, iterated_derivation_zero_reduction_valuation_roth]
    simp
  · intro a b
    ext α
    rw [map_add, h_coeff_additive]
  · intro g α
    change _ * MvPowerSeries.coeff α (T g) = _
    rw [hT, mul_div_cancel₀ _ (factorial_prod_ne_zero k K α)]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem formally_etale_adjoin_transcendence_basis {s : ι → K} (hs : IsTranscendenceBasis k s) :
    Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h1 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s))
      (IntermediateField.adjoin k (Set.range s)) := .of_isLocalization (nonZeroDivisors _)
  have := hs.isAlgebraic_field
  have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range s)) K :=
    .of_isSeparable _ _
  exact .comp _ (IntermediateField.adjoin k (Set.range s)) _

theorem exists_derivation_dual_basis [DecidableEq ι] {s : ι → K} (hs : AlgebraicIndependent k s) (a : ι) :
    ∃ d : Derivation k (Algebra.adjoin k (Set.range s)) K,
      ∀ b, d ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ = if a = b then 1 else 0 := by
  classical
  have hx : ∀ x : Algebra.adjoin k (Set.range s),
      algebraMap (Algebra.adjoin k (Set.range s)) K x = aeval s (hs.aevalEquiv.symm x) := by
    intro x
    rw [← hs.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  let L : Algebra.adjoin k (Set.range s) →ₗ[k] K :=
    (aeval s).toLinearMap ∘ₗ (pderiv a).toLinearMap ∘ₗ hs.aevalEquiv.symm.toLinearMap
  have hp : ∀ p, ((pderiv a : Derivation k (MvPolynomial ι k) (MvPolynomial ι k)) :
      MvPolynomial ι k →ₗ[k] MvPolynomial ι k) p = pderiv a p := fun _ => rfl
  refine ⟨Derivation.mk' L fun x y => ?_, fun b => ?_⟩
  · simp only [L, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      hp, Derivation.leibniz, smul_eq_mul, AlgHom.toLinearMap_apply, map_add, Algebra.smul_def, hx]
  · have hb : hs.aevalEquiv.symm ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ = X b := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      have := hs.algebraMap_aevalEquiv (X b)
      rw [aeval_X] at this
      exact this.symm
    show L _ = _
    simp only [L, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hb, hp, pderiv_X,
      AlgHom.toLinearMap_apply, Pi.single_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

theorem exists_map_global [Fintype ι] [DecidableEq ι] {s : ι → K} (hs : IsTranscendenceBasis k s) : ∃ D : ι → Derivation k K K,
    ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  have := formally_etale_adjoin_transcendence_basis hs
  choose d hd using fun a => exists_derivation_dual_basis hs.1 a
  refine ⟨fun a => ((LinearMap.liftBaseChange K (d a).liftKaehlerDifferential) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k
        (Algebra.adjoin k (Set.range s)) K).symm.toLinearMap).compDer
      (KaehlerDifferential.D k K), fun a b => ?_⟩
  have e : s b = algebraMap (Algebra.adjoin k (Set.range s)) K
      ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ := rfl
  rw [e]
  show (LinearMap.liftBaseChange K (d a).liftKaehlerDifferential)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (Set.range s)) K).symm
      (KaehlerDifferential.D k K (algebraMap (Algebra.adjoin k (Set.range s)) K _))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D, hd]
theorem derivation_vanishes_on_algebraic_reduction_valuation_roth (Δ : Derivation k K K) (F : IntermediateField k K) (hF : ∀ x ∈ F, Δ x = 0) (g : K)
    (hg : IsAlgebraic F g) : Δ g = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let Δ' : Derivation F K K :=
    { toFun := Δ
      map_add' := fun x y => Δ.map_add x y
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply, Δ.leibniz, smul_eq_mul]
        have : Δ (algebraMap F K c) = 0 := hF _ c.2
        rw [this, Algebra.algebraMap_self, RingHom.id_apply]; ring
      map_one_eq_zero' := Δ.map_one_eq_zero
      leibniz' := fun x y => Δ.leibniz x y }
  have hint := hg.isIntegral
  have hsep : (minpoly F g).Separable := (minpoly.irreducible hint).separable
  have h1 := Δ'.map_aeval (minpoly F g) g
  rw [minpoly.aeval, map_zero] at h1
  have h2 := hsep.aeval_derivative_ne_zero (minpoly.aeval F g)
  have h3 : Δ' g = Δ g := rfl
  rw [h3, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left h2

theorem derivation_vanishes_on_transcendence_basis_implies_zero {s : ι → K} (hs : IsTranscendenceBasis k s) (Δ : Derivation k K K)
    (hΔ : ∀ a, Δ (s a) = 0) (g : K) : Δ g = 0 := by
  have alg := hs.isAlgebraic_field
  refine derivation_vanishes_on_algebraic_reduction_valuation_roth Δ (IntermediateField.adjoin k (Set.range s)) (fun x hx => ?_) g
    (alg.isAlgebraic g)
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hΔ a
  | algebraMap x => exact Δ.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem dual_derivations_exist_and_expand [Fintype ι] [DecidableEq ι] {s : ι → K} (hs : IsTranscendenceBasis k s) {D : ι → Derivation k K K}
    (h : ∀ a b, D a (s b) = if a = b then 1 else 0) : pairwise_orthogonality D ∧ ∀ (E : Derivation k K K) g, E g = ∑ a, E (s a) * D a g := by
  constructor
  · intro a b g
    have := derivation_vanishes_on_transcendence_basis_implies_zero hs ⁅D a, D b⁆ (fun c => by
      rw [Derivation.commutator_apply, h, h]; split_ifs <;> simp) g
    rw [Derivation.commutator_apply, sub_eq_zero] at this
    exact this
  · intro E g
    have key : ∀ x, (∑ a, E (s a) • D a) x = ∑ a, E (s a) * D a x := fun x => by
      show ((Derivation.coeFnAddMonoidHom : Derivation k K K →+ (K → K)) (∑ a, E (s a) • D a)) x = _
      rw [map_sum, Finset.sum_apply]
      rfl
    have := derivation_vanishes_on_transcendence_basis_implies_zero hs (E - ∑ a, E (s a) • D a) (fun c => by
      rw [Derivation.sub_apply, key]; simp [h]) g
    rw [Derivation.sub_apply, key, sub_eq_zero] at this
    exact this

def valuation_bound_pred_reduction_valuation_roth (v : surjective_valuation_structure k K) (g : K) (x : ℝ) : Prop := g = 0 ∨ x ≤ v.to_fin_conversion g
def iterated_deriv_bound (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) (g : K) : Prop :=
  ∀ l, valuation_bound_pred_reduction_valuation_roth v (shift_deriv D l g) (-c - r * l.length)

section
variable {v : surjective_valuation_structure k K} {D : ι → Derivation k K K} {r c c' : ℝ} {g g' : K}
theorem iterated_deriv_append_cons (D : ι → Derivation k K K) (l : List ι) (a : ι) (x : K) :
    shift_deriv D (l ++ [a]) x = shift_deriv D l (D a x) := by
  simp [shift_deriv, List.foldr_append]

theorem iterated_deriv_additive (D : ι → Derivation k K K) (l : List ι) (x y : K) :
    shift_deriv D l (x + y) = shift_deriv D l x + shift_deriv D l y := by
  induction l with
  | nil => simp [shift_deriv]
  | cons a l ih =>
    have e : ∀ z : K, shift_deriv D (a :: l) z = D a (shift_deriv D l z) := fun z => by simp [shift_deriv]
    rw [e, e, e, ih, map_add]

theorem valuation_bound_iff_ceil (v : surjective_valuation_structure k K) (x : K) (t : ℝ) : valuation_bound_pred_reduction_valuation_roth v x t ↔ v.valuation_bound_by_exp x ⌈t⌉ := by
  rw [valuation_bound_pred_reduction_valuation_roth, v.le_valuation_iff_general, Int.ceil_le]

theorem valuation_bound_add_reduction_valuation_roth_2 (v : surjective_valuation_structure k K) {x y : K} {t : ℝ} (hx : valuation_bound_pred_reduction_valuation_roth v x t) (hy : valuation_bound_pred_reduction_valuation_roth v y t) :
    valuation_bound_pred_reduction_valuation_roth v (x + y) t := by
  rw [valuation_bound_iff_ceil] at *
  exact hx.add hy

theorem valuation_bound_mul_reduction_valuation_roth (v : surjective_valuation_structure k K) {x y : K} {s t : ℝ} (hx : valuation_bound_pred_reduction_valuation_roth v x s) (hy : valuation_bound_pred_reduction_valuation_roth v y t) :
    valuation_bound_pred_reduction_valuation_roth v (x * y) (s + t) := by
  rw [valuation_bound_iff_ceil] at *
  exact (hx.mul hy).mono (Int.ceil_add_le s t)

theorem valuation_bound_mono_reduction_valuation_roth_2 (v : surjective_valuation_structure k K) {x : K} {s t : ℝ} (hx : valuation_bound_pred_reduction_valuation_roth v x t) (h : s ≤ t) :
    valuation_bound_pred_reduction_valuation_roth v x s := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem iterated_deriv_bound.mul (h : iterated_deriv_bound v D r c g) (h' : iterated_deriv_bound v D r c' g') : iterated_deriv_bound v D r (c + c') (g * g') := by
  intro l
  induction l using List.reverseRecOn generalizing c c' g g' with
  | nil =>
    have := valuation_bound_mul_reduction_valuation_roth v (h []) (h' [])
    simp only [shift_deriv, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_zero] at this ⊢
    refine valuation_bound_mono_reduction_valuation_roth_2 v this (le_of_eq ?_)
    ring
  | append_singleton l a ih =>
    have algebra_map_prod : ∀ {c₀ : ℝ} {g₀ : K}, iterated_deriv_bound v D r c₀ g₀ → iterated_deriv_bound v D r (c₀ + r) (D a g₀) := by
      intro c₀ g₀ h₀ m
      have := h₀ (m ++ [a])
      rw [iterated_deriv_append_cons] at this
      refine valuation_bound_mono_reduction_valuation_roth_2 v this (le_of_eq ?_)
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    rw [iterated_deriv_append_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iterated_deriv_additive]
    have e : -(c + c') - r * ((l ++ [a]).length : ℝ) = -(c + (c' + r)) - r * (l.length : ℝ) := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    have e' : -(c + c') - r * ((l ++ [a]).length : ℝ) = -(c' + (c + r)) - r * (l.length : ℝ) := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    refine valuation_bound_add_reduction_valuation_roth_2 v ?_ ?_
    · rw [e]; exact ih h (algebra_map_prod h')
    · rw [e']
      exact ih h' (algebra_map_prod h)
theorem valuation_bound_iff_ceil_g (v : surjective_valuation_structure k K) (g : K) (x : ℝ) : valuation_bound_pred_reduction_valuation_roth v g x ↔ v.valuation_bound_by_exp g ⌈x⌉ := by
  rw [v.le_valuation_iff_general, valuation_bound_pred_reduction_valuation_roth, Int.ceil_le]
theorem valuation_bound_mono_g (v : surjective_valuation_structure k K) {g : K} {x y : ℝ} (h : valuation_bound_pred_reduction_valuation_roth v g x) (hyx : y ≤ x) : valuation_bound_pred_reduction_valuation_roth v g y :=
  h.imp id (fun h => hyx.trans h)
theorem valuation_bound_add_g (v : surjective_valuation_structure k K) {g g' : K} {x : ℝ} (h : valuation_bound_pred_reduction_valuation_roth v g x) (h' : valuation_bound_pred_reduction_valuation_roth v g' x) :
    valuation_bound_pred_reduction_valuation_roth v (g + g') x := by
  rw [valuation_bound_iff_ceil_g] at h h' ⊢
  exact h.add h'
theorem iterated_deriv_cons_reduction_valuation_roth (D : ι → Derivation k K K) (a : ι) (l : List ι) (g : K) :
    reduction_valuation_roth.shift_deriv D (a :: l) g = D a (reduction_valuation_roth.shift_deriv D l g) := rfl
theorem iterated_deriv_append (D : ι → Derivation k K K) (l l' : List ι) (g : K) :
    reduction_valuation_roth.shift_deriv D (l ++ l') g = reduction_valuation_roth.shift_deriv D l (reduction_valuation_roth.shift_deriv D l' g) := by
  simp [reduction_valuation_roth.shift_deriv, List.foldr_append]
theorem iterated_derivation_add_reduction_valuation_roth_3 (D : ι → Derivation k K K) (l : List ι) (g g' : K) :
    reduction_valuation_roth.shift_deriv D l (g + g') = reduction_valuation_roth.shift_deriv D l g + reduction_valuation_roth.shift_deriv D l g' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [iterated_deriv_cons_reduction_valuation_roth, iterated_deriv_cons_reduction_valuation_roth, iterated_deriv_cons_reduction_valuation_roth, ih, map_add]
theorem iterated_derivation_maps_scalars (D : ι → Derivation k K K) (l : List ι) (c : k) :
    ∃ c' : k, reduction_valuation_roth.shift_deriv D l (algebraMap k K c) = algebraMap k K c' := by
  induction l with
  | nil => exact ⟨c, rfl⟩
  | cons a l ih =>
    obtain ⟨c', e⟩ := ih
    exact ⟨0, by rw [iterated_deriv_cons_reduction_valuation_roth, e, Derivation.map_algebraMap, map_zero]⟩
theorem iterated_deriv_bound.add (h : iterated_deriv_bound v D r c g) (h' : iterated_deriv_bound v D r c g') : iterated_deriv_bound v D r c (g + g') := by
  intro l
  rw [iterated_derivation_add_reduction_valuation_roth_3]
  exact valuation_bound_add_g v (h l) (h' l)
theorem iterated_deriv_bound.shift_deriv (h : iterated_deriv_bound v D r c g) (a) : iterated_deriv_bound v D r (c + r) (D a g) := by
  intro l
  have e : reduction_valuation_roth.shift_deriv D l (D a g) = reduction_valuation_roth.shift_deriv D (l ++ [a]) g := by
    rw [iterated_deriv_append]; rfl
  rw [e]
  refine valuation_bound_mono_g v (h _) ?_
  rw [List.length_append, List.length_singleton]
  push_cast
  linarith
theorem iterated_deriv_bound.mono {r' : ℝ} (h : iterated_deriv_bound v D r c g) (hr : r ≤ r') (hc : c ≤ c') : iterated_deriv_bound v D r' c' g := by
  intro l
  refine valuation_bound_mono_g v (h l) ?_
  have h0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have h1 : r * l.length ≤ r' * l.length := mul_le_mul_of_nonneg_right hr h0
  linarith
theorem convergent_subalgebra_exists (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) :
    ∃ A : Subalgebra k K, ∀ g, g ∈ A ↔ iterated_deriv_bound v D r 0 g := by
  refine ⟨{ carrier := {g | iterated_deriv_bound v D r 0 g}
            mul_mem' := fun {a b} (ha : iterated_deriv_bound v D r 0 a) (hb : iterated_deriv_bound v D r 0 b) => by
              have := iterated_deriv_bound.mul ha hb
              rwa [add_zero] at this
            add_mem' := fun {a b} (ha : iterated_deriv_bound v D r 0 a) (hb : iterated_deriv_bound v D r 0 b) => iterated_deriv_bound.add ha hb
            algebraMap_mem' := fun c => ?_ }, fun g => Iff.rfl⟩
  show iterated_deriv_bound v D r 0 (algebraMap k K c)
  intro l
  cases l with
  | nil => exact Or.inr (by simp [reduction_valuation_roth.shift_deriv])
  | cons a l =>
    left
    obtain ⟨c', e⟩ := iterated_derivation_maps_scalars D l c
    rw [iterated_deriv_cons_reduction_valuation_roth, e, Derivation.map_algebraMap]
theorem valuation_ceil_equiv (g : K) (x : ℝ) : valuation_bound_pred_reduction_valuation_roth v g x ↔ v.valuation_bound_by_exp g ⌈x⌉ := by
  rw [valuation_bound_pred_reduction_valuation_roth, surjective_valuation_structure.le_valuation_iff_general, Int.ceil_le]

theorem valuation_mul_reduction_valuation_roth {a b : K} {x y : ℝ} (ha : valuation_bound_pred_reduction_valuation_roth v a x) (hb : valuation_bound_pred_reduction_valuation_roth v b y) :
    valuation_bound_pred_reduction_valuation_roth v (a * b) (x + y) := by
  rw [valuation_ceil_equiv] at *
  exact (ha.mul hb).mono (Int.ceil_add_le x y)

theorem mvps_coeff_mul_valuation_bound (r : ℝ) {g h : MvPowerSeries ι K}
    (hg : ∀ α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α g) (-r * α.degree))
    (hh : ∀ α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α h) (-r * α.degree)) (α : ι →₀ ℕ) :
    valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (g * h)) (-r * α.degree) := by
  classical
  rw [MvPowerSeries.coeff_mul, valuation_ceil_equiv]
  refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : -r * (α.degree : ℝ) = -r * (p.1.degree : ℝ) + -r * (p.2.degree : ℝ) := by
    rw [← hp, map_add, Nat.cast_add]; ring
  rw [e, ← valuation_ceil_equiv]
  exact valuation_mul_reduction_valuation_roth (hg p.1) (hh p.2)

theorem mvps_coeff_sub_valuation_bound (r : ℝ) {g h : MvPowerSeries ι K}
    (hg : ∀ α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α g) (-r * α.degree))
    (hh : ∀ α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α h) (-r * α.degree)) (α : ι →₀ ℕ) :
    valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (g - h)) (-r * α.degree) := by
  rw [map_sub, valuation_ceil_equiv]
  exact ((valuation_ceil_equiv _ _).1 (hg α)).sub_2 ((valuation_ceil_equiv _ _).1 (hh α))

theorem mvps_coeff_composite_valuation_bound (r : ℝ) {c f p : MvPowerSeries ι K}
    (h : ∀ n α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (c * f ^ n)) (-r * α.degree))
    (hp : ∀ α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α p) (-r * α.degree)) (n j : ℕ) (α : ι →₀ ℕ) :
    valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (c * f ^ j * (f - p) ^ n)) (-r * α.degree) := by
  induction n generalizing j α with
  | zero => simpa using h j α
  | succ n ih =>
    have e : c * f ^ j * (f - p) ^ (n + 1) =
        c * f ^ (j + 1) * (f - p) ^ n - c * f ^ j * (f - p) ^ n * p := by ring
    rw [e]
    exact mvps_coeff_sub_valuation_bound r (ih (j + 1)) (mvps_coeff_mul_valuation_bound r (ih j) hp) α

theorem mvps_coeff_mul_leading_term (m : MonomialOrder ι) {g h : MvPowerSeries ι K} {γ β : ι →₀ ℕ}
    (hg : ∀ δ, m.toSyn δ < m.toSyn γ → MvPowerSeries.coeff δ g = 0)
    (hh : ∀ δ, m.toSyn δ < m.toSyn β → MvPowerSeries.coeff δ h = 0) :
    (∀ δ, m.toSyn δ < m.toSyn (γ + β) → MvPowerSeries.coeff δ (g * h) = 0) ∧
      MvPowerSeries.coeff (γ + β) (g * h) = MvPowerSeries.coeff γ g * MvPowerSeries.coeff β h := by
  classical
  constructor
  · intro δ hδ
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases lt_or_ge (m.toSyn p.1) (m.toSyn γ) with h1 | h1
    · rw [hg _ h1, zero_mul]
    rcases lt_or_ge (m.toSyn p.2) (m.toSyn β) with h2 | h2
    · rw [hh _ h2, mul_zero]
    exfalso
    have : m.toSyn (γ + β) ≤ m.toSyn δ := by
      rw [← hp, map_add, map_add]; exact add_le_add h1 h2
    exact absurd hδ (not_lt.2 this)
  · rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_single (γ, β) ?_ ?_
    · intro p hp kernel_nonzero
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases lt_or_ge (m.toSyn p.1) (m.toSyn γ) with h1 | h1
      · rw [hg _ h1, zero_mul]
      rcases lt_or_ge (m.toSyn p.2) (m.toSyn β) with h2 | h2
      · rw [hh _ h2, mul_zero]
      exfalso
      have hs : m.toSyn p.1 + m.toSyn p.2 = m.toSyn γ + m.toSyn β := by
        rw [← map_add, ← map_add, hp]
      rcases h1.lt_or_eq with h1 | h1
      · have := add_lt_add_of_lt_of_le h1 h2
        rw [hs] at this
        exact lt_irrefl _ this
      · have h_coeff_eq_10 : p.1 = γ := (m.toSyn.injective h1).symm
        have h2' : p.2 = β := by
          rw [h_coeff_eq_10] at hp
          exact add_left_cancel hp
        exact kernel_nonzero (Prod.ext h_coeff_eq_10 h2')
    · intro hn
      exact (hn (by rw [Finset.HasAntidiagonal.mem_antidiagonal])).elim

theorem mvps_coeff_pow_leading_term (m : MonomialOrder ι) {c q : MvPowerSeries ι K} {γ β : ι →₀ ℕ}
    (hc : ∀ δ, m.toSyn δ < m.toSyn γ → MvPowerSeries.coeff δ c = 0)
    (hq : ∀ δ, m.toSyn δ < m.toSyn β → MvPowerSeries.coeff δ q = 0) (n : ℕ) :
    (∀ δ, m.toSyn δ < m.toSyn (γ + n • β) → MvPowerSeries.coeff δ (c * q ^ n) = 0) ∧
      MvPowerSeries.coeff (γ + n • β) (c * q ^ n) =
        MvPowerSeries.coeff γ c * MvPowerSeries.coeff β q ^ n := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have e : γ + (n + 1) • β = (γ + n • β) + β := by rw [succ_nsmul, add_assoc]
    rw [e]
    have := mvps_coeff_mul_leading_term m ih.1 hq
    rw [ih.2] at this
    simpa only [pow_succ, mul_assoc] using this

theorem mvps_coeff_valuation_from_powers [Fintype ι] (r : ℝ) (c f : MvPowerSeries ι K) (hc : c ≠ 0)
    (h : ∀ n α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (c * f ^ n)) (-r * α.degree)) (α) :
    valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α f) (-r * α.degree) := by
  classical
  by_contra ht_result
  obtain ⟨_⟩ : Nonempty (LinearOrder ι) :=
    ⟨LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective⟩
  let m : MonomialOrder ι := MonomialOrder.degLex
  obtain ⟨s, hs, h_min_exists⟩ := WellFounded.has_min wellFounded_lt
    {s : m.syn | MvPowerSeries.coeff (m.toSyn.symm s) c ≠ 0} (by
      obtain ⟨a, ha⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero c).1 hc
      refine ⟨m.toSyn a, ?_⟩
      rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
      exact ha)
  obtain ⟨t, ht, htmin⟩ := WellFounded.has_min wellFounded_lt
    {t : m.syn | ¬ valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff (m.toSyn.symm t) f)
      (-r * (m.toSyn.symm t).degree)} (by
      refine ⟨m.toSyn α, ?_⟩
      rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
      exact ht_result)
  rw [Set.mem_ofPred_eq] at hs ht
  have h_coeff_vanishes_2 : ∀ δ, m.toSyn δ < m.toSyn (m.toSyn.symm s) → MvPowerSeries.coeff δ c = 0 := by
    intro δ hδ
    rw [AddEquiv.apply_symm_apply] at hδ
    by_contra kernel_nonzero
    refine h_min_exists (m.toSyn δ) ?_ hδ
    rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
    exact kernel_nonzero
  have cone_satisfaction : ∀ δ, m.toSyn δ < t → valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff δ f) (-r * δ.degree) := by
    intro δ hδ
    by_contra kernel_nonzero
    refine htmin (m.toSyn δ) ?_ hδ
    rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
    exact kernel_nonzero
  let q : MvPowerSeries ι K := fun δ => if m.toSyn δ < t then 0 else MvPowerSeries.coeff δ f
  have hqc : ∀ δ, MvPowerSeries.coeff δ q =
      if m.toSyn δ < t then 0 else MvPowerSeries.coeff δ f := fun δ => by
    rw [MvPowerSeries.coeff_apply]
  have hp : ∀ δ, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff δ (f - q)) (-r * δ.degree) := by
    intro δ
    rw [map_sub, hqc]
    split_ifs with hδ
    · rw [sub_zero]; exact cone_satisfaction δ hδ
    · rw [sub_self]; exact Or.inl rfl
  have cq_ne_zero : ∀ n δ, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff δ (c * q ^ n)) (-r * δ.degree) := by
    intro n δ
    have := mvps_coeff_composite_valuation_bound r h hp n 0 δ
    rwa [pow_zero, mul_one, sub_sub_cancel] at this
  have coeff_zero_cond : ∀ δ, m.toSyn δ < m.toSyn (m.toSyn.symm t) → MvPowerSeries.coeff δ q = 0 := by
    intro δ hδ
    rw [AddEquiv.apply_symm_apply] at hδ
    rw [hqc, if_pos hδ]
  have hqf : MvPowerSeries.coeff (m.toSyn.symm t) q = MvPowerSeries.coeff (m.toSyn.symm t) f := by
    rw [hqc, AddEquiv.apply_symm_apply, if_neg (lt_irrefl t)]
  have rational_in_zmultiples_implies_zero : MvPowerSeries.coeff (m.toSyn.symm t) f ≠ 0 := fun e => ht (Or.inl e)
  have hlt : (v.to_fin_conversion (MvPowerSeries.coeff (m.toSyn.symm t) f) : ℝ) <
      -r * (m.toSyn.symm t).degree := by
    by_contra hle
    exact ht (Or.inr (not_lt.1 hle))
  have key : ∀ n : ℕ, -r * (((m.toSyn.symm s).degree : ℝ) + n * (m.toSyn.symm t).degree) ≤
      (v.to_fin_conversion (MvPowerSeries.coeff (m.toSyn.symm s) c) : ℝ) +
        n * v.to_fin_conversion (MvPowerSeries.coeff (m.toSyn.symm t) f) := by
    intro n
    have h1 := cq_ne_zero n (m.toSyn.symm s + n • m.toSyn.symm t)
    rw [(mvps_coeff_pow_leading_term m h_coeff_vanishes_2 coeff_zero_cond n).2, hqf] at h1
    have h2 := h1.resolve_left (mul_ne_zero hs (pow_ne_zero n rational_in_zmultiples_implies_zero))
    rw [v.valuation_mul_eq_add_valuation_log_properties hs (pow_ne_zero n rational_in_zmultiples_implies_zero), v.order_of_power_lower_bound, map_add, map_nsmul, smul_eq_mul] at h2
    push_cast at h2
    exact h2
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((v.to_fin_conversion (MvPowerSeries.coeff (m.toSyn.symm s) c) : ℝ) + r * (m.toSyn.symm s).degree) /
      (-r * (m.toSyn.symm t).degree - v.to_fin_conversion (MvPowerSeries.coeff (m.toSyn.symm t) f)))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := key n
  nlinarith
theorem factorial_prod_nonzero_and_val_zero (v : surjective_valuation_structure k K) (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) ≠ 0 ∧ v.to_fin_conversion ((α.prod fun _ n => n.factorial : ℕ) : K) = 0 := by
  have h : ((α.prod fun _ n => n.factorial : ℕ) : K) =
      algebraMap k K ((α.prod fun _ n => n.factorial : ℕ) : k) :=
    (map_natCast (algebraMap k K) _).symm
  refine ⟨?_, by rw [h, v.valuation_algebra_map_eq_zero]⟩
  rw [h]
  refine (map_ne_zero _).2 (Nat.cast_ne_zero.2 ?_)
  unfold Finsupp.prod
  exact (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne'

theorem finsupp_degree_eq_multiset_length (α : ι →₀ ℕ) : (α.toMultiset.toList.length : ℝ) = (α.degree : ℝ) := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

theorem valuation_mul_by_v_zero_element (v : surjective_valuation_structure k K) (n x : K) (t : ℝ) (hn : n ≠ 0) (ho : v.to_fin_conversion n = 0) :
    valuation_bound_pred_reduction_valuation_roth v (n * x) t ↔ valuation_bound_pred_reduction_valuation_roth v x t := by
  by_cases hx : x = 0
  · simp [valuation_bound_pred_reduction_valuation_roth, hx]
  · simp [valuation_bound_pred_reduction_valuation_roth, hx, hn, v.valuation_mul_eq_add_valuation_log_properties hn hx, ho]

theorem analytic_element_iff_coefficient_bound [Fintype ι] (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) (hD : pairwise_orthogonality D)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      shift_deriv D α.toMultiset.toList g)
    (x : K) : iterated_deriv_bound v D r 0 x ↔ ∀ α, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (T x)) (-r * α.degree) := by
  constructor
  · intro h α
    obtain ⟨h1, h2⟩ := factorial_prod_nonzero_and_val_zero v α
    rw [← valuation_mul_by_v_zero_element v _ _ _ h1 h2, hT]
    have := h α.toMultiset.toList
    rw [finsupp_degree_eq_multiset_length] at this
    simpa using this
  · intro h l
    classical
    have hp : l.Perm (Multiset.toFinsupp (l : Multiset ι)).toMultiset.toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.toFinsupp_toMultiset]
    have hl : (l.length : ℝ) = (Multiset.toFinsupp (l : Multiset ι)).degree := by
      rw [hp.length_eq, finsupp_degree_eq_multiset_length]
    obtain ⟨h1, h2⟩ := factorial_prod_nonzero_and_val_zero v (Multiset.toFinsupp (l : Multiset ι))
    rw [commuting_derivations_permutation_invariance hD hp, ← hT, valuation_mul_by_v_zero_element v _ _ _ h1 h2, hl]
    simpa using h (Multiset.toFinsupp (l : Multiset ι))

theorem integral_element_power_bound_reduction_valuation_roth (A : Subalgebra k K) (g : K) (hg : IsIntegral A g) (b : K) (hb : b ∈ A)
    (hbg : b * g ∈ A) : ∃ N : ℕ, ∀ n : ℕ, b ^ N * g ^ n ∈ A := by
  obtain ⟨p, hp, hpg⟩ := hg
  refine ⟨p.natDegree, fun n => ?_⟩
  have hp1 : p ≠ 1 := by
    rintro rfl
    simp at hpg
  have hq := Polynomial.aeval_modByMonic_eq_self_of_root (p := (Polynomial.X : Polynomial A) ^ n) (q := p) (x := g)
    (by rwa [Polynomial.aeval_def])
  have hd := Polynomial.natDegree_modByMonic_lt ((Polynomial.X : Polynomial A) ^ n) hp hp1
  rw [Polynomial.aeval_eq_sum_range' hd, map_pow, Polynomial.aeval_X] at hq
  rw [← hq, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' : i ≤ p.natDegree := (Finset.mem_range.1 hi).le
  rw [Subalgebra.smul_def, smul_eq_mul, ← pow_sub_mul_pow b hi']
  have e : b ^ (p.natDegree - i) * b ^ i * (((Polynomial.modByMonic (Polynomial.X ^ n) p).coeff i : A) * g ^ i) =
      ((Polynomial.modByMonic (Polynomial.X ^ n) p).coeff i : A) * (b ^ (p.natDegree - i) * (b * g) ^ i) := by
    ring
  rw [e]
  exact Subalgebra.mul_mem _ (Subtype.mem _) (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb _)
    (Subalgebra.pow_mem _ hbg _))

theorem iterated_deriv_bound.divisibility_zero_integral [Fintype ι] (hD : pairwise_orthogonality D) (A : Subalgebra k K) (hA : ∀ a ∈ A, iterated_deriv_bound v D r 0 a) (hg : IsIntegral A g)
    (hb : ∃ b ∈ A, b ≠ 0 ∧ b * g ∈ A) : iterated_deriv_bound v D r 0 g := by
  obtain ⟨T, hT⟩ := exists_ring_hom_exp hD
  obtain ⟨b, bound_le_t, corollary_Q, hbg⟩ := hb
  obtain ⟨N, hN⟩ := integral_element_power_bound_reduction_valuation_roth A g hg b bound_le_t hbg
  rw [analytic_element_iff_coefficient_bound v D r hD T hT]
  refine mvps_coeff_valuation_from_powers r (T (b ^ N)) (T g) ((map_ne_zero T).2 (pow_ne_zero _ corollary_Q)) (fun n α => ?_)
  rw [← map_pow, ← map_mul]
  exact (analytic_element_iff_coefficient_bound v D r hD T hT _).1 (hA _ (hN n)) α
theorem valuation_bound_monotone_reduction_valuation_roth (v : surjective_valuation_structure k K) (y : K) (x x' : ℝ) (h : valuation_bound_pred_reduction_valuation_roth v y x) (hx : x' ≤ x) :
    valuation_bound_pred_reduction_valuation_roth v y x' := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hx h)

theorem valuation_scalar_mul_equiv (v : surjective_valuation_structure k K) (c : k) (hc : c ≠ 0) (y : K) (x : ℝ) :
    valuation_bound_pred_reduction_valuation_roth v (algebraMap k K c * y) x ↔ valuation_bound_pred_reduction_valuation_roth v y x := by
  have hc' : algebraMap k K c ≠ 0 := by simpa using hc
  by_cases hy : y = 0
  · simp [valuation_bound_pred_reduction_valuation_roth, hy]
  · simp only [valuation_bound_pred_reduction_valuation_roth, mul_eq_zero, hc', hy, false_or, v.valuation_mul_eq_add_valuation_log_properties hc' hy, surjective_valuation_structure.valuation_algebra_map_eq_zero, zero_add]

theorem finmap_degree_eq_list_length (α : ι →₀ ℕ) : (α.toMultiset.toList.length : ℝ) = (α.degree : ℝ) := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

theorem factorial_prod_nonzero_and_algebra_map (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) = algebraMap k K ((α.prod fun _ n => n.factorial : ℕ) : k) ∧
      ((α.prod fun _ n => n.factorial : ℕ) : k) ≠ 0 := by
  refine ⟨(map_natCast (algebraMap k K) _).symm, ?_⟩
  rw [Nat.cast_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _

theorem analytic_implies_coefficient_bound (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r C : ℝ)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      shift_deriv D α.toMultiset.toList g)
    (x : K) (hx : iterated_deriv_bound v D r C x) (α : ι →₀ ℕ) :
    valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (T x)) (-C - r * α.degree) := by
  obtain ⟨h1, h2⟩ := factorial_prod_nonzero_and_algebra_map (k := k) (K := K) α
  have := hx α.toMultiset.toList
  rw [← hT, h1, valuation_scalar_mul_equiv v _ h2, finmap_degree_eq_list_length] at this
  exact this

theorem coefficient_bound_implies_analytic (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) (hD : pairwise_orthogonality D)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      shift_deriv D α.toMultiset.toList g)
    (g : K) (h : ∀ α : ι →₀ ℕ, valuation_bound_pred_reduction_valuation_roth v (MvPowerSeries.coeff α (T g)) (-r * α.degree)) : iterated_deriv_bound v D r 0 g := by
  classical
  intro l
  set α : ι →₀ ℕ := Multiset.toFinsupp (l : Multiset ι) with hα
  have hm : α.toMultiset = (l : Multiset ι) := Multiset.toFinsupp_toMultiset _
  have hp : α.toMultiset.toList.Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, hm]
  have hlen : (l.length : ℝ) = (α.degree : ℝ) := by
    rw [← finmap_degree_eq_list_length, hp.length_eq]
  rw [← commuting_derivations_permutation_invariance hD hp, ← hT, (factorial_prod_nonzero_and_algebra_map (k := k) (K := K) α).1,
    valuation_scalar_mul_equiv v _ (factorial_prod_nonzero_and_algebra_map (k := k) (K := K) α).2, hlen]
  simpa using h α

theorem eventual_derivative_bound_implies_analytic (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) [Fintype ι] (g : K) (s₀ : ℕ)
    (h : ∀ l : List ι, s₀ ≤ l.length → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l g) (-r * l.length)) :
    ∃ C : ℝ, 0 ≤ C ∧ iterated_deriv_bound v D r C g := by
  obtain ⟨M, hM⟩ := ((List.finite_length_lt ι s₀).image
    (fun l : List ι => -(v.to_fin_conversion (shift_deriv D l g) : ℝ) - r * l.length)).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun l => ?_⟩
  rcases lt_or_ge l.length s₀ with hl | hl
  · by_cases h0 : shift_deriv D l g = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have := hM ⟨l, hl, rfl⟩
      have := le_max_left M 0
      linarith
  · exact valuation_bound_monotone_reduction_valuation_roth v _ _ _ (h l hl) (by linarith [le_max_right M 0])

theorem analytic_integral_powers_uniform_bound (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) (A : Subalgebra k K)
    (hA : ∀ a ∈ A, iterated_deriv_bound v D r 0 a) (g : K) (hg : IsIntegral A g) (C : ℝ) (hC : 0 ≤ C)
    (g_plus_two_le_error : iterated_deriv_bound v D r C g) : ∃ C' : ℝ, ∀ n : ℕ, iterated_deriv_bound v D r C' (g ^ n) := by
  obtain ⟨p, pm_intertwining_2, hp⟩ := hg
  have hp' : Polynomial.aeval g p = 0 := by rwa [Polynomial.aeval_def]
  have hj : ∀ j : ℕ, iterated_deriv_bound v D r (j * C) (g ^ j) := by
    intro j
    induction j with
    | zero => simpa using hA 1 A.one_mem
    | succ j ih =>
      rw [pow_succ]
      have := ih.mul g_plus_two_le_error
      rwa [Nat.cast_succ, add_mul, one_mul]
  refine ⟨p.natDegree * C, fun n => ?_⟩
  have e : g ^ n = Polynomial.aeval g ((Polynomial.X ^ n) %ₘ p) := by
    simp [Polynomial.modByMonic_eq_sub_mul_div _ p, hp']
  rw [e, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ pm_intertwining_2))]
  refine Finset.sum_induction _ (iterated_deriv_bound v D r (p.natDegree * C)) (fun a b ha hb => ha.add hb)
    ((hA 0 A.zero_mem).mono le_rfl (by positivity)) (fun j hj' => ?_)
  have h_degree_bound_3 : (j : ℝ) ≤ p.natDegree := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
  rw [Algebra.smul_def]
  have := (hA _ ((Polynomial.X ^ n %ₘ p).coeff j).2).mul (hj j)
  exact this.mono le_rfl (by nlinarith)

theorem iterated_deriv_bound.analytic_integral_eventual_bound [Fintype ι] (hD : pairwise_orthogonality D) (A : Subalgebra k K) (hA : ∀ a ∈ A, iterated_deriv_bound v D r 0 a) (hg : IsIntegral A g)
    (s₀ : ℕ) (h : ∀ l : List ι, s₀ ≤ l.length → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l g) (-r * l.length)) : iterated_deriv_bound v D r 0 g := by
  obtain ⟨T, hT⟩ := exists_ring_hom_exp hD
  obtain ⟨C, valuation_compat_4, hC⟩ := eventual_derivative_bound_implies_analytic v D r g s₀ h
  obtain ⟨C', hC'⟩ := analytic_integral_powers_uniform_bound v D r A hA g hg C valuation_compat_4 hC
  have hw : v.pair_AD_satisfies ^ ⌈C'⌉₊ ≠ 0 := pow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero
  apply coefficient_bound_implies_analytic v D r hD T hT g
  refine mvps_coeff_valuation_from_powers r (MvPowerSeries.C (v.pair_AD_satisfies ^ ⌈C'⌉₊)) (T g) ?_ ?_
  · intro e
    exact hw (MvPowerSeries.C_injective (by rw [e, map_zero]))
  · intro n α
    rw [← map_pow, MvPowerSeries.coeff_C_mul]
    rcases analytic_implies_coefficient_bound v D r C' T hT (g ^ n) (hC' n) α with h0 | h1
    · left
      rw [h0, mul_zero]
    · by_cases hy : MvPowerSeries.coeff α (T (g ^ n)) = 0
      · left
        rw [hy, mul_zero]
      · right
        rw [v.valuation_mul_eq_add_valuation_log_properties hw hy, surjective_valuation_structure.order_of_power_lower_bound, surjective_valuation_structure.log_valuation_of_preimage_eq_one]
        have : C' ≤ (⌈C'⌉₊ : ℝ) := Nat.le_ceil _
        push_cast
        linarith
theorem iterated_derivation_nil_reduction_valuation_roth_3 (x : K) : reduction_valuation_roth.shift_deriv D [] x = x := rfl

theorem iterated_derivation_cons_reduction_valuation_roth_4 (a : ι) (l : List ι) (x : K) :
    reduction_valuation_roth.shift_deriv D (a :: l) x = D a (reduction_valuation_roth.shift_deriv D l x) := rfl

theorem iterated_derivation_append_singleton (l : List ι) (a : ι) (x : K) :
    reduction_valuation_roth.shift_deriv D (l ++ [a]) x = reduction_valuation_roth.shift_deriv D l (D a x) := by
  simp [reduction_valuation_roth.shift_deriv, List.foldr_append]

theorem deriv_list_add (l : List ι) (x y : K) :
    reduction_valuation_roth.shift_deriv D l (x + y) = reduction_valuation_roth.shift_deriv D l x + reduction_valuation_roth.shift_deriv D l y := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [iterated_derivation_cons_reduction_valuation_roth_4, iterated_derivation_cons_reduction_valuation_roth_4, iterated_derivation_cons_reduction_valuation_roth_4, ih, map_add]

theorem deriv_list_neg (l : List ι) (x : K) : reduction_valuation_roth.shift_deriv D l (-x) = -reduction_valuation_roth.shift_deriv D l x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [iterated_derivation_cons_reduction_valuation_roth_4, iterated_derivation_cons_reduction_valuation_roth_4, ih, map_neg]

theorem deriv_list_zero (l : List ι) : reduction_valuation_roth.shift_deriv D l (0 : K) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [iterated_derivation_cons_reduction_valuation_roth_4, ih, map_zero]

theorem deriv_list_algebraMap_zero (a : ι) (l : List ι) (x : k) :
    reduction_valuation_roth.shift_deriv D (a :: l) (algebraMap k K x) = 0 := by
  induction l generalizing a with
  | nil => rw [iterated_derivation_cons_reduction_valuation_roth_4, iterated_derivation_nil_reduction_valuation_roth_3]; exact (D a).map_algebraMap x
  | cons b l ih => rw [iterated_derivation_cons_reduction_valuation_roth_4, ih, map_zero]

theorem val_iff_ceil (x : K) (t : ℝ) : valuation_bound_pred_reduction_valuation_roth v x t ↔ v.valuation_bound_by_exp x ⌈t⌉ := by
  rw [v.le_valuation_iff_general, valuation_bound_pred_reduction_valuation_roth, Int.ceil_le]

theorem val_add_reduction_valuation_roth {x y : K} {t : ℝ} (hx : valuation_bound_pred_reduction_valuation_roth v x t) (hy : valuation_bound_pred_reduction_valuation_roth v y t) : valuation_bound_pred_reduction_valuation_roth v (x + y) t := by
  rw [val_iff_ceil] at *; exact hx.add hy

theorem val_neg_reduction_valuation_roth {x : K} {t : ℝ} (hx : valuation_bound_pred_reduction_valuation_roth v x t) : valuation_bound_pred_reduction_valuation_roth v (-x) t := by
  rw [val_iff_ceil] at *; exact hx.rel_neg_x

theorem val_mul_reduction_valuation_roth {x y : K} {t t' : ℝ} (hx : valuation_bound_pred_reduction_valuation_roth v x t) (hy : valuation_bound_pred_reduction_valuation_roth v y t') :
    valuation_bound_pred_reduction_valuation_roth v (x * y) (t + t') := by
  rw [val_iff_ceil] at *; exact (hx.mul hy).mono (Int.ceil_add_le t t')

theorem val_mono_reduction_valuation_roth {x : K} {t t' : ℝ} (h : valuation_bound_pred_reduction_valuation_roth v x t) (ht : t' ≤ t) : valuation_bound_pred_reduction_valuation_roth v x t' := by
  rw [val_iff_ceil] at *; exact h.mono (Int.ceil_mono ht)

theorem val_nonneg_threshold {x : K} {t : ℝ} (h : v.valuation_bound_by_exp x 0) (ht : t ≤ 0) : valuation_bound_pred_reduction_valuation_roth v x t :=
  val_mono_reduction_valuation_roth (by rw [val_iff_ceil, Int.ceil_zero]; exact h) ht

theorem val_div_le {x y : K} {t : ℝ} (hx : x ≠ 0) (h : valuation_bound_pred_reduction_valuation_roth v (x * y) t) :
    valuation_bound_pred_reduction_valuation_roth v y (t - v.to_fin_conversion x) := by
  rcases eq_or_ne y 0 with hy | hy
  · exact Or.inl hy
  rcases h with h | h
  · exact absurd h (mul_ne_zero hx hy)
  · right; rw [v.valuation_mul_eq_add_valuation_log_properties hx hy] at h; push_cast at h; linarith

theorem deriv_val_restrict_length {m n : ℕ} {s c : ℝ} {x : K} (hmn : m ≤ n)
    (h : ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ m → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length) :=
  fun l hl => h l (hl.trans hmn)

theorem deriv_val_increase_constant {n : ℕ} {s c c' : ℝ} {x : K} (hc : c ≤ c')
    (h : ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c' - s * l.length) :=
  fun l hl => val_mono_reduction_valuation_roth (h l hl) (by linarith)

theorem deriv_val_zero {n : ℕ} {s c : ℝ} :
    ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (0 : K)) (-c - s * l.length) :=
  fun l _ => Or.inl (deriv_list_zero l)

theorem deriv_val_add {n : ℕ} {s c : ℝ} {x y : K}
    (hx : ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length))
    (hy : ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l y) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (x + y)) (-c - s * l.length) := fun l hl => by
  rw [deriv_list_add]; exact val_add_reduction_valuation_roth (hx l hl) (hy l hl)

theorem deriv_val_sub {n : ℕ} {s c : ℝ} {x y : K}
    (hx : ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length))
    (hy : ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l y) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (x - y)) (-c - s * l.length) := fun l hl => by
  rw [sub_eq_add_neg, deriv_list_add, deriv_list_neg]
  exact val_add_reduction_valuation_roth (hx l hl) (val_neg_reduction_valuation_roth (hy l hl))

theorem iterated_deriv_sum_bound {α : Type} {n : ℕ} {s c : ℝ} (S : Finset α) (f : α → K)
    (h : ∀ j ∈ S, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (f j)) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (∑ j ∈ S, f j)) (-c - s * l.length) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using deriv_val_zero
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact deriv_val_add (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem iterated_deriv_zero_length_iff {s c : ℝ} {x : K} :
    (∀ l : List ι, l.length ≤ 0 → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length)) ↔ valuation_bound_pred_reduction_valuation_roth v x (-c) := by
  constructor
  · intro h; simpa [iterated_derivation_nil_reduction_valuation_roth_3] using h [] (le_refl _)
  · intro h l hl
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    simpa [iterated_derivation_nil_reduction_valuation_roth_3] using h

theorem iterated_deriv_succ_iff {n : ℕ} {s c : ℝ} {x : K} :
    (∀ l : List ι, l.length ≤ n + 1 → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length)) ↔
      valuation_bound_pred_reduction_valuation_roth v x (-c) ∧ ∀ a, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D a x)) (-(c + s) - s * l.length) := by
  constructor
  · intro h
    refine ⟨by simpa [iterated_derivation_nil_reduction_valuation_roth_3] using h [] (Nat.zero_le _), fun a l hl => ?_⟩
    have := h (l ++ [a]) (by simp; omega)
    rw [iterated_derivation_append_singleton] at this
    refine val_mono_reduction_valuation_roth this (le_of_eq ?_)
    push_cast [List.length_append, List.length_singleton]; ring
  · rintro ⟨h0, h1⟩ l hl
    rcases List.eq_nil_or_concat' l with rfl | ⟨L, b, rfl⟩
    · simpa [iterated_derivation_nil_reduction_valuation_roth_3] using h0
    · rw [iterated_derivation_append_singleton]
      have := h1 b L (by simp at hl; omega)
      refine val_mono_reduction_valuation_roth this (le_of_eq ?_)
      push_cast [List.length_append, List.length_singleton]; ring

theorem iterated_deriv_mul_bound (n : ℕ) : ∀ {s c c' : ℝ} {x y : K},
    (∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-c - s * l.length)) →
    (∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l y) (-c' - s * l.length)) →
    ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (x * y)) (-(c + c') - s * l.length) := by
  induction n with
  | zero =>
    intro s c c' x y hx hy
    rw [iterated_deriv_zero_length_iff] at *
    exact val_mono_reduction_valuation_roth (val_mul_reduction_valuation_roth hx hy) (le_of_eq (by ring))
  | succ n ih =>
    intro s c c' x y hx hy
    have hx' := iterated_deriv_succ_iff.1 hx
    have hy' := iterated_deriv_succ_iff.1 hy
    refine iterated_deriv_succ_iff.2 ⟨val_mono_reduction_valuation_roth (val_mul_reduction_valuation_roth hx'.1 hy'.1)
      (le_of_eq (by ring)), fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact deriv_val_add
      (deriv_val_increase_constant (le_of_eq (by ring)) (ih (deriv_val_restrict_length (Nat.le_succ n) hx) (hy'.2 a)))
      (deriv_val_increase_constant (le_of_eq (by ring)) (ih (deriv_val_restrict_length (Nat.le_succ n) hy) (hx'.2 a)))

theorem iterated_deriv_mul_derivative_bound {n : ℕ} {s e : ℝ} {x y : K}
    (hx : (∀ l : List ι, l.length ≤ n + 1 → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l x) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D a x)) (-(s - e) - s * l.length))
    (hy : (∀ l : List ι, l.length ≤ n + 1 → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l y) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D a y)) (-(s - e) - s * l.length)) :
    (∀ l : List ι, l.length ≤ n + 1 → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (x * y)) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D a (x * y))) (-(s - e) - s * l.length) := by
  refine ⟨deriv_val_increase_constant (le_of_eq (by ring)) (iterated_deriv_mul_bound _ hx.1 hy.1), fun a => ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact deriv_val_add
    (deriv_val_increase_constant (le_of_eq (by ring))
      (iterated_deriv_mul_bound _ (deriv_val_restrict_length (Nat.le_succ n) hx.1) (hy.2 a)))
    (deriv_val_increase_constant (le_of_eq (by ring))
      (iterated_deriv_mul_bound _ (deriv_val_restrict_length (Nat.le_succ n) hy.1) (hx.2 a)))

theorem iterated_deriv_aeval_bound {σ : Type} {n : ℕ} {s e : ℝ} {w : σ → K} (he : 0 ≤ e) (hw : ∀ i, v.valuation_bound_by_exp (w i) 0)
    (hQ : ∀ i a, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D a (w i))) (-(s - e) - s * l.length))
    (Q : MvPolynomial σ k) :
    (∀ l : List ι, l.length ≤ n + 1 → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (aeval w Q)) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D a (aeval w Q))) (-(s - e) - s * l.length) := by
  induction Q using MvPolynomial.induction_on with
  | C c0 =>
    rw [aeval_C]
    refine ⟨fun l hl => ?_, fun a => by rw [Derivation.map_algebraMap]; exact deriv_val_zero⟩
    rcases l with _ | ⟨b, l⟩
    · rw [iterated_derivation_nil_reduction_valuation_roth_3]; exact val_nonneg_threshold (v.algebraMap_val_nonneg c0) (by simp)
    · rw [deriv_list_algebraMap_zero]; exact Or.inl rfl
  | add p q hp hq =>
    rw [map_add]
    exact ⟨deriv_val_add hp.1 hq.1, fun a => by rw [map_add]; exact deriv_val_add (hp.2 a) (hq.2 a)⟩
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine iterated_deriv_mul_derivative_bound hp ⟨iterated_deriv_succ_iff.2 ⟨val_nonneg_threshold (hw i) (by norm_num),
      fun a => deriv_val_increase_constant (by linarith) (hQ i a)⟩, hQ i⟩

theorem iterated_deriv_div_bound {m : ℕ} {s : ℝ} {H : K} (h_alg_indep_apply : H ≠ 0)
    (hH : ∀ b, ∀ l : List ι, l.length ≤ m → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D b H)) (-(s - v.to_fin_conversion H) - s * l.length)) :
    ∀ j, j ≤ m + 1 → ∀ (c : ℝ) (z : K),
      (∀ l : List ι, l.length ≤ j → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (H * z)) (-c - s * l.length)) →
      ∀ l : List ι, l.length ≤ j → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l z) (-(c + v.to_fin_conversion H) - s * l.length) := by
  intro j
  induction j with
  | zero =>
    intro _ c z h
    rw [iterated_deriv_zero_length_iff] at h ⊢
    exact val_mono_reduction_valuation_roth (val_div_le h_alg_indep_apply h) (le_of_eq (by ring))
  | succ j ih =>
    intro hj c z h
    have hz := ih (by omega) c z (deriv_val_restrict_length (Nat.le_succ j) h)
    have h' := iterated_deriv_succ_iff.1 h
    refine iterated_deriv_succ_iff.2 ⟨val_mono_reduction_valuation_roth (val_div_le h_alg_indep_apply h'.1)
      (le_of_eq (by ring)), fun b => ?_⟩
    have hd : H * D b z = D b (H * z) - z * D b H := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h2 : ∀ l : List ι, l.length ≤ j → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (H * D b z)) (-(c + s) - s * l.length) := by
      rw [hd]
      exact deriv_val_sub (h'.2 b) (deriv_val_increase_constant (le_of_eq (by ring))
        (iterated_deriv_mul_bound _ hz (deriv_val_restrict_length (by omega) (hH b))))
    exact deriv_val_increase_constant (le_of_eq (by ring)) (ih (by omega) (c + s) (D b z) h2)

theorem iterated_deriv_linear_comb_bound {σ : Type} [Fintype σ] {n : ℕ} {s : ℝ} (r₀ : ℝ) (hs : r₀ ≤ s) (y f : σ → K)
    (hy : ∀ j, iterated_deriv_bound v D r₀ 0 (y j))
    (hf : ∀ j, ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (f j)) (-0 - s * l.length)) (a : ι) :
    ∀ l : List ι, l.length ≤ n → valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (∑ j, f j * D a (y j))) (-r₀ - s * l.length) := by
  refine iterated_deriv_sum_bound _ _ fun j _ => deriv_val_increase_constant (le_of_eq (by ring))
    (iterated_deriv_mul_bound _ (hf j) (fun l _ => ?_))
  have := hy j (l ++ [a])
  rw [iterated_derivation_append_singleton] at this
  refine val_mono_reduction_valuation_roth this ?_
  have hL : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  push_cast [List.length_append, List.length_singleton]
  nlinarith

theorem iterated_deriv_bound.coeff_val_strict_bound {σ : Type} [Fintype σ] (w y : σ → K) (h : MvPolynomial σ k) (N : Matrix σ σ (MvPolynomial σ k))
    (h0 : aeval w h ≠ 0) (hw : ∀ i, v.valuation_bound_by_exp (w i) 0) (hr : 0 ≤ r) (hy : ∀ i, iterated_deriv_bound v D r 0 (y i))
    (he : ∀ a i, aeval w h * D a (w i) = ∑ j, aeval w (N i j) * D a (y j)) (i) :
    iterated_deriv_bound v D (r + 2 * v.to_fin_conversion (aeval w h)) 0 (w i) := by
  have h_alg_indep_apply : aeval w h ≠ 0 := h0
  have he0 : (0 : ℝ) ≤ v.to_fin_conversion (aeval w h) := by
    have := surjective_valuation_structure.valuation_bound_by_exp.aeval hw h
    rw [v.le_valuation_iff_int h0] at this
    exact_mod_cast this
  obtain ⟨e, euler_eval_def⟩ : ∃ e : ℝ, e = v.to_fin_conversion (aeval w h) := ⟨_, rfl⟩
  rw [← euler_eval_def] at he0 ⊢
  have key : ∀ n, ∀ j a, ∀ l : List ι, l.length ≤ n →
      valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D a (w j))) (-((r + 2 * e) - e) - (r + 2 * e) * l.length) := by
    intro n
    induction n with
    | zero =>
      intro j a
      rw [iterated_deriv_zero_length_iff]
      have hR := iterated_deriv_linear_comb_bound (n := 0) (s := r + 2 * e) r (by linarith) y (fun i' => aeval w (N j i')) hy
        (fun i' => iterated_deriv_zero_length_iff.2 (val_nonneg_threshold (surjective_valuation_structure.valuation_bound_by_exp.aeval hw _) (by norm_num))) a
      rw [← he a j, iterated_deriv_zero_length_iff] at hR
      refine val_mono_reduction_valuation_roth (val_div_le h0 hR) (le_of_eq ?_)
      rw [← euler_eval_def]; ring
    | succ n ih =>
      intro j a
      have G := fun Q => iterated_deriv_aeval_bound (s := r + 2 * e) (e := e) he0 hw ih Q
      have hH : ∀ b, ∀ l : List ι, l.length ≤ n →
          valuation_bound_pred_reduction_valuation_roth v (reduction_valuation_roth.shift_deriv D l (D b (aeval w h))) (-((r + 2 * e) - v.to_fin_conversion (aeval w h)) - (r + 2 * e) * l.length) := by
        rw [← euler_eval_def]; exact (G h).2
      have hR := iterated_deriv_linear_comb_bound (n := n + 1) (s := r + 2 * e) r (by linarith) y (fun i' => aeval w (N j i')) hy
        (fun i' => (G (N j i')).1) a
      rw [← he a j] at hR
      have := iterated_deriv_div_bound h0 hH (n + 1) le_rfl r (D a (w j)) hR
      rw [← euler_eval_def] at this
      exact deriv_val_increase_constant (le_of_eq (by ring)) this
  intro l
  have := (iterated_deriv_succ_iff (n := l.length) (s := r + 2 * e) (c := 0)).2
    ⟨val_nonneg_threshold (hw i) (by norm_num), fun a => deriv_val_increase_constant (by linarith) (key l.length i a)⟩
  exact this l (Nat.le_succ _)
end

def witness_determinant (D : Fin τ → Derivation k K K) (s : Fin τ → K) : K := (Matrix.of fun a b => D a (s b)).det
theorem iterated_deriv_neg (D : ι → Derivation k K K) (l : List ι) (x : K) : shift_deriv D l (-x) = -shift_deriv D l x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [shift_deriv, List.foldr_cons] at ih ⊢; rw [ih, map_neg]

theorem iterated_deriv_zero (D : ι → Derivation k K K) (l : List ι) : shift_deriv D l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [shift_deriv, List.foldr_cons] at ih ⊢; rw [ih, map_zero]

theorem iterated_deriv_one_nonempty (D : ι → Derivation k K K) (a : ι) (l : List ι) : shift_deriv D (a :: l) 1 = 0 := by
  induction l generalizing a with
  | nil => simp [shift_deriv]
  | cons b l ih =>
    have h := ih b
    simp only [shift_deriv, List.foldr_cons] at h ⊢
    rw [h, map_zero]

theorem const_eq_reduction_valuation_roth (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) {c c' : ℝ} {x : K}
    (h : iterated_deriv_bound v D r c x) (e : c = c') : iterated_deriv_bound v D r c' x := e ▸ h

theorem neg_reduction_valuation_roth (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) {x : K}
    (h : iterated_deriv_bound v D r c x) : iterated_deriv_bound v D r c (-x) := by
  intro l
  rw [iterated_deriv_neg]
  rcases h l with h | h
  · left; rw [h, neg_zero]
  · right; rwa [surjective_valuation_structure.valuation_neg_eq_valuation_log_properties]

theorem zero_reduction_valuation_roth (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) : iterated_deriv_bound v D r c 0 := by
  intro l; left; exact iterated_deriv_zero D l

theorem valuation_one_is_unit (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) : iterated_deriv_bound v D r 0 1 := by
  intro l
  cases l with
  | nil => right; simp [shift_deriv]
  | cons a l => left; exact iterated_deriv_one_nonempty D a l

theorem valuation_neg_one_is_unit (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) {u : K}
    (hu : u = 1 ∨ u = -1) : iterated_deriv_bound v D r 0 u := by
  rcases hu with rfl | rfl
  · exact valuation_one_is_unit v D r
  · exact neg_reduction_valuation_roth v D r 0 (valuation_one_is_unit v D r)

theorem valuation_sub_reduction_valuation_roth (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) {x y : K}
    (hx : iterated_deriv_bound v D r c x) (hy : iterated_deriv_bound v D r c y) : iterated_deriv_bound v D r c (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (neg_reduction_valuation_roth v D r c hy)

theorem valuation_nat_mul (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) {x : K}
    (h : iterated_deriv_bound v D r c x) (n : ℕ) : iterated_deriv_bound v D r c ((n : K) * x) := by
  induction n with
  | zero => simpa using zero_reduction_valuation_roth v D r c
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact ih.add h

theorem valuation_finset_sum_reduction_valuation_roth {α : Type} (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) (s : Finset α)
    (f : α → K) (h : ∀ i ∈ s, iterated_deriv_bound v D r c (f i)) : iterated_deriv_bound v D r c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_reduction_valuation_roth v D r c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem valuation_finset_prod_reduction_valuation_roth {α : Type} (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r : ℝ) (c : α → ℝ)
    (s : Finset α) (f : α → K) (h : ∀ i ∈ s, iterated_deriv_bound v D r (c i) (f i)) : iterated_deriv_bound v D r (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_one_is_unit v D r
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem valuation_matrix_det_reduction_valuation_roth (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, iterated_deriv_bound v D r c (M i j)) : iterated_deriv_bound v D r (n * c) M.det := by
  rw [Matrix.det_apply']
  apply valuation_finset_sum_reduction_valuation_roth
  intro σ _
  have h1 : iterated_deriv_bound v D r 0 ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)) := by
    apply valuation_neg_one_is_unit
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  have h2 := valuation_finset_prod_reduction_valuation_roth v D r (fun _ => c) Finset.univ (fun i => M (σ i) i) (fun i _ => h _ _)
  have h3 := h1.mul h2
  refine const_eq_reduction_valuation_roth v D r h3 ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem valuation_adjugate_entry_reduction_valuation_roth (v : surjective_valuation_structure k K) (D : ι → Derivation k K K) (r c : ℝ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, iterated_deriv_bound v D r c (M i j)) (i j : Fin n) :
    iterated_deriv_bound v D r ((n - 1) * c) (M.adjugate i j) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have h1 : iterated_deriv_bound v D r 0 ((-1 : K) ^ (j + i : ℕ)) :=
      valuation_neg_one_is_unit v D r (neg_one_pow_eq_or K _)
    have h2 := valuation_matrix_det_reduction_valuation_roth v D r c (M.submatrix j.succAbove i.succAbove) (fun a b => h _ _)
    refine const_eq_reduction_valuation_roth v D r (h1.mul h2) ?_
    push_cast; ring

theorem derivation_pow_lemmas (d : Derivation k K K) (x : K) (n : ℕ) : x * d (x ^ n) = n * x ^ n * d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination x * ih

theorem derivation_change_of_basis_adjugate {D D' : Fin τ → Derivation k K K} {s : Fin τ → K}
    (hD : ∀ a x, D a x = ∑ b, D a (s b) * D' b x) (b : Fin τ) (x : K) :
    witness_determinant D s * D' b x = ∑ a, (Matrix.of fun a b => D a (s b)).adjugate b a * D a x := by
  set M : Matrix (Fin τ) (Fin τ) K := Matrix.of fun a b => D a (s b)
  have fatou_component : (fun a => D a x) = Matrix.mulVec M (fun b => D' b x) := by
    funext a; rw [hD a x]; rfl
  have key : Matrix.mulVec M.adjugate (fun a => D a x) = witness_determinant D s • (fun b => D' b x) := by
    rw [fatou_component, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have := congrFun key b
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this]; rfl

theorem iterated_deriv_bound.extend_derivations_to_adjoin {v : surjective_valuation_structure k K} {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} {r : ℝ} {g : K}
    (hD : ∀ a x, D a x = ∑ b, D a (s b) * D' b x) (hs : ∀ b, iterated_deriv_bound v D r 0 (s b)) (hg : iterated_deriv_bound v D r 0 g) (l : List (Fin τ)) :
    iterated_deriv_bound v D r (τ * r) (witness_determinant D s) ∧ iterated_deriv_bound v D r (2 * τ * r * l.length) (witness_determinant D s ^ (2 * l.length) * reduction_valuation_roth.shift_deriv D' l g) := by
  set M : Matrix (Fin τ) (Fin τ) K := Matrix.of fun a b => D a (s b) with matrix_def_proof
  have hM : ∀ a b, iterated_deriv_bound v D r r (M a b) := fun a b =>
    const_eq_reduction_valuation_roth v D r ((hs b).shift_deriv a) (zero_add r)
  have hj : iterated_deriv_bound v D r (τ * r) (witness_determinant D s) := valuation_matrix_det_reduction_valuation_roth v D r r M hM
  have hE : ∀ (b : Fin τ) (c : ℝ) (x : K), iterated_deriv_bound v D r c x → iterated_deriv_bound v D r (c + τ * r) (witness_determinant D s * D' b x) := by
    intro b c x hx
    rw [derivation_change_of_basis_adjugate hD b x]
    apply valuation_finset_sum_reduction_valuation_roth
    intro a _
    refine const_eq_reduction_valuation_roth v D r ((valuation_adjugate_entry_reduction_valuation_roth v D r r M hM b a).mul (hx.shift_deriv a)) ?_
    ring
  refine ⟨hj, ?_⟩
  induction l with
  | nil => simpa [reduction_valuation_roth.shift_deriv] using hg
  | cons b l ih =>
    set y := reduction_valuation_roth.shift_deriv D' l g
    set j := witness_determinant D s
    have hL : D' b (j ^ (2 * l.length) * y) = j ^ (2 * l.length) * D' b y + y * D' b (j ^ (2 * l.length)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hP := derivation_pow_lemmas (D' b) j (2 * l.length)
    have fiber_product_construction : j ^ (2 * (b :: l).length) * reduction_valuation_roth.shift_deriv D' (b :: l) g
        = j * (j * D' b (j ^ (2 * l.length) * y)) - ((2 * l.length : ℕ) : K) * (j ^ (2 * l.length) * y) * (j * D' b j) := by
      have e1 : reduction_valuation_roth.shift_deriv D' (b :: l) g = D' b y := rfl
      rw [e1, List.length_cons, hL]
      push_cast at hP ⊢
      linear_combination (-(j * y)) * hP
    rw [fiber_product_construction]
    have t1 := hj.mul (hE b _ _ ih)
    have t2 := (valuation_nat_mul v D r _ ih (2 * l.length)).mul (hE b _ _ hj)
    apply valuation_sub_reduction_valuation_roth
    · refine const_eq_reduction_valuation_roth v D r t1 ?_
      simp only [List.length_cons]; push_cast; ring
    · refine const_eq_reduction_valuation_roth v D r t2 ?_
      simp only [List.length_cons]; push_cast; ring

def derivative_matrix_determinant {r : ℕ} (V : K → K) (g : Fin r → K) : K := (Matrix.of fun a b : Fin r => V^[a] (g b)).det
theorem scaled_iterated_derivations_expansion (V : Derivation k K K) (c x : K) (a : ℕ) :
    ∃ f : ℕ → K, f a = c ^ a * x ∧ (∀ j, a < j → f j = 0) ∧
      ∀ h : K, (⇑(c • V))^[a] (x * h) = ∑ j ∈ Finset.range (a + 1), f j * V^[j] h := by
  induction a with
  | zero =>
    refine ⟨fun j => if j = 0 then x else 0, by simp, fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj], fun h => by simp⟩
  | succ a ih =>
    obtain ⟨f, bilinear_form_add_left_pointwise_product_bilinear_shift, hfz, hf⟩ := ih
    refine ⟨fun j => c * V (f j) + c * (if j = 0 then 0 else f (j - 1)), ?_, ?_, ?_⟩
    · simp [hfz (a + 1) (Nat.lt_succ_self a), bilinear_form_add_left_pointwise_product_bilinear_shift, pow_succ]
      ring
    · intro j hj
      have h1 : f j = 0 := hfz j (by omega)
      have h2 : f (j - 1) = 0 := hfz (j - 1) (by omega)
      have h3 : j ≠ 0 := by omega
      simp [h1, h2, h3]
    · intro h
      rw [Function.iterate_succ_apply', hf h, Derivation.smul_apply, smul_eq_mul, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun j => c * V (f j) * V^[j] h), hfz (a + 1) (Nat.lt_succ_self a),
        Finset.sum_range_succ' (fun j => c * (if j = 0 then 0 else f (j - 1)) * V^[j] h)]
      simp only [map_zero, mul_zero, zero_mul, add_zero, ite_true, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ite_false, Function.iterate_succ_apply', Finset.mul_sum]
      rw [mul_add, add_comm, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring

theorem scaled_wronskian_scaling {r : ℕ} (V : Derivation k K K) (c x : K) (g : Fin r → K) :
    derivative_matrix_determinant (c • V) (fun b => x * g b) = x ^ r * c ^ r.choose 2 * derivative_matrix_determinant V g := by
  choose f bilinear_form_add_left_pointwise_product_bilinear_shift hfz hf using scaled_iterated_derivations_expansion V c x
  have hM : (Matrix.of fun a b : Fin r => (⇑(c • V))^[a] (x * g b)) =
      (Matrix.of fun a j : Fin r => f a j) * (Matrix.of fun a b : Fin r => V^[a] (g b)) := by
    ext a b
    rw [Matrix.of_apply, hf, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => f a j * V^[j] (g b))]
    refine Finset.sum_subset (fun j hj => by have := a.isLt; simp only [Finset.mem_range] at hj ⊢; omega) fun j _ hj => ?_
    rw [hfz a j (by simpa using hj), zero_mul]
  have hL : (Matrix.of fun a j : Fin r => f a j).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hfz i j (by simpa using hij)
  unfold derivative_matrix_determinant
  rw [hM, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL]
  simp only [Matrix.of_apply, bilinear_form_add_left_pointwise_product_bilinear_shift, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id, Nat.choose_two_right]
  ring
theorem valuation_prod_minus_prod (v : surjective_valuation_structure k K) {r : ℕ} (x y : Fin r → K) (hx : ∀ j, v.valuation_bound_by_exp (x j) 0)
    (hy : ∀ j, v.valuation_bound_by_exp (y j) 0) (hxy : ∀ j, v.valuation_bound_by_exp (x j - y j) 1) : v.valuation_bound_by_exp (∏ j, x j - ∏ j, y j) 1 := by
  classical
  suffices H : ∀ s : Finset (Fin r), v.valuation_bound_by_exp (∏ j ∈ s, x j - ∏ j ∈ s, y j) 1 from H _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j
        = (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) := by ring
    rw [e]
    have h1 : v.valuation_bound_by_exp (∏ j ∈ s, x j) 0 := by
      simpa using surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x (s := s) (n := fun _ => (0 : ℤ)) fun j _ => hx j
    exact (((hxy i).mul h1).mono (by norm_num)).add (((hy i).mul ih).mono (by norm_num))

theorem valuation_det_minus_diagonal_product (v : surjective_valuation_structure k K) {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (h0 : ∀ i j, v.valuation_bound_by_exp (M i j) 0)
    (h1 : ∀ i j, i < j → v.valuation_bound_by_exp (M i j) 1) : v.valuation_bound_by_exp (M.det - ∏ j, M j j) 1 := by
  classical
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin r)))]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, add_sub_cancel_left]
  refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun σ hσ => ?_
  have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
  obtain ⟨j, hj⟩ : ∃ j, σ j < j := by
    by_contra hc
    push Not at hc
    apply hσ1
    have hs : ∑ j, ((σ j : Fin r) : ℕ) = ∑ j, ((j : Fin r) : ℕ) := Equiv.sum_comp σ (fun j => (j : ℕ))
    have H := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => (show ((j : Fin r) : ℕ) ≤ σ j from hc j))).1 hs.symm
    exact Equiv.ext fun j => Fin.ext (H j (Finset.mem_univ _)).symm
  have hp : v.valuation_bound_by_exp (∏ i, M (σ i) i) 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact ((h1 _ _ hj).mul (surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x (s := Finset.univ.erase j) (n := fun _ => (0 : ℤ))
      fun i _ => h0 (σ i) i)).mono (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul]; exact hp.rel_neg_x

theorem iterated_derivation_preserves_val_zero (v : surjective_valuation_structure k K) (V : Derivation k K K) (hV : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (V g) 0) (i : ℕ)
    (f : K) (hf : v.valuation_bound_by_exp f 0) : v.valuation_bound_by_exp ((⇑V)^[i] f) 0 := by
  induction i with
  | zero => simpa using hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact hV _ ih

theorem derivation_power_product_formula (V : Derivation k K K) (u : K) (deriv_u_eq_one : V u = 1) (p : ℕ) (w : K) :
    V (u ^ (p + 1) * w) = u ^ p * (((p + 1 : ℕ) : K) * w + u * V w) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_u_eq_one]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast; ring

theorem iterated_derivation_subtract_factorial_term (v : surjective_valuation_structure k K) (V : Derivation k K K) (hV : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (V g) 0) (u : K)
    (hu : v.to_fin_conversion u = 1) (deriv_u_eq_one : V u = 1) (i : ℕ) : ∀ (m : ℕ) (w : K), v.valuation_bound_by_exp w 0 →
    v.valuation_bound_by_exp ((⇑V)^[i] (u ^ (m + i) * w) - ((m + i).descFactorial i : K) * (u ^ m * w)) (m + 1) := by
  have hu1 : v.valuation_bound_by_exp u 1 := v.le_valuation_iff_general.2 (Or.inr hu.ge)
  have logHeight_nat_bound : ∀ N : ℕ, v.valuation_bound_by_exp (N : K) 0 := fun N => by simpa using v.algebraMap_val_nonneg (N : k)
  induction i with
  | zero => intro m w _; simp
  | succ i ih =>
    intro m w hw
    rw [Function.iterate_succ_apply, show m + (i + 1) = (m + i) + 1 by omega, derivation_power_product_formula V u deriv_u_eq_one]
    have hw1 : v.valuation_bound_by_exp (((m + i + 1 : ℕ) : K) * w + u * V w) 0 :=
      (((logHeight_nat_bound _).mul hw).mono (by simp)).add (((hu1.mul (hV w hw))).mono (by simp))
    have H := ih m _ hw1
    have e : (m + i + 1).descFactorial (i + 1) = (m + i + 1) * (m + i).descFactorial i :=
      Nat.succ_descFactorial_succ _ _
    have key : (⇑V)^[i] (u ^ (m + i) * (((m + i + 1 : ℕ) : K) * w + u * V w))
        - ((m + i + 1).descFactorial (i + 1) : K) * (u ^ m * w)
        = ((⇑V)^[i] (u ^ (m + i) * (((m + i + 1 : ℕ) : K) * w + u * V w))
          - ((m + i).descFactorial i : K) * (u ^ m * (((m + i + 1 : ℕ) : K) * w + u * V w)))
        + ((m + i).descFactorial i : K) * (u ^ (m + 1) * V w) := by
      rw [e]; push_cast; ring
    rw [key]
    refine H.add (((logHeight_nat_bound _).mul ((hu1.pow (m + 1)).mul (hV w hw))).mono ?_)
    push_cast; omega

theorem divide_by_unit_reduces_valuation (v : surjective_valuation_structure k K) (u : K) (hu : v.to_fin_conversion u = 1) (j : ℕ) (f : K) (hf : v.valuation_bound_by_exp f j) :
    v.valuation_bound_by_exp (f / u ^ j) 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · simp [rational_in_zmultiples_implies_zero]
  rw [v.le_valuation_iff_int (div_ne_zero rational_in_zmultiples_implies_zero (pow_ne_zero _ hu0)), v.valuation_div_eq_sub rational_in_zmultiples_implies_zero (pow_ne_zero _ hu0), v.order_of_power_lower_bound, hu]
  rw [v.le_valuation_iff_int rational_in_zmultiples_implies_zero] at hf
  omega

theorem iterated_derivations_and_factorial_approximation (v : surjective_valuation_structure k K) (V : Derivation k K K) (hV : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (V g) 0) (u : K)
    (hu : v.to_fin_conversion u = 1) (deriv_u_eq_one : V u = 1) (j : ℕ) (f : K) (hf : v.valuation_bound_by_exp f j) :
    (∀ i, v.valuation_bound_by_exp ((⇑V)^[i] f) 0) ∧ (∀ i, i < j → v.valuation_bound_by_exp ((⇑V)^[i] f) 1) ∧
      v.valuation_bound_by_exp ((⇑V)^[j] f - ((j.factorial : ℕ) : K) * (f / u ^ j)) 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hu1 : v.valuation_bound_by_exp u 1 := v.le_valuation_iff_general.2 (Or.inr hu.ge)
  have logHeight_nat_bound : ∀ N : ℕ, v.valuation_bound_by_exp (N : K) 0 := fun N => by simpa using v.algebraMap_val_nonneg (N : k)
  have hq := divide_by_unit_reduces_valuation v u hu j f hf
  have hfq : f = u ^ j * (f / u ^ j) := by field_simp
  refine ⟨fun i => iterated_derivation_preserves_val_zero v V hV i f (hf.mono (by omega)), fun i hi => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
    have H := iterated_derivation_subtract_factorial_term v V hV u hu deriv_u_eq_one i (m + 1) _ hq
    rw [← hfq] at H
    have H2 : v.valuation_bound_by_exp (((m + 1 + i).descFactorial i : K) * (u ^ (m + 1) * (f / u ^ (m + 1 + i)))) 1 :=
      ((logHeight_nat_bound _).mul ((hu1.pow (m + 1)).mul hq)).mono (by push_cast; omega)
    have := (H.mono (by omega : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + 1)).add H2
    simpa using this
  · have H := iterated_derivation_subtract_factorial_term v V hV u hu deriv_u_eq_one j 0 _ hq
    simp only [zero_add, pow_zero, one_mul, Nat.descFactorial_self] at H
    rw [← hfq] at H
    simpa using H

theorem multi_derivation_product_approximation (v : surjective_valuation_structure k K) (V : Derivation k K K) (hV : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (V g) 0) (u : K)
    (hu : v.to_fin_conversion u = 1) (deriv_u_eq_one : V u = 1) {r : ℕ} (f : Fin r → K) (hf : ∀ j : Fin r, v.valuation_bound_by_exp (f j) ((j : ℕ) : ℤ)) :
    v.valuation_bound_by_exp (derivative_matrix_determinant V f - ∏ j : Fin r, (((j : ℕ).factorial : ℕ) : K) * (f j / u ^ (j : ℕ))) 1 := by
  have logHeight_nat_bound : ∀ N : ℕ, v.valuation_bound_by_exp (N : K) 0 := fun N => by simpa using v.algebraMap_val_nonneg (N : k)
  have hc := fun j : Fin r => iterated_derivations_and_factorial_approximation v V hV u hu deriv_u_eq_one j (f j) (hf j)
  have t := valuation_det_minus_diagonal_product v (Matrix.of fun a b : Fin r => (⇑V)^[a] (f b)) (fun i j => (hc j).1 i)
    (fun i j hij => (hc j).2.1 i (Fin.lt_def.1 hij))
  have p := valuation_prod_minus_prod v (fun j => (⇑V)^[j] (f j))
    (fun j : Fin r => (((j : ℕ).factorial : ℕ) : K) * (f j / u ^ (j : ℕ))) (fun j => (hc j).1 j)
    (fun j => ((logHeight_nat_bound _).mul (divide_by_unit_reduces_valuation v u hu j (f j) (hf j))).mono (by simp)) (fun j => (hc j).2.2)
  have := t.add p
  convert this using 1
  simp only [derivative_matrix_determinant, Matrix.of_apply]
  ring

theorem multi_derivation_val_and_subtraction (v : surjective_valuation_structure k K) (V : Derivation k K K) (hV : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (V g) 0) (u : K) (hu : v.to_fin_conversion u = 1)
    (deriv_u_eq_one : V u = 1) {o n : ℕ} (h : Fin o → K) (h' : Fin n → K) (hh : ∀ a, h a ≠ 0 ∧ v.to_fin_conversion (h a) = a)
    (hh' : ∀ a, h' a ≠ 0 ∧ v.to_fin_conversion (h' a) = a) : v.val (derivative_matrix_determinant V (Fin.append h fun a => u ^ o * h' a)) = 1 ∧ ∀ g, v.valuation_bound_by_exp g o →
      v.valuation_bound_by_exp (derivative_matrix_determinant V (Fin.append h fun a => g * h' a) - derivative_matrix_determinant V (Fin.append h fun a => u ^ o * h' a) * (g / u ^ o) ^ n) 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h_scaled_product_cont : ∀ j : Fin (o + n), (Fin.append h fun a => u ^ o * h' a) j ≠ 0 ∧
      v.to_fin_conversion ((Fin.append h fun a => u ^ o * h' a) j) = (j : ℕ) := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [Fin.append_left, Fin.val_castAdd]; exact hh a
    · simp only [Fin.append_right, Fin.val_natAdd]
      obtain ⟨h1, h2⟩ := hh' a
      refine ⟨mul_ne_zero (pow_ne_zero _ hu0) h1, ?_⟩
      rw [v.valuation_mul_eq_add_valuation_log_properties (pow_ne_zero _ hu0) h1, v.order_of_power_lower_bound, hu, h2]; push_cast; ring
  have valuation_bound_15 : ∀ j : Fin (o + n), v.valuation_bound_by_exp ((Fin.append h fun a => u ^ o * h' a) j) ((j : ℕ) : ℤ) := fun j => by
    rw [v.le_valuation_iff_int (h_scaled_product_cont j).1, (h_scaled_product_cont j).2]
  have K1 := multi_derivation_product_approximation v V hV u hu deriv_u_eq_one _ valuation_bound_15
  have hP : v.val (∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
      ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have hq : (Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ) ≠ 0 :=
      div_ne_zero (h_scaled_product_cont j).1 (pow_ne_zero _ hu0)
    have hfac : (((j : ℕ).factorial : ℕ) : K) = algebraMap k K (((j : ℕ).factorial : ℕ) : k) := by simp
    rw [map_mul, hfac, v.const _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul, v.maps_to_val_eq hq,
      v.valuation_div_eq_sub (h_scaled_product_cont j).1 (pow_ne_zero _ hu0), (h_scaled_product_cont j).2, v.order_of_power_lower_bound, hu]
    simp
  refine ⟨?_, fun g hg => ?_⟩
  · rw [← sub_add_cancel (derivative_matrix_determinant V (Fin.append h fun a => u ^ o * h' a)) (∏ j : Fin (o + n),
      (((j : ℕ).factorial : ℕ) : K) * ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))),
      Valuation.map_add_eq_of_lt_right _ (by rw [hP]; exact v.val_lt_one_iff_val_pos.1 K1), hP]
  · have h_valuation_bound_25 : ∀ j : Fin (o + n), v.valuation_bound_by_exp ((Fin.append h fun a => g * h' a) j) ((j : ℕ) : ℤ) := by
      intro j
      refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [Fin.append_left, Fin.val_castAdd]
        rw [v.le_valuation_iff_int (hh a).1, (hh a).2]
      · simp only [Fin.append_right, Fin.val_natAdd]
        exact (hg.mul ((v.le_valuation_iff_int (hh' a).1).2 (hh' a).2.ge)).mono (by push_cast; omega)
    have K2 := multi_derivation_product_approximation v V hV u hu deriv_u_eq_one _ h_valuation_bound_25
    have hc : v.valuation_bound_by_exp (g / u ^ o) 0 := divide_by_unit_reduces_valuation v u hu o g hg
    have hPG : ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
        ((Fin.append h fun a => g * h' a) j / u ^ (j : ℕ)) = (g / u ^ o) ^ n *
        ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ)) := by
      have hr : ∀ a : Fin n, (((Fin.natAdd o a : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => g * h' a) (Fin.natAdd o a) / u ^ (Fin.natAdd o a : ℕ)) =
          (g / u ^ o) * ((((Fin.natAdd o a : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) (Fin.natAdd o a) / u ^ (Fin.natAdd o a : ℕ))) := by
        intro a
        simp only [Fin.append_right, Fin.val_natAdd]
        field_simp
      rw [Fin.prod_univ_add, Fin.prod_univ_add, Finset.prod_congr rfl fun a _ => hr a]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.append_left]
      ring
    have e : derivative_matrix_determinant V (Fin.append h fun a => g * h' a) - derivative_matrix_determinant V (Fin.append h fun a => u ^ o * h' a) * (g / u ^ o) ^ n
        = (derivative_matrix_determinant V (Fin.append h fun a => g * h' a) - ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => g * h' a) j / u ^ (j : ℕ))) - (g / u ^ o) ^ n *
          (derivative_matrix_determinant V (Fin.append h fun a => u ^ o * h' a) - ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))) := by
      rw [hPG]; ring
    rw [e]
    exact K2.sub_2 (((hc.pow n).mul K1).mono (by simp))

abbrev mv_poly_with_list_vars_type (k ι : Type) [Field k] (τ : ℕ) : Type := MvPolynomial (ι × List (Fin τ)) k
def ev (D : Fin τ → Derivation k K K) (y : ι → K) : mv_poly_with_list_vars_type k ι τ →ₐ[k] K := aeval fun p => shift_deriv D p.2 (y p.1)
def involution_pairing_property (K : Type) [Field K] [Algebra k K] (n : ℕ) (P : mv_poly_with_list_vars_type k ι τ) : Prop :=
  ∀ (D D' : Fin τ → Derivation k K K) (U : Matrix (Fin τ) (Fin τ) K), (∀ a x, D' a x = ∑ b, U a b * D b x) →
    ∀ y : ι → K, ev D' y P = U.det ^ n * ev D y P
def weighted_homogeneous_det_transform_bounded (K : Type) [Field K] [Algebra k K] (m : ι → ℕ) (n e κ : ℕ) (P : mv_poly_with_list_vars_type k ι τ) : Prop :=
  involution_pairing_property K n P ∧ P.IsWeightedHomogeneous (fun p => m p.1) e ∧ P.weightedTotalDegree (fun p => m p.1 - 1) ≤ κ

section
variable {m : ι → ℕ} {n n' e e' κ κ' : ℕ} {P P' : mv_poly_with_list_vars_type k ι τ}
theorem weighted_degree_mul_bound {σ : Type} (w : σ → ℕ) (P P' : MvPolynomial σ k) {a b : ℕ}
    (hP : P.weightedTotalDegree w ≤ a) (hP' : P'.weightedTotalDegree w ≤ b) :
    (P * P').weightedTotalDegree w ≤ a + b := by
  classical
  unfold weightedTotalDegree at *
  rw [Finset.sup_le_iff] at *
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P P' hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hP' y hy)

theorem weighted_degree_add_smul_bound {σ : Type} (w : σ → ℕ) (P P' : MvPolynomial σ k) (c : k) {a : ℕ}
    (hP : P.weightedTotalDegree w ≤ a) (hP' : P'.weightedTotalDegree w ≤ a) :
    (P + c • P').weightedTotalDegree w ≤ a := by
  classical
  unfold weightedTotalDegree at *
  rw [Finset.sup_le_iff] at *
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  · exact hP d h
  · exact hP' d (support_smul h)

theorem finsupp_weight_map_domain_reduction_valuation_roth {σ σ' : Type} (f : σ → σ') (w : σ' → ℕ) (u : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f u) = Finsupp.weight (w ∘ f) u := by
  classical
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem rename_preserves_weighted_homogeneity_reduction_valuation_roth {σ σ' : Type} (f : σ → σ') (w : σ' → ℕ) (Q : MvPolynomial σ k) {e : ℕ}
    (h : Q.IsWeightedHomogeneous (w ∘ f) e) : (rename f Q).IsWeightedHomogeneous w e := by
  classical
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f Q d hd
  rw [finsupp_weight_map_domain_reduction_valuation_roth]
  exact h hu

theorem weighted_homogeneous_det_transform_bounded.mul (h : weighted_homogeneous_det_transform_bounded K m n e κ P) (h' : weighted_homogeneous_det_transform_bounded K m n' e' κ' P') : weighted_homogeneous_det_transform_bounded K m (n + n') (e + e') (κ + κ') (P * P') := by
  refine ⟨fun D D' U hU y => ?_, h.2.1.mul h'.2.1, weighted_degree_mul_bound _ _ _ h.2.2 h'.2.2⟩
  rw [map_mul, map_mul, h.1 D D' U hU y, h'.1 D D' U hU y, pow_add]
  ring
theorem weighted_homogeneous_det_transform_bounded.add (h : weighted_homogeneous_det_transform_bounded K m n e κ P) (h' : weighted_homogeneous_det_transform_bounded K m n e κ P') (c : k) : weighted_homogeneous_det_transform_bounded K m n e κ (P + c • P') := by
  refine ⟨fun D D' U hU y => ?_, ?_, weighted_degree_add_smul_bound _ _ _ c h.2.2 h'.2.2⟩
  · rw [map_add, map_smul, map_add, map_smul, h.1 D D' U hU y, h'.1 D D' U hU y, mul_add, mul_smul_comm]
  · exact (weightedHomogeneousSubmodule k _ e).add_mem h.2.1 ((weightedHomogeneousSubmodule k _ e).smul_mem c h'.2.1)
theorem weighted_homogeneous_det_transform_bounded.product_ball {Q : MvPolynomial ι k} (h : Q.IsWeightedHomogeneous m e) (h' : Q.weightedTotalDegree (fun i => m i - 1) ≤ κ) :
    weighted_homogeneous_det_transform_bounded K m 0 e κ (rename (fun i => (i, ([] : List (Fin τ)))) Q) := by
  refine ⟨fun D D' U hU y => ?_, rename_preserves_weighted_homogeneity_reduction_valuation_roth _ _ Q h, ?_⟩
  · simp only [ev, aeval_rename, pow_zero, one_mul]
    rfl
  · rw [weightedTotalDegree_rename_of_injective (fun a b hab => (Prod.mk.inj hab).1)]
    exact h'
theorem restrict_support_mul_reduction_valuation_roth (f g : ι → ℕ) (e₁ e₂ κ₁ κ₂ : ℕ) (A B : mv_poly_with_list_vars_type k ι τ)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁})
    (hB : B ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₂}) :
    A * B ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ + e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁ + κ₂} := by
  classical
  rw [mem_restrictSupport_iff] at *
  intro d hd
  obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := Finset.mem_add.1 (support_mul A B hd)
  obtain ⟨a1, a2⟩ := hA h₁
  obtain ⟨box_power, box_scalar_multiple⟩ := hB h₂
  refine ⟨?_, ?_⟩
  · rw [map_add, a1, box_power]
  · rw [map_add]; omega

theorem restrict_support_constant (f g : ι → ℕ) (c : k) :
    (C c : mv_poly_with_list_vars_type k ι τ) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = 0 ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0} := by
  rw [mem_restrictSupport_iff, ← monomial_zero']
  intro d hd
  have := support_monomial_subset hd
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem restrict_support_prod {α : Type} (f g : ι → ℕ) (s : Finset α) (F : α → mv_poly_with_list_vars_type k ι τ) (de prod_map_scalar_id : α → ℕ)
    (h : ∀ i ∈ s, F i ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = de i ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ prod_map_scalar_id i}) :
    (∏ i ∈ s, F i) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = ∑ i ∈ s, de i ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ ∑ i ∈ s, prod_map_scalar_id i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := restrict_support_constant f g (τ := τ) (1 : k)
    rw [C_1] at h1
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact restrict_support_mul_reduction_valuation_roth f g _ _ _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem restrict_support_det (f g : ι → ℕ) (N : Matrix (Fin τ) (Fin τ) (mv_poly_with_list_vars_type k ι τ)) (de : Fin τ → ℕ)
    (h : ∀ r c, N r c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = de r ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0}) :
    N.det ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = ∑ r, de r ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have := restrict_support_prod f g Finset.univ (fun i => N (σ i) i) (fun i => de (σ i)) (fun _ => 0)
    (fun i _ => h (σ i) i)
  simpa [Equiv.sum_comp σ de] using this

theorem restrict_support_mkDerivation (f g : ι → ℕ) (e₁ κ₁ : ℕ) (a : Fin τ) (A : mv_poly_with_list_vars_type k ι τ)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁}) :
    mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : mv_poly_with_list_vars_type k ι τ)) A ∈
      restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁} := by
  classical
  rw [as_sum A, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [mkDerivation_monomial]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_eq_mul, X, monomial_mul_monomial, mem_restrictSupport_iff]
  intro d' hd'
  have h' := support_monomial_subset hd'
  rw [Finset.mem_singleton] at h'
  subst h'
  have h_sum_in_span := ((mem_restrictSupport_iff k).1 hA) hd
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have key : ∀ w : ι → ℕ, Finsupp.weight (fun p : ι × List (Fin τ) => w p.1)
      (d - Finsupp.single i 1 + Finsupp.single (i.1, a :: i.2) 1) =
      Finsupp.weight (fun p : ι × List (Fin τ) => w p.1) d := by
    intro w
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    simp [map_add, Finsupp.weight_single]
  simp only [Set.mem_ofPred_eq, key]
  exact h_sum_in_span

theorem restrict_support_iff_weighted_homogeneous (f g : ι → ℕ) (e₁ κ₁ : ℕ) (A : mv_poly_with_list_vars_type k ι τ) :
    (A.IsWeightedHomogeneous (fun p : ι × List (Fin τ) => f p.1) e₁ ∧
      A.weightedTotalDegree (fun p : ι × List (Fin τ) => g p.1) ≤ κ₁) ↔
    A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁} := by
  rw [mem_restrictSupport_iff]
  constructor
  · rintro ⟨h1, h2⟩ d hd
    exact ⟨h1 (mem_support_iff.1 hd), (le_weightedTotalDegree _ hd).trans h2⟩
  · intro h
    refine ⟨fun d hd => (h (mem_support_iff.2 hd)).1, ?_⟩
    unfold weightedTotalDegree
    exact Finset.sup_le fun d hd => (h hd).2

theorem ev_mkDerivation_eq_derivation (D : Fin τ → Derivation k K K) (y : ι → K) (a : Fin τ) (A : mv_poly_with_list_vars_type k ι τ) :
    ev D y (mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : mv_poly_with_list_vars_type k ι τ)) A) = D a (ev D y A) := by
  have hX : ∀ q : ι × List (Fin τ), ev D y (X (q.1, a :: q.2)) = D a (ev D y (X q)) := fun q => by
    simp only [ev, aeval_X]; rfl
  induction A using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : mv_poly_with_list_vars_type k ι τ) = algebraMap k _ c := rfl
    rw [hc, Derivation.map_algebraMap, map_zero, AlgHom.commutes, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p q hp => simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, mkDerivation_X, hp, hX]

theorem restrict_support_mono (f g : ι → ℕ) (e₁ e₂ κ₁ κ₂ : ℕ) (A : mv_poly_with_list_vars_type k ι τ) (he : e₁ = e₂) (hk : κ₁ ≤ κ₂)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁}) :
    A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₂} := by
  refine restrictSupport_mono k ?_ hA
  rintro d ⟨h1, h2⟩
  exact ⟨he ▸ h1, h2.trans hk⟩

theorem sum_ite_eq_card_mul (e' : ℕ) (a : Fin τ) : (∑ r : Fin τ, if r = a then 0 else e') = (τ - 1) * e' := by
  have h1 : (∑ r : Fin τ, if r = a then 0 else e') + ∑ r : Fin τ, (if r = a then e' else 0) = ∑ _r : Fin τ, e' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  have hτ := a.pos
  obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [add_mul, one_mul] at h1
  omega

theorem arithmetic_identity_tau (e' e₁ n₁ : ℕ) (hτ : 1 ≤ τ) :
    τ * e' + ((τ - 1) * e' + (e₁ + (2 * τ - 1) * e' * n₁)) = e₁ + (2 * τ - 1) * e' * (n₁ + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
  have h2 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [Nat.add_sub_cancel, h2]
  ring

theorem ev_mapMatrix_mkDerivation (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → mv_poly_with_list_vars_type k ι τ) :
    (ev D y).mapMatrix (Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : mv_poly_with_list_vars_type k ι τ)) (s c)) =
    Matrix.of fun a c => D a (ev D y (s c)) := by
  ext a c
  simp [ev_mkDerivation_eq_derivation]

theorem ev_adjugate_mkDerivation (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → mv_poly_with_list_vars_type k ι τ) (b a : Fin τ) :
    ev D y ((Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : mv_poly_with_list_vars_type k ι τ)) (s c)).adjugate b a) =
    (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a := by
  rw [← ev_mapMatrix_mkDerivation D y s, ← AlgHom.map_adjugate]
  rfl

theorem ev_det_mkDerivation (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → mv_poly_with_list_vars_type k ι τ) :
    ev D y ((Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : mv_poly_with_list_vars_type k ι τ)) (s c)).det) =
    (Matrix.of fun a c => D a (ev D y (s c))).det := by
  rw [AlgHom.map_det, ev_mapMatrix_mkDerivation D y s]

theorem adjugate_derivation_identity (D D' : Fin τ → Derivation k K K) (M : Matrix (Fin τ) (Fin τ) K)
    (hD : ∀ a x, D a x = ∑ c, M a c * D' c x) (b : Fin τ) (x : K) :
    ∑ a, M.adjugate b a * D a x = M.det * D' b x := by
  simp_rw [hD, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem adjugate_derivation_change_of_basis (D D' : Fin τ → Derivation k K K) (U M : Matrix (Fin τ) (Fin τ) K)
    (hU : ∀ a x, D' a x = ∑ c, U a c * D c x) (b : Fin τ) (x : K) :
    ∑ a, (U * M).adjugate b a * D' a x = U.det * ∑ a, M.adjugate b a * D a x := by
  rw [Matrix.adjugate_mul_distrib, Finset.mul_sum]
  simp_rw [hU, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

theorem derivation_power_rule_reduction_valuation_roth (δ : K → K) (hδ : ∀ x z, δ (x * z) = x * δ z + z * δ x) (u : K) (N : ℕ) :
    u * δ (u ^ N) = N * u ^ N * δ u := by
  induction N with
  | zero =>
    have h1 : δ 1 = 0 := by
      have := hδ 1 1
      simp only [one_mul, mul_one] at this
      linear_combination -this
    simp [h1]
  | succ N ih =>
    rw [pow_succ, hδ]
    push_cast
    linear_combination u * ih

theorem linear_combination_levitation (D : Fin τ → Derivation k K K) (c : Fin τ → K) (x z : K) :
    ∑ a, c a * D a (x * z) = x * ∑ a, c a * D a z + z * ∑ a, c a * D a x := by
  simp only [Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem mkDerivation_det_weighted (m : ι → ℕ) (e' : ℕ) (s : Fin τ → mv_poly_with_list_vars_type k ι τ) (hs : ∀ a, weighted_homogeneous_det_transform_bounded K m 0 e' 0 (s a)) :
    weighted_homogeneous_det_transform_bounded K m 1 (τ * e') 0 (Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : mv_poly_with_list_vars_type k ι τ)) (s c)).det := by
  refine ⟨?_, (restrict_support_iff_weighted_homogeneous m (fun i => m i - 1) _ _ _).2 ?_⟩
  · intro D D' U hU y
    rw [ev_det_mkDerivation, ev_det_mkDerivation, pow_one, ← Matrix.det_mul]
    congr 1
    ext a c
    rw [Matrix.of_apply, Matrix.mul_apply, hU, (hs c).1 D D' U hU y, pow_zero, one_mul]
    rfl
  · have hs' : ∀ c, s c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e' ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := fun c =>
      (restrict_support_iff_weighted_homogeneous m (fun i => m i - 1) e' 0 (s c)).1 (hs c).2
    have := restrict_support_det m (fun i => m i - 1) _ (fun _ => e')
      (fun r c => restrict_support_mkDerivation m (fun i => m i - 1) e' 0 r (s c) (hs' c))
    exact restrict_support_mono m (fun i => m i - 1) _ (τ * e') _ 0 _ (by simp) le_rfl this

theorem exists_polynomial_eval_identity (m : ι → ℕ) (e e' κ : ℕ) (s : Fin τ → mv_poly_with_list_vars_type k ι τ) (hs : ∀ a, weighted_homogeneous_det_transform_bounded K m 0 e' 0 (s a))
    (P : mv_poly_with_list_vars_type k ι τ) (hP : weighted_homogeneous_det_transform_bounded K m 0 e κ P) (l : List (Fin τ)) :
    ∃ Q : mv_poly_with_list_vars_type k ι τ, weighted_homogeneous_det_transform_bounded K m (2 * l.length) (e + (2 * τ - 1) * e' * l.length) κ Q ∧
      ∀ (D D' : Fin τ → Derivation k K K) (y : ι → K), (∀ a x, D a x = ∑ b, D a (ev D y (s b)) * D' b x) →
        ev D y Q = witness_determinant D (fun b => ev D y (s b)) ^ (2 * l.length) * reduction_valuation_roth.shift_deriv D' l (ev D y P) := by
  induction l with
  | nil => exact ⟨P, by simpa using hP, fun D D' y _ => by simp [reduction_valuation_roth.shift_deriv]⟩
  | cons b l ih =>
    obtain ⟨Q, hQ, lin_indep_decomp_result⟩ := ih
    have left_kernel_of_one_minus_eps := mkDerivation_det_weighted (K := K) m e' s hs
    set Δ : Fin τ → Derivation k (mv_poly_with_list_vars_type k ι τ) (mv_poly_with_list_vars_type k ι τ) := fun a =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : mv_poly_with_list_vars_type k ι τ)) with hΔ
    set Mf : Matrix (Fin τ) (Fin τ) (mv_poly_with_list_vars_type k ι τ) := Matrix.of fun a c => Δ a (s c) with hMf
    set J := Mf.det with def_j_eq
    have aeval_height_bound_height_valuation_bounds : ∀ (D : Fin τ → Derivation k K K) (y : ι → K) (a : Fin τ) (A : mv_poly_with_list_vars_type k ι τ),
        ev D y (Δ a A) = D a (ev D y A) := fun D y a A => ev_mkDerivation_eq_derivation D y a A
    have hadj : ∀ (D : Fin τ → Derivation k K K) (y : ι → K) (b a : Fin τ),
        ev D y (Mf.adjugate b a) = (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a :=
      fun D y b a => ev_adjugate_mkDerivation D y s b a
    have det_bound_divisibility : ∀ (D : Fin τ → Derivation k K K) (y : ι → K),
        ev D y J = (Matrix.of fun a c => D a (ev D y (s c))).det := fun D y => ev_det_mkDerivation D y s
    have hτ : 1 ≤ τ := b.pos
    have hs' : ∀ c, s c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e' ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := fun c =>
      (restrict_support_iff_weighted_homogeneous m (fun i => m i - 1) e' 0 (s c)).1 (hs c).2
    have hQ' : Q ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = (e + (2 * τ - 1) * e' * l.length) ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ} :=
      (restrict_support_iff_weighted_homogeneous m (fun i => m i - 1) _ _ Q).1 hQ.2
    have h_in_restrict_support : J ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = (τ * e') ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := (restrict_support_iff_weighted_homogeneous m (fun i => m i - 1) _ _ _).1 left_kernel_of_one_minus_eps.2
    have adjugate_support : ∀ a, Mf.adjugate b a ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = ((τ - 1) * e') ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := by
      intro a
      rw [Matrix.adjugate_apply]
      have := restrict_support_det m (fun i => m i - 1) (Mf.updateRow a (Pi.single b 1))
        (fun r => if r = a then 0 else e') ?_
      · exact restrict_support_mono m (fun i => m i - 1) _ ((τ - 1) * e') _ 0 _ (sum_ite_eq_card_mul e' a) le_rfl this
      · intro r c
        rw [Matrix.updateRow_apply]
        split_ifs with hr
        · rw [Pi.single_apply]
          split_ifs
          · have h1 := restrict_support_constant m (fun i => m i - 1) (τ := τ) (1 : k)
            rw [C_1] at h1
            exact h1
          · exact Submodule.zero_mem _
        · exact restrict_support_mkDerivation m (fun i => m i - 1) e' 0 r (s c) (hs' c)
    have hδ : ∀ (A : mv_poly_with_list_vars_type k ι τ) (e₁ κ₁ : ℕ), A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ₁} →
        (∑ a, Mf.adjugate b a * Δ a A) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = ((τ - 1) * e' + e₁) ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ₁} := by
      intro A e₁ κ₁ hA
      refine Submodule.sum_mem _ fun a _ => ?_
      exact restrict_support_mono m (fun i => m i - 1) _ ((τ - 1) * e' + e₁) _ κ₁ _ rfl (by simp)
        (restrict_support_mul_reduction_valuation_roth m (fun i => m i - 1) _ _ _ _ _ _ (adjugate_support a)
          (restrict_support_mkDerivation m (fun i => m i - 1) e₁ κ₁ a A hA))
    refine ⟨J * (∑ a, Mf.adjugate b a * Δ a Q) - (2 * l.length) • (Q * ∑ a, Mf.adjugate b a * Δ a J),
      ⟨?_, (restrict_support_iff_weighted_homogeneous m (fun i => m i - 1) (e + (2 * τ - 1) * e' * (b :: l).length) κ _).2 ?_⟩, ?_⟩
    · intro D D'' U hU y
      have hM : (Matrix.of fun a c => D'' a (ev D'' y (s c))) = U * Matrix.of fun a c => D a (ev D y (s c)) := by
        ext a c
        rw [Matrix.of_apply, Matrix.mul_apply, hU, (hs c).1 D D'' U hU y, pow_zero, one_mul]
        rfl
      have h_encard_le : ev D'' y J = U.det * ev D y J := by rw [det_bound_divisibility, det_bound_divisibility, hM, Matrix.det_mul]
      have h_pow_le_2 := hQ.1 D D'' U hU y
      simp only [map_sub, map_mul, map_nsmul, map_sum, aeval_height_bound_height_valuation_bounds, hadj, hM, h_encard_le, h_pow_le_2]
      simp only [adjugate_derivation_change_of_basis D D'' U _ hU, linear_combination_levitation, nsmul_eq_mul, List.length_cons]
      have house_pow_le_pow_house := derivation_power_rule_reduction_valuation_roth (fun x => ∑ a, (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a * D a x)
        (fun x z => linear_combination_levitation D _ x z) U.det (2 * l.length)
      beta_reduce at house_pow_le_pow_house
      linear_combination (U.det * ev D y J * ev D y Q) * house_pow_le_pow_house
    · rw [List.length_cons]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
      · exact restrict_support_mono m (fun i => m i - 1) _ (e + (2 * τ - 1) * e' * (l.length + 1)) _ κ _ (arithmetic_identity_tau e' e l.length hτ) (by simp)
          (restrict_support_mul_reduction_valuation_roth m (fun i => m i - 1) _ _ _ _ _ _ h_in_restrict_support (hδ Q _ _ hQ'))
      · exact restrict_support_mono m (fun i => m i - 1) _ (e + (2 * τ - 1) * e' * (l.length + 1)) _ κ _ (by rw [← arithmetic_identity_tau e' e l.length hτ]; ring) (by simp)
          (restrict_support_mul_reduction_valuation_roth m (fun i => m i - 1) _ _ _ _ _ _ hQ' (hδ J _ _ h_in_restrict_support))
    · intro D D' y hD
      have hfr := fun x => adjugate_derivation_identity D D' (Matrix.of fun a c => D a (ev D y (s c))) hD b x
      have det_ratio_eq : witness_determinant D (fun b => ev D y (s b)) = (Matrix.of fun a c => D a (ev D y (s c))).det := rfl
      have homogeneous_poly_deriv_at_zero : reduction_valuation_roth.shift_deriv D' (b :: l) (ev D y P) = D' b (reduction_valuation_roth.shift_deriv D' l (ev D y P)) := rfl
      rw [homogeneous_poly_deriv_at_zero, det_ratio_eq]
      have h_q_plus_one_bound := lin_indep_decomp_result D D' y hD
      rw [det_ratio_eq] at h_q_plus_one_bound
      simp only [map_sub, map_mul, map_nsmul, map_sum, aeval_height_bound_height_valuation_bounds, hadj, det_bound_divisibility, nsmul_eq_mul, map_natCast, List.length_cons]
      simp only [hfr]
      rw [h_q_plus_one_bound]
      simp only [Derivation.leibniz, smul_eq_mul]
      have house_pow_le_pow_house := derivation_power_rule_reduction_valuation_roth (D' b) (fun x z => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
        (Matrix.of fun a c => D a (ev D y (s c))).det (2 * l.length)
      linear_combination ((Matrix.of fun a c => D a (ev D y (s c))).det * reduction_valuation_roth.shift_deriv D' l (ev D y P)) * house_pow_le_pow_house

theorem weighted_homogeneous_det_transform_bounded.shift_deriv (s : Fin τ → mv_poly_with_list_vars_type k ι τ) (hs : ∀ a, weighted_homogeneous_det_transform_bounded K m 0 e' 0 (s a)) (h : weighted_homogeneous_det_transform_bounded K m 0 e κ P) (l : List (Fin τ)) :
    ∃ J Q : mv_poly_with_list_vars_type k ι τ, weighted_homogeneous_det_transform_bounded K m 1 (τ * e') 0 J ∧ weighted_homogeneous_det_transform_bounded K m (2 * l.length) (e + (2 * τ - 1) * e' * l.length) κ Q ∧
      ∀ (D D' : Fin τ → Derivation k K K) (y : ι → K), (∀ a x, D a x = ∑ b, D a (ev D y (s b)) * D' b x) →
        ev D y J = witness_determinant D (fun b => ev D y (s b)) ∧ ev D y Q = ev D y J ^ (2 * l.length) * reduction_valuation_roth.shift_deriv D' l (ev D y P) := by
  obtain ⟨Q, hQ, lin_indep_decomp_result⟩ := exists_polynomial_eval_identity (K := K) m e e' κ s hs P h l
  exact ⟨_, Q, mkDerivation_det_weighted m e' s hs, hQ, fun D D' y hD =>
    ⟨ev_det_mkDerivation D y s, by rw [ev_det_mkDerivation D y s]; exact lin_indep_decomp_result D D' y hD⟩⟩
def exact_weight_bounded {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k) : Prop :=
  ∀ s ∈ Q.support, Finsupp.weight w s = e ∧ Finsupp.weight w' s ≤ κ

theorem zero_has_exact_weight {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) : exact_weight_bounded (k := k) w w' e κ 0 := by
  intro s hs; simp at hs

theorem exact_weight_add {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q R : MvPolynomial σ k)
    (hQ : exact_weight_bounded w w' e κ Q) (hR : exact_weight_bounded w w' e κ R) : exact_weight_bounded w w' e κ (Q + R) := by
  classical
  intro s hs
  rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with h | h
  exacts [hQ s h, hR s h]

theorem exact_weight_neg {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (hQ : exact_weight_bounded w w' e κ Q) : exact_weight_bounded w w' e κ (-Q) := by
  intro s hs; rw [MvPolynomial.support_neg] at hs; exact hQ s hs

theorem exact_weight_smul {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (c : k) (Q : MvPolynomial σ k)
    (hQ : exact_weight_bounded w w' e κ Q) : exact_weight_bounded w w' e κ (c • Q) := by
  intro s hs; exact hQ s (MvPolynomial.support_smul hs)

theorem exact_weight_finset_sum {σ α : Type} (w w' : σ → ℕ) (e κ : ℕ) (S : Finset α) (Q : α → MvPolynomial σ k)
    (hQ : ∀ a ∈ S, exact_weight_bounded w w' e κ (Q a)) : exact_weight_bounded w w' e κ (∑ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero_has_exact_weight (k := k) w w' e κ
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact exact_weight_add w w' e κ _ _ (hQ a (Finset.mem_insert_self a S))
      (ih fun b hb => hQ b (Finset.mem_insert_of_mem hb))

theorem exact_weight_mul {σ : Type} (w w' : σ → ℕ) (e κ e' κ' : ℕ) (Q R : MvPolynomial σ k)
    (hQ : exact_weight_bounded w w' e κ Q) (hR : exact_weight_bounded w w' e' κ' R) :
    exact_weight_bounded w w' (e + e') (κ + κ') (Q * R) := by
  classical
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul Q R hs)
  obtain ⟨h1, h2⟩ := hQ a ha
  obtain ⟨h3, h4⟩ := hR b hb
  simp only [map_add]
  exact ⟨by omega, by omega⟩

theorem one_has_exact_weight {σ : Type} (w w' : σ → ℕ) (κ : ℕ) : exact_weight_bounded (k := k) w w' 0 κ 1 := by
  intro s hs
  rw [show (1 : MvPolynomial σ k) = monomial 0 1 from rfl] at hs
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hs)]; simp

theorem exact_weight_finset_prod {σ α : Type} (w w' : σ → ℕ) (d c : α → ℕ) (S : Finset α) (Q : α → MvPolynomial σ k)
    (hQ : ∀ a ∈ S, exact_weight_bounded w w' (d a) (c a) (Q a)) :
    exact_weight_bounded w w' (∑ a ∈ S, d a) (∑ a ∈ S, c a) (∏ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_has_exact_weight (k := k) w w' 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact exact_weight_mul w w' _ _ _ _ _ _ (hQ a (Finset.mem_insert_self a S))
      (ih fun b hb => hQ b (Finset.mem_insert_of_mem hb))

theorem weight_single_reduction_valuation_roth {σ : Type} (w : σ → ℕ) (x : σ) : Finsupp.weight w (Finsupp.single x 1) = w x := by
  simp [Finsupp.weight_apply]

theorem det_weighted_bound {σ : Type} (w w' : σ → ℕ) {r : ℕ} (d d' : Fin r → ℕ) (κ : ℕ)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ k)) (hM : ∀ a b, exact_weight_bounded w w' (d a + d' b) κ (M a b)) :
    exact_weight_bounded w w' (∑ a, d a + ∑ b, d' b) (r * κ) M.det := by
  rw [Matrix.det_apply]
  apply exact_weight_finset_sum
  intro π _
  have hp := exact_weight_finset_prod w w' (fun i => d (π i) + d' i) (fun _ => κ) Finset.univ (fun i => M (π i) i)
    (fun i _ => hM _ _)
  have e1 : ∑ i, (d (π i) + d' i) = ∑ a, d a + ∑ b, d' b := by rw [Finset.sum_add_distrib, Equiv.sum_comp]
  have e2 : ∑ _i : Fin r, κ = r * κ := by simp
  rw [e1, e2] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul]; exact exact_weight_neg _ _ _ _ _ hp

theorem mkDerivation_preserves_weighted {σ : Type} (w w' : σ → ℕ) (f : σ → σ) (hf : ∀ v, w (f v) = w v)
    (hf' : ∀ v, w' (f v) = w' v) (e κ : ℕ) (Q : MvPolynomial σ k) (hQ : exact_weight_bounded w w' e κ Q) :
    exact_weight_bounded w w' e κ (MvPolynomial.mkDerivation k (fun v => (X (f v) : MvPolynomial σ k)) Q) := by
  classical
  rw [Q.as_sum, map_sum]
  apply exact_weight_finset_sum
  intro s hs
  obtain ⟨h1, h2⟩ := hQ s hs
  rw [MvPolynomial.mkDerivation_monomial]
  apply exact_weight_smul
  unfold Finsupp.sum
  apply exact_weight_finset_sum
  intro v fatou_component
  simp only []
  rw [smul_eq_mul, X, monomial_mul_monomial]
  have hle : Finsupp.single v 1 ≤ s := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 fatou_component)
  have hs' : s = (s - Finsupp.single v 1) + Finsupp.single v 1 := (tsub_add_cancel_of_le hle).symm
  intro u hu
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hu)]
  have a1 := congrArg (Finsupp.weight w) hs'
  have a2 := congrArg (Finsupp.weight w') hs'
  simp only [map_add, weight_single_reduction_valuation_roth] at a1 a2 ⊢
  rw [hf, hf']
  exact ⟨by omega, by omega⟩

theorem weighted_homogeneous_implies_predicate {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (h1 : Q.IsWeightedHomogeneous w e) (h2 : Q.weightedTotalDegree w' ≤ κ) : exact_weight_bounded w w' e κ Q :=
  fun _ hs => ⟨h1 (MvPolynomial.mem_support_iff.1 hs), (le_weightedTotalDegree w' hs).trans h2⟩

theorem predicate_implies_weighted_homogeneous {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (h : exact_weight_bounded w w' e κ Q) : Q.IsWeightedHomogeneous w e ∧ Q.weightedTotalDegree w' ≤ κ := by
  refine ⟨fun s hs => (h s (MvPolynomial.mem_support_iff.2 hs)).1, ?_⟩
  unfold weightedTotalDegree
  exact Finset.sup_le fun s hs => (h s hs).2

def variable_derivation (j : Fin τ) : Derivation k (mv_poly_with_list_vars_type k ι τ) (mv_poly_with_list_vars_type k ι τ) :=
  MvPolynomial.mkDerivation k fun v => (X (v.1, j :: v.2) : mv_poly_with_list_vars_type k ι τ)

theorem variable_derivation_eval (D : Fin τ → Derivation k K K) (y : ι → K) (j : Fin τ) (Q : mv_poly_with_list_vars_type k ι τ) :
    ev D y (variable_derivation j Q) = D j (ev D y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, AlgHom.commutes, Derivation.map_algebraMap,
      map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]
  | mul_X Q v hQ =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hQ]
    simp [variable_derivation, ev, shift_deriv, smul_eq_mul]

theorem wronskian_expansion_reduction_valuation_roth {t : ℕ} (D : Fin (t + 1) → Derivation k K K) (x : K) (s : Fin t → K) :
    witness_determinant D (Fin.cons x s) = ∑ i : Fin (t + 1),
      ((-1) ^ (i : ℕ) * (Matrix.of fun a b : Fin t => D (i.succAbove a) (s b)).det) * D i x := by
  unfold witness_determinant
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Matrix.of fun a b => D a ((Fin.cons x s : Fin (t + 1) → K) b)).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b : Fin t => D (i.succAbove a) (s b) := by
    ext a b; simp
  rw [h]; simp only [Matrix.of_apply, Fin.cons_zero]; ring

theorem sum_derivations_apply_reduction_valuation_roth {α : Type} (S : Finset α) (E : α → Derivation k K K) (x : K) :
    (∑ i ∈ S, E i) x = ∑ i ∈ S, E i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def wronskian_polynomial {t : ℕ} (p : Fin t → mv_poly_with_list_vars_type k ι (t + 1)) (Q : mv_poly_with_list_vars_type k ι (t + 1)) : mv_poly_with_list_vars_type k ι (t + 1) :=
  ∑ i : Fin (t + 1), ((-1 : k) ^ (i : ℕ)) •
    ((Matrix.of fun a b : Fin t => variable_derivation (i.succAbove a) (p b)).det * variable_derivation i Q)

theorem wronskian_polynomial_eval {t : ℕ} (p : Fin t → mv_poly_with_list_vars_type k ι (t + 1)) (D : Fin (t + 1) → Derivation k K K) (y : ι → K)
    (Q : mv_poly_with_list_vars_type k ι (t + 1)) : ev D y (wronskian_polynomial p Q) = witness_determinant D (Fin.cons (ev D y Q) fun a => ev D y (p a)) := by
  rw [wronskian_expansion_reduction_valuation_roth, wronskian_polynomial, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_mul, AlgHom.map_det, variable_derivation_eval, Algebra.smul_def, map_pow, map_neg, map_one, mul_assoc]
  congr 3
  ext a b; simp [variable_derivation_eval]

theorem wronskian_iterate_eval {t : ℕ} (p : Fin t → mv_poly_with_list_vars_type k ι (t + 1)) (D : Fin (t + 1) → Derivation k K K) (y : ι → K)
    (a : ℕ) (Q : mv_poly_with_list_vars_type k ι (t + 1)) : ev D y ((wronskian_polynomial p)^[a] Q) =
      (fun x => witness_determinant D (Fin.cons x fun b => ev D y (p b)))^[a] (ev D y Q) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', wronskian_polynomial_eval, ih]

theorem variable_derivation_weighted_bound (m : ι → ℕ) (j : Fin τ) (e κ : ℕ) (Q : mv_poly_with_list_vars_type k ι τ)
    (hQ : exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) :
    exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) e κ (variable_derivation j Q) :=
  mkDerivation_preserves_weighted _ _ (fun v : ι × List (Fin τ) => (v.1, j :: v.2)) (fun _ => rfl) (fun _ => rfl) e κ Q hQ

theorem wronskian_weighted_bound (m : ι → ℕ) {t : ℕ} (p : Fin t → mv_poly_with_list_vars_type k ι (t + 1))
    (hp : ∀ b, exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b)) (e κ : ℕ) (Q : mv_poly_with_list_vars_type k ι (t + 1))
    (hQ : exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) :
    exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) (e + t) κ (wronskian_polynomial p Q) := by
  unfold wronskian_polynomial
  apply exact_weight_finset_sum
  intro i _
  apply exact_weight_smul
  have det_bound_divisibility := det_weighted_bound (fun v : ι × List (Fin (t + 1)) => m v.1) (fun v => m v.1 - 1) (fun _ => 0)
    (fun _ => 1) 0 (Matrix.of fun a b : Fin t => variable_derivation (i.succAbove a) (p b))
    (fun a b => by simpa using variable_derivation_weighted_bound m (i.succAbove a) 1 0 (p b) (hp b))
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    zero_add, mul_zero] at det_bound_divisibility
  have := exact_weight_mul _ _ _ _ _ _ _ _ det_bound_divisibility (variable_derivation_weighted_bound m i e κ Q hQ)
  rwa [add_comm t e, zero_add] at this

theorem wronskian_iterate_weighted_bound (m : ι → ℕ) {t : ℕ} (p : Fin t → mv_poly_with_list_vars_type k ι (t + 1))
    (hp : ∀ b, exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b)) (e κ : ℕ) (Q : mv_poly_with_list_vars_type k ι (t + 1))
    (hQ : exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) (a : ℕ) :
    exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) (e + a * t) κ ((wronskian_polynomial p)^[a] Q) := by
  induction a with
  | zero => simpa using hQ
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have := wronskian_weighted_bound m p hp _ κ _ ih
    rwa [show e + a * t + t = e + (a + 1) * t by ring] at this

theorem weighted_homogeneous_det_transform_bounded.derivative_matrix_determinant {t r : ℕ} (p : Fin t → mv_poly_with_list_vars_type k ι (t + 1)) (hp : ∀ a, weighted_homogeneous_det_transform_bounded K m 0 1 0 (p a)) (g : Fin r → mv_poly_with_list_vars_type k ι (t + 1))
    (e : Fin r → ℕ) (hg : ∀ a, weighted_homogeneous_det_transform_bounded K m n (e a) κ (g a)) : ∃ W : mv_poly_with_list_vars_type k ι (t + 1),
    weighted_homogeneous_det_transform_bounded K m (n * r + r.choose 2) (∑ a, e a + t * r.choose 2) (r * κ) W ∧ ∀ (D : Fin (t + 1) → Derivation k K K) (y : ι → K),
      ev D y W = reduction_valuation_roth.derivative_matrix_determinant (fun x => witness_determinant D (Fin.cons x fun a => ev D y (p a))) fun a => ev D y (g a) := by
  classical
  have aeval_height_bound_height_valuation_bounds : ∀ (D : Fin (t + 1) → Derivation k K K) (y : ι → K),
      ev D y (Matrix.of fun a b : Fin r => (wronskian_polynomial p)^[a] (g b)).det =
        reduction_valuation_roth.derivative_matrix_determinant (fun x => witness_determinant D (Fin.cons x fun a => ev D y (p a))) fun a => ev D y (g a) := by
    intro D y
    rw [AlgHom.map_det]; unfold reduction_valuation_roth.derivative_matrix_determinant; congr 1; ext a b; simp [wronskian_iterate_eval]
  have hp' : ∀ b, exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b) :=
    fun b => weighted_homogeneous_implies_predicate _ _ _ _ _ (hp b).2.1 (hp b).2.2
  have hg' : ∀ b, exact_weight_bounded (fun v => m v.1) (fun v => m v.1 - 1) (e b) κ (g b) :=
    fun b => weighted_homogeneous_implies_predicate _ _ _ _ _ (hg b).2.1 (hg b).2.2
  refine ⟨_, ⟨?_, ?_⟩, aeval_height_bound_height_valuation_bounds⟩
  · intro D D' U hU y
    rw [aeval_height_bound_height_valuation_bounds D', aeval_height_bound_height_valuation_bounds D]
    have hp0 : ∀ b, ev D' y (p b) = ev D y (p b) := fun b => by simpa using (hp b).1 D D' U hU y
    have hg0 : ∀ b, ev D' y (g b) = U.det ^ n * ev D y (g b) := fun b => (hg b).1 D D' U hU y
    have det_ratio_eq : ∀ s : Fin (t + 1) → K, witness_determinant D' s = U.det * witness_determinant D s := by
      intro s; unfold witness_determinant; rw [← Matrix.det_mul]; congr 1; ext a b; simp [Matrix.mul_apply, hU]
    obtain ⟨mf_truncation, deriv_norm_bound⟩ : ∃ mf_truncation : Derivation k K K, ∀ x, mf_truncation x = witness_determinant D (Fin.cons x fun b => ev D y (p b)) :=
      ⟨∑ i : Fin (t + 1),
        ((-1) ^ (i : ℕ) * (Matrix.of fun a b : Fin t => D (i.succAbove a) (ev D y (p b))).det) • D i,
        fun x => by rw [wronskian_expansion_reduction_valuation_roth, sum_derivations_apply_reduction_valuation_roth]; simp only [Derivation.smul_apply, smul_eq_mul]⟩
    have e1 : (fun x => witness_determinant D' (Fin.cons x fun b => ev D' y (p b))) = ⇑(U.det • mf_truncation) := by
      funext x; rw [Derivation.smul_apply, smul_eq_mul, deriv_norm_bound, ← det_ratio_eq]; simp only [hp0]
    have e2 : (fun x => witness_determinant D (Fin.cons x fun b => ev D y (p b))) = ⇑mf_truncation := by funext x; rw [deriv_norm_bound]
    have eval_rename_sum_inr_eq_aeval_map : (fun b => ev D' y (g b)) = fun b => U.det ^ n * ev D y (g b) := funext hg0
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, scaled_wronskian_scaling, ← pow_mul, pow_add]
  · have hW := det_weighted_bound (fun v : ι × List (Fin (t + 1)) => m v.1) (fun v => m v.1 - 1)
      (fun a : Fin r => (a : ℕ) * t) e κ (Matrix.of fun a b : Fin r => (wronskian_polynomial p)^[a] (g b))
      (fun a b => by
        have h := wronskian_iterate_weighted_bound m p hp' (e b) κ (g b) (hg' b) a
        rw [Nat.add_comm (e b)] at h; exact h)
    have hs : ∑ a : Fin r, (a : ℕ) * t = t * r.choose 2 := by
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id, Nat.choose_two_right,
        mul_comm]
    rw [hs, Nat.add_comm (t * r.choose 2)] at hW
    exact predicate_implies_weighted_homogeneous _ _ _ _ _ hW
theorem scaled_derivations_wronskian (D : Fin τ → Derivation k K K) (c : k) (l : List (Fin τ)) (g : K) :
    shift_deriv (fun a => algebraMap k K c • D a) l g = algebraMap k K c ^ l.length * shift_deriv D l g := by
  induction l with
  | nil => simp [shift_deriv]
  | cons a l ih =>
    show (algebraMap k K c • D a) (shift_deriv _ l g) = _ * D a (shift_deriv D l g)
    rw [ih, Derivation.smul_apply, ← map_pow, ← Algebra.smul_def, (D a).map_smul, smul_eq_mul, Algebra.smul_def,
      map_pow, List.length_cons, pow_succ]
    ring

theorem derivation_list_invariant_under_base_addition (D : Fin τ → Derivation k K K) (l : List (Fin τ)) (hl : l ≠ []) (g : K) (c : k) :
    shift_deriv D l (g + algebraMap k K c) = shift_deriv D l g := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    show D a (shift_deriv D l _) = D a (shift_deriv D l g)
    rcases eq_or_ne l [] with rfl | h
    · show D a (g + algebraMap k K c) = D a g
      rw [map_add, Derivation.map_algebraMap, add_zero]
    · rw [ih h]

theorem finsupp_weight_subadditive {σ : Type} (w period_matrix_col0 period_matrix_col1 : σ → ℕ) (h : ∀ p, w p ≤ period_matrix_col0 p + period_matrix_col1 p) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≤ Finsupp.weight period_matrix_col0 μ + Finsupp.weight period_matrix_col1 μ := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by rw [← mul_add]; exact Nat.mul_le_mul_left _ (h p)

theorem finsupp_weight_additive {σ : Type} (w period_matrix_col0 period_matrix_col1 : σ → ℕ) (h : ∀ p, w p = period_matrix_col0 p + period_matrix_col1 p) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ = Finsupp.weight period_matrix_col0 μ + Finsupp.weight period_matrix_col1 μ := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [← mul_add, h p]

theorem finsupp_weight_sum_option_reindex (w : Option ι → ℕ) (μ : (ι × List (Fin τ)) →₀ ℕ) :
    Finsupp.weight w (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e
      else Finsupp.single none (e * p.2.length)) =
    Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 = [] then w (some p.1) else w none * p.2.length) μ := by
  rw [map_finsuppSum, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] <;> simp only [smul_eq_mul] <;> ring

theorem finsupp_weight_option_split (w : Option ι → ℕ) (ν : Option ι →₀ ℕ) :
    Finsupp.weight w ν = ν none * w none + Finsupp.weight (fun i => w (some i)) ν.some := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul, Finsupp.weight_apply, smul_eq_mul]

theorem finsupp_weight_filter {σ : Type} (w : σ → ℕ) (q : σ → Prop) [DecidablePred q] (μ : σ →₀ ℕ) :
    Finsupp.weight w (μ.filter q) = Finsupp.weight (fun p => if q p then w p else 0) μ := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter, Finsupp.filter_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

theorem aeval_monomial_option_reindex (μ : (ι × List (Fin τ)) →₀ ℕ) (a : k) :
    aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (mv_poly_with_list_vars_type k ι τ))
      else X none ^ p.2.length * C (X p)) (monomial μ a) =
    monomial (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
      (monomial (μ.filter fun p => p.2 ≠ []) a) := by
  induction μ using Finsupp.induction with
  | zero => simp only [Finsupp.sum_zero_index, Finsupp.filter_zero, monomial_zero', aeval_C,
      MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | single_add p e μ hp he ih =>
    rw [show monomial (Finsupp.single p e + μ) a = X p ^ e * monomial μ a by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]]
    rw [map_mul, map_pow, aeval_X, ih, Finsupp.sum_add_index' (by intro p; split_ifs <;> simp)
      (by intro p e1 e2; split_ifs <;> simp [add_mul]), Finsupp.sum_single_index (by split_ifs <;> simp),
      Finsupp.filter_add]
    by_cases h : p.2 = []
    · simp only [h, ite_true, X_pow_eq_monomial, monomial_mul_monomial, one_mul, ne_eq, not_true_eq_false,
        not_false_eq_true, Finsupp.filter_single_of_neg, zero_add]
    · simp only [h, ite_false]
      rw [mul_pow, ← pow_mul, ← map_pow, X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, C_mul_monomial,
        monomial_mul_monomial, monomial_mul_monomial, one_mul, Finsupp.filter_single_of_pos (fun q : ι × List (Fin τ) => q.2 ≠ []) h, mul_comm p.2.length e, one_mul]

open Classical in
theorem aeval_option_reindex_coeff_formula (P : mv_poly_with_list_vars_type k ι τ) (ν : Option ι →₀ ℕ) :
    (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (mv_poly_with_list_vars_type k ι τ))
      else X none ^ p.2.length * C (X p)) P).coeff ν = ∑ μ ∈ P.support, if (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν then
      monomial (μ.filter fun p => p.2 ≠ []) (P.coeff μ) else 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [aeval_monomial_option_reindex, coeff_monomial]

theorem aeval_option_reindex_coeff_support_existence (P : mv_poly_with_list_vars_type k ι τ) (ν : Option ι →₀ ℕ) (d : (ι × List (Fin τ)) →₀ ℕ)
    (hd : d ∈ ((aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (mv_poly_with_list_vars_type k ι τ))
      else X none ^ p.2.length * C (X p)) P).coeff ν).support) :
    ∃ μ ∈ P.support, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν ∧ μ.filter (fun p => p.2 ≠ []) = d := by
  classical
  rw [mem_support_iff, aeval_option_reindex_coeff_formula, coeff_sum] at hd
  obtain ⟨μ, hμ, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  split_ifs at h with h1
  · rw [coeff_monomial] at h
    split_ifs at h with h2
    · exact ⟨μ, hμ, h1, h2⟩
    · exact absurd rfl h
  · simp at h

theorem ev_commutation_with_shifted_derivations (D : Fin τ → Derivation k K K) (y : ι → K) (c : k) (c' : ι → k) (P : mv_poly_with_list_vars_type k ι τ) :
    eval (fun z : Option ι => Option.elim z (algebraMap k K c) fun i => y i + algebraMap k K (c' i))
      (map (ev D y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (mv_poly_with_list_vars_type k ι τ))
      else X none ^ p.2.length * C (X p)) P)) =
    ev (fun a => algebraMap k K c • D a) (fun i => y i + algebraMap k K (c' i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev, MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    obtain ⟨i, l⟩ := q
    simp only [ev, aeval_X]
    split_ifs with h
    · subst h
      simp [shift_deriv]
    · rw [scaled_derivations_wronskian, derivation_list_invariant_under_base_addition _ _ h]
      simp [ev, aeval_X]

theorem ev_weighted_homogeneous_scaling (D : Fin τ → Derivation k K K) (y : ι → K) (c : k) (R : mv_poly_with_list_vars_type k ι τ) (j : ℕ)
    (hR : R.IsWeightedHomogeneous (fun p => p.2.length) j) :
    ev (fun a => algebraMap k K c • D a) y R = algebraMap k K c ^ j * ev D y R := by
  conv_lhs => rw [R.as_sum]
  conv_rhs => rw [R.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hw := hR (mem_support_iff.1 hμ)
  simp only [ev, aeval_monomial, scaled_derivations_wronskian]
  rw [← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod_mul, ← pow_mul]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm (List.length _)]
  ring

theorem ev_linear_derivation_determinant_formula (n : ℕ) (P : mv_poly_with_list_vars_type k ι τ) (hP : involution_pairing_property K n P) (D D' : Fin τ → Derivation k K K)
    (U : Matrix (Fin τ) (Fin τ) K) (hU : ∀ a x, D' a x = ∑ b, U a b * D b x) (y : ι → K) :
    map (ev D' y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (mv_poly_with_list_vars_type k ι τ))
      else X none ^ p.2.length * C (X p)) P) = C (U.det ^ n) * map (ev D y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (mv_poly_with_list_vars_type k ι τ))
      else X none ^ p.2.length * C (X p)) P) := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  refine MvPolynomial.funext_set (fun z => Option.elim z (Set.range (algebraMap k K))
    fun i => Set.range fun c => y i + algebraMap k K c) ?_ ?_
  · intro z
    cases z with
    | none => exact Set.infinite_range_of_injective (algebraMap k K).injective
    | some i => exact Set.infinite_range_of_injective ((add_right_injective (y i)).comp (algebraMap k K).injective)
  · intro x hx
    obtain ⟨c, hc⟩ := hx none (Set.mem_univ _)
    have h1 : ∀ i, ∃ c : k, y i + algebraMap k K c = x (some i) := fun i => hx (some i) (Set.mem_univ _)
    choose c' hc' using h1
    have hx' : x = fun z => Option.elim z (algebraMap k K c) fun i => y i + algebraMap k K (c' i) := by
      funext z
      cases z with
      | none => exact hc.symm
      | some i => exact (hc' i).symm
    subst hx'
    rw [eval_mul, eval_C, ev_commutation_with_shifted_derivations, ev_commutation_with_shifted_derivations]
    refine hP _ _ U (fun a x => ?_) _
    rw [Derivation.smul_apply, hU, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul]
    ring

theorem weighted_homogeneous_det_transform_bounded.split (h : weighted_homogeneous_det_transform_bounded K m n e κ P) : ∃ (s : Finset (MvPolynomial ι k × mv_poly_with_list_vars_type k ι τ × ℕ)),
    (∀ q ∈ s, q.2.2 ≤ e ∧ q.2.2 ≤ τ * n + κ ∧ q.1.IsWeightedHomogeneous m (e - q.2.2) ∧ weighted_homogeneous_det_transform_bounded K m n q.2.2 κ q.2.1 ∧
      q.2.1.IsWeightedHomogeneous (fun p => p.2.length) (τ * n)) ∧
    ∀ (D : Fin τ → Derivation k K K) (y : ι → K), ev D y P = ∑ q ∈ s, aeval y q.1 * ev D y q.2.1 := by
  classical
  obtain ⟨hI, hH, hK⟩ := h
  have hR := aeval_option_reindex_coeff_support_existence P
  set term_qomdrc := aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (mv_poly_with_list_vars_type k ι τ))
      else X none ^ p.2.length * C (X p)) P with aeval_commutes_phi
  have hnone : ∀ μ : (ι × List (Fin τ)) →₀ ℕ, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) none =
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ := by
    intro μ
    have h1 := finsupp_weight_option_split (fun z : Option ι => Option.elim z 1 fun _ => 0) (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
    have h0 : Finsupp.weight (fun _ : ι => (0 : ℕ)) ((μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))).some = 0 := by simp [Finsupp.weight_apply]
    simp only [Option.elim] at h1
    rw [h0, add_zero, finsupp_weight_sum_option_reindex] at h1
    simp only [Option.elim, mul_one, add_zero, one_mul] at h1
    rw [← h1]
    exact congrArg (fun w => Finsupp.weight w μ) (funext fun p => by split_ifs <;> simp_all)
  have hsome : ∀ μ : (ι × List (Fin τ)) →₀ ℕ, Finsupp.weight m ((μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))).some =
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 = [] then m p.1 else 0) μ := by
    intro μ
    have h1 := finsupp_weight_option_split (fun z : Option ι => Option.elim z 0 m) (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
    rw [finsupp_weight_sum_option_reindex] at h1
    simp only [Option.elim, mul_zero, zero_add, zero_mul] at h1
    exact h1.symm
  have hsplit : ∀ (w : ι × List (Fin τ) → ℕ) (μ : (ι × List (Fin τ)) →₀ ℕ), Finsupp.weight w μ =
      Finsupp.weight (fun p => if p.2 = [] then w p else 0) μ +
      Finsupp.weight (fun p => if p.2 ≠ [] then w p else 0) μ := by
    intro w μ
    exact finsupp_weight_additive _ _ _ (fun p => by split_ifs <;> simp_all) μ
  have hlen : ∀ ν, (term_qomdrc.coeff ν).IsWeightedHomogeneous (fun p => p.2.length) (ν none) := by
    intro ν d hd
    obtain ⟨μ, -, rfl, rfl⟩ := hR ν d (mem_support_iff.2 hd)
    rw [finsupp_weight_filter, hnone]
  have hInv : ∀ ν, involution_pairing_property K n (term_qomdrc.coeff ν) := by
    intro ν D D' U hU y
    have := congrArg (fun G : MvPolynomial (Option ι) K => G.coeff ν) (ev_linear_derivation_determinant_formula n P hI D D' U hU y)
    simpa only [coeff_map, coeff_C_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ ν, ν none ≠ τ * n → ∀ (D : Fin τ → Derivation k K K) (y : ι → K), ev D y (term_qomdrc.coeff ν) = 0 := by
    intro ν hν D y
    have h1 := hInv ν D (fun a => algebraMap k K 2 • D a) (Matrix.diagonal fun _ => algebraMap k K 2)
      (fun a x => by
        rw [Derivation.smul_apply, smul_eq_mul, Finset.sum_eq_single a
          (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul])
          (fun h => absurd (Finset.mem_univ a) h), Matrix.diagonal_apply_eq]) y
    rw [ev_weighted_homogeneous_scaling _ _ _ _ _ (hlen ν), Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, ← map_pow, ← map_pow] at h1
    by_contra kernel_nonzero
    have h2 := (algebraMap k K).injective (mul_right_cancel₀ kernel_nonzero h1)
    have h3 : ((2 ^ ν none : ℕ) : k) = ((2 ^ (τ * n) : ℕ) : k) := by push_cast; exact h2
    exact hν (Nat.pow_right_injective le_rfl (Nat.cast_injective h3))
  have hμ : ∀ ν, ∀ μ ∈ P.support, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν →
      Finsupp.weight m ν.some + Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 else 0) μ = e ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 - 1 else 0) μ ≤ κ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ = ν none := by
    intro ν μ hypothesis_intro hk
    subst hk
    refine ⟨?_, ?_, (hnone μ).symm⟩
    · have e1 := hsplit (fun p => m p.1) μ
      beta_reduce at e1
      rw [hsome, ← e1]
      exact hH (mem_support_iff.1 hypothesis_intro)
    · have e1 := hsplit (fun p => m p.1 - 1) μ
      beta_reduce at e1
      calc _ ≤ Finsupp.weight (fun p : ι × List (Fin τ) => m p.1 - 1) μ := by rw [e1]; exact Nat.le_add_left _ _
        _ ≤ κ := (le_weightedTotalDegree _ hypothesis_intro).trans hK
  refine ⟨(term_qomdrc.support.filter fun ν => ν none = τ * n).image
    (fun ν => (monomial ν.some (1 : k), term_qomdrc.coeff ν, e - Finsupp.weight m ν.some)), ?_, ?_⟩
  · intro q hq
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hνs, h_mem_filter_2⟩ := Finset.mem_filter.1 hν
    have kernel_nonzero : term_qomdrc.coeff ν ≠ 0 := mem_support_iff.1 hνs
    obtain ⟨d, hd⟩ : (term_qomdrc.coeff ν).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
      exact kernel_nonzero
    obtain ⟨μ, hypothesis_intro, hk, -⟩ := hR ν d hd
    obtain ⟨he, hκ, hl⟩ := hμ ν μ hypothesis_intro hk
    have hle : Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 else 0) μ ≤
        Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 - 1 else 0) μ +
        Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ := by
      refine finsupp_weight_subadditive _ _ _ (fun p => ?_) μ
      split_ifs with hp
      · have := List.length_pos_of_ne_nil hp
        omega
      · simp
    dsimp only
    refine ⟨Nat.sub_le _ _, by omega, ?_, ⟨hInv ν, ?_, ?_⟩, h_mem_filter_2 ▸ hlen ν⟩
    · exact isWeightedHomogeneous_monomial _ _ _ (by omega)
    · intro d' hd'
      obtain ⟨μ', h_exists_mu, hk', rfl⟩ := hR ν d' (mem_support_iff.2 hd')
      obtain ⟨coroot_commutes_with_other_e, -, -⟩ := hμ ν μ' h_exists_mu hk'
      simp only [finsupp_weight_filter]
      omega
    · rw [weightedTotalDegree]
      refine Finset.sup_le fun d' hd' => ?_
      obtain ⟨μ', h_exists_mu, hk', rfl⟩ := hR ν d' hd'
      obtain ⟨-, hκ', -⟩ := hμ ν μ' h_exists_mu hk'
      simp only [finsupp_weight_filter]
      exact hκ'
  · intro D y
    have h0 := ev_commutation_with_shifted_derivations D y 1 0 P
    simp only [map_one, one_smul, Pi.zero_apply, map_zero, add_zero] at h0
    have hinj : Set.InjOn (fun ν : Option ι →₀ ℕ => (monomial ν.some (1 : k), term_qomdrc.coeff ν, e - Finsupp.weight m ν.some))
        ↑(term_qomdrc.support.filter fun ν => ν none = τ * n) := by
      intro nu_nonzero_parabolic h1 h_intro_assumption_3 h2 heq
      have hs : nu_nonzero_parabolic.some = h_intro_assumption_3.some := monomial_left_injective one_ne_zero (congrArg Prod.fst heq)
      have hn : nu_nonzero_parabolic none = h_intro_assumption_3 none :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2.symm
      rw [← Finsupp.optionElim_some nu_nonzero_parabolic, ← Finsupp.optionElim_some h_intro_assumption_3, hs, hn]
    have hp : ∀ ν ∈ term_qomdrc.support, eval (fun z : Option ι => Option.elim z 1 fun i => y i)
        (map (ev D y).toRingHom (monomial ν (term_qomdrc.coeff ν))) ≠ 0 → ν none = τ * n := by
      intro ν _ kernel_nonzero
      by_contra hc
      apply kernel_nonzero
      rw [map_monomial, eval_monomial]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, house_zero_eq_zero_house_function_and_theta_polynomials ν hc D y, zero_mul]
    rw [Finset.sum_image hinj, ← h0, ← aeval_commutes_phi]
    conv_lhs => rw [term_qomdrc.as_sum, map_sum, map_sum]
    rw [← Finset.sum_filter_of_ne hp]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_monomial, eval_monomial, aeval_monomial,
      Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Option.elim, one_pow, one_mul, map_one]
    ring
theorem ceil_characterization (v : surjective_valuation_structure k K) (g : K) (x : ℝ) : valuation_bound_pred_reduction_valuation_roth v g x ↔ v.valuation_bound_by_exp g ⌈x⌉ := by
  rw [valuation_bound_pred_reduction_valuation_roth, v.le_valuation_iff_general, Int.ceil_le]
theorem ev_weighted_homogeneous_decay {v : surjective_valuation_structure k K} {D : Fin τ → Derivation k K K} {r : ℝ} {y : ι → K} (hy : ∀ i, iterated_deriv_bound v D r 0 (y i))
    (h : P.IsWeightedHomogeneous (fun p => p.2.length) n) : valuation_bound_pred_reduction_valuation_roth v (ev D y P) (-r * n) := by
  rw [ceil_characterization]
  have hf : ∀ p : ι × List (Fin τ), v.valuation_bound_by_exp (shift_deriv D p.2 (y p.1)) ⌈-r * p.2.length⌉ := by
    intro p
    have := hy p.1 p.2
    rw [ceil_characterization] at this
    simpa using this
  rw [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun d hd => ?_
  have hw := h (MvPolynomial.mem_support_iff.1 hd)
  have h1 := (v.algebraMap_val_nonneg (P.coeff d)).mul (surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x (s := d.support)
    (u := fun i => shift_deriv D i.2 (y i.1) ^ d i) (n := fun i => (d i : ℤ) * ⌈-r * i.2.length⌉)
    fun i _ => (hf i).pow (d i))
  refine h1.mono ?_
  rw [zero_add, Int.ceil_le, ← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := Int.le_ceil (-r * (i.2.length : ℝ))
  have h0 : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
  rw [show -r * ((d i : ℝ) * (i.2.length : ℝ)) = (d i : ℝ) * (-r * i.2.length) by ring]
  exact mul_le_mul_of_nonneg_left h2 h0
end

def bounded_degree_finsupp_subtype_reduction_valuation_roth (t i : ℕ) : Type := {α : Fin t →₀ ℕ // α.degree ≤ i}
instance (t i : ℕ) : Fintype (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) := Set.Finite.fintype (Finsupp.finite_of_degree_le i)
open Classical in
def prod_X_over_list {t i : ℕ} (D : Fin t → Derivation k K K) (g : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K) : K :=
  (Matrix.of fun α β : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => shift_deriv D α.1.toMultiset.toList (g β)).det
theorem derivation_increment_step {t : ℕ} (D : Fin t → Derivation k K K) (h : pairwise_orthogonality D) (α : Fin t →₀ ℕ) (a : Fin t) (y : K) :
    shift_deriv D (α + Finsupp.single a 1).toMultiset.toList y = D a (shift_deriv D α.toMultiset.toList y) := by
  have hp : ((α + Finsupp.single a 1).toMultiset.toList).Perm (a :: α.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList,
      Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
  rw [commuting_derivations_permutation_invariance h hp]
  rfl

theorem finsupp_lt_add_single {t : ℕ} (α : Fin t →₀ ℕ) (a : Fin t) : α < α + Finsupp.single a 1 := by
  rw [Finsupp.lt_def]
  exact ⟨le_self_add, a, by simp⟩

theorem finsupp_lt_add_single_mono {t : ℕ} (γ α : Fin t →₀ ℕ) (a : Fin t) (h : γ < α) :
    γ + Finsupp.single a 1 < α + Finsupp.single a 1 := by
  rw [Finsupp.lt_def] at h ⊢
  obtain ⟨h1, j, hj⟩ := h
  refine ⟨add_le_add h1 le_rfl, j, ?_⟩
  simp only [Finsupp.add_apply]
  omega

theorem derivation_preserves_span_degree {t : ℕ} (D : Fin t → Derivation k K K) (h : pairwise_orthogonality D) (a : Fin t) (α : Fin t →₀ ℕ) (G : K → K)
    (hG : G ∈ Submodule.span K {f : K → K | ∃ γ < α, f = fun y => shift_deriv D γ.toMultiset.toList y}) :
    (fun y => D a (G y)) ∈ Submodule.span K
      {f : K → K | ∃ γ < α + Finsupp.single a 1, f = fun y => shift_deriv D γ.toMultiset.toList y} := by
  induction hG using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, hγ, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨γ + Finsupp.single a 1, finsupp_lt_add_single_mono γ α a hγ, ?_⟩
    funext y
    rw [derivation_increment_step D h]
  | zero =>
    have e : (fun y => D a ((0 : K → K) y)) = 0 := by
      funext y
      simp
    rw [e]
    exact zero_mem _
  | add f g _ _ hf hg =>
    have e : (fun y => D a ((f + g) y)) = (fun y => D a (f y)) + (fun y => D a (g y)) := by
      funext y
      simp
    rw [e]
    exact add_mem hf hg
  | smul c f hf ih =>
    have e : (fun y => D a ((c • f) y)) = c • (fun y => D a (f y)) + D a c • f := by
      funext y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
      ring
    rw [e]
    refine add_mem (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ?_)
    refine Submodule.span_mono ?_ hf
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ.trans (finsupp_lt_add_single α a), rfl⟩

theorem iterated_derivation_mul_lemma {t : ℕ} (D : Fin t → Derivation k K K) (h : pairwise_orthogonality D) (x : K) (α : Fin t →₀ ℕ) :
    (fun y => shift_deriv D α.toMultiset.toList (x * y) - x * shift_deriv D α.toMultiset.toList y) ∈
      Submodule.span K {f : K → K | ∃ γ < α, f = fun y => shift_deriv D γ.toMultiset.toList y} := by
  suffices H : ∀ m : Multiset (Fin t), (fun y => shift_deriv D (Multiset.toFinsupp m).toMultiset.toList (x * y) -
      x * shift_deriv D (Multiset.toFinsupp m).toMultiset.toList y) ∈ Submodule.span K
        {f : K → K | ∃ γ < Multiset.toFinsupp m, f = fun y => shift_deriv D γ.toMultiset.toList y} by
    simpa using H α.toMultiset
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    have e : (fun y => shift_deriv D (Multiset.toFinsupp (0 : Multiset (Fin t))).toMultiset.toList (x * y) -
        x * shift_deriv D (Multiset.toFinsupp (0 : Multiset (Fin t))).toMultiset.toList y) = 0 := by
      funext y
      simp [shift_deriv]
    rw [e]
    exact zero_mem _
  | cons a m ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm]
    have e : (fun y => shift_deriv D (Multiset.toFinsupp m + Finsupp.single a 1).toMultiset.toList (x * y) -
        x * shift_deriv D (Multiset.toFinsupp m + Finsupp.single a 1).toMultiset.toList y) =
        (fun y => D a ((fun y => shift_deriv D (Multiset.toFinsupp m).toMultiset.toList (x * y) -
          x * shift_deriv D (Multiset.toFinsupp m).toMultiset.toList y) y)) +
        D a x • (fun y => shift_deriv D (Multiset.toFinsupp m).toMultiset.toList y) := by
      funext y
      simp only [derivation_increment_step D h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, Derivation.leibniz]
      ring
    rw [e]
    exact add_mem (derivation_preserves_span_degree D h a _ _ ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, finsupp_lt_add_single _ a, rfl⟩))

theorem iterated_derivation_mul_decomposition {t i : ℕ} (D : Fin t → Derivation k K K) (h : pairwise_orthogonality D) (x : K) (α : bounded_degree_finsupp_subtype_reduction_valuation_roth t i) :
    ∃ c : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K, ∀ y, shift_deriv D α.1.toMultiset.toList (x * y) = x * shift_deriv D α.1.toMultiset.toList y +
      ∑ γ, c γ * (if γ.1 < α.1 then shift_deriv D γ.1.toMultiset.toList y else 0) := by
  classical
  have hm := iterated_derivation_mul_lemma D h x α.1
  have hs : Submodule.span K {f : K → K | ∃ γ < α.1, f = fun y => shift_deriv D γ.toMultiset.toList y} ≤
      Submodule.span K (Set.range fun γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => fun y => if γ.1 < α.1 then shift_deriv D γ.1.toMultiset.toList y else 0) := by
    apply Submodule.span_mono
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨⟨γ, (Finsupp.degree_mono hγ.le).trans α.2⟩, ?_⟩
    funext y
    simp [hγ]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hs hm)
  refine ⟨c, fun y => ?_⟩
  have := congrFun hc y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  ring

theorem wronskian_scalar_mul {t i : ℕ} {D : Fin t → Derivation k K K} (h : pairwise_orthogonality D) (x : K) (g : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K) :
    prod_X_over_list D (fun β => x * g β) = x ^ Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) * prod_X_over_list D g := by
  classical
  choose c hc using iterated_derivation_mul_decomposition D h x
  let L : Matrix (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) K := fun α γ => (if γ.1 < α.1 then c α γ else 0) + (if γ = α then x else 0)
  have hM : (Matrix.of fun α β : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => shift_deriv D α.1.toMultiset.toList (x * g β)) =
      L * Matrix.of fun α β : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => shift_deriv D α.1.toMultiset.toList (g β) := by
    ext α β
    rw [Matrix.mul_apply, Matrix.of_apply, hc α (g β)]
    simp only [Matrix.of_apply, L, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs <;> simp
  have det_bound_divisibility : L.det = x ^ Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) := by
    have hinj : Function.Injective fun α : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => (toLex (⇑α.1 : Fin t → ℕ)) := by
      intro a b hab
      exact Subtype.ext (DFunLike.coe_injective (toLex.injective hab))
    let _ : LinearOrder (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) := LinearOrder.lift' _ hinj
    have hL : L.IsLowerTriangular := by
      intro α γ hαγ
      have hlt : α < γ := hαγ
      have n1 : ¬ γ = α := by
        rintro rfl
        exact lt_irrefl _ hlt
      have shift_two : ¬ γ.1 < α.1 := by
        intro h_intro_71
        have h2 : (toLex (⇑γ.1 : Fin t → ℕ)) < toLex (⇑α.1 : Fin t → ℕ) := by
          apply Pi.toLex_strictMono
          rw [Finsupp.lt_def] at h_intro_71
          exact Pi.lt_def.2 ⟨fun j => h_intro_71.1 j, h_intro_71.2⟩
        have h3 : γ < α := h2
        exact lt_asymm hlt h3
      simp [L, n1, shift_two]
    have e2 : ∏ α, L α α = x ^ Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) := by
      simp [L]
    convert (Matrix.det_of_isLowerTriangular L hL).trans e2 using 2
  unfold prod_X_over_list
  rw [hM, Matrix.det_mul, det_bound_divisibility]
theorem valuation_ceil_iff (v : surjective_valuation_structure k K) (g : K) (x : ℝ) : valuation_bound_pred_reduction_valuation_roth v g x ↔ v.valuation_bound_by_exp g ⌈x⌉ := by
  rw [surjective_valuation_structure.le_valuation_iff_general, valuation_bound_pred_reduction_valuation_roth, Int.ceil_le]

theorem valuation_det_bound_reduction_valuation_roth {n : Type} [Fintype n] [DecidableEq n] (v : surjective_valuation_structure k K) (M : Matrix n n K) (m : ℤ)
    (h : ∀ a b, v.valuation_bound_by_exp (M a b) m) : v.valuation_bound_by_exp M.det (Fintype.card n * m) := by
  rw [Matrix.det_apply]
  apply surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum
  intro σ _
  have hp : v.valuation_bound_by_exp (∏ i, M (σ i) i) (∑ _i : n, m) := surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.rel_neg_x

theorem finsupp_to_list_length_eq_degree {t : ℕ} (α : Fin t →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  simp [Finsupp.degree, Finsupp.card_toMultiset, Finsupp.sum]
  rfl

theorem wronskian_valuation_bound_reduction_valuation_roth {t i : ℕ} {D : Fin t → Derivation k K K} {v : surjective_valuation_structure k K} {r c : ℝ} (hr : 0 ≤ r) {g : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K}
    (hg : ∀ β, iterated_deriv_bound v D r c (g β)) : valuation_bound_pred_reduction_valuation_roth v (prod_X_over_list D g) (-(c + r * i) * Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i)) := by
  classical
  rw [valuation_ceil_iff]
  have hd := valuation_det_bound_reduction_valuation_roth v (Matrix.of fun α β : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => shift_deriv D α.1.toMultiset.toList (g β)) ⌈-c - r * i⌉
    (by
      intro a b
      have h1 := (valuation_ceil_iff v _ _).1 (hg b a.1.toMultiset.toList)
      refine h1.mono (Int.ceil_mono ?_)
      rw [finsupp_to_list_length_eq_degree]
      have : (a.1.degree : ℝ) ≤ i := by exact_mod_cast a.2
      nlinarith)
  unfold prod_X_over_list
  convert hd.mono ?_
  rw [Int.ceil_le]
  push_cast
  have := Int.le_ceil (-c - r * (i : ℝ))
  have hc : (0 : ℝ) ≤ Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) := by positivity
  nlinarith
theorem homogeneous_product_of_linear_forms (t : ℕ) (A : Matrix (Fin t) (Fin t) K) (l : List (Fin t)) :
    ((l.map fun a => ∑ b, C (A a b) * X b).prod).IsHomogeneous l.length := by
  induction l with
  | nil => simpa using MvPolynomial.isHomogeneous_one (Fin t) K
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (MvPolynomial.IsHomogeneous.sum _ _ 1 fun b _ => MvPolynomial.isHomogeneous_C_mul_X _ _).mul ih

theorem finsupp_to_list_length_eq_degree_dup (t : ℕ) (α : Fin t →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply, Finsupp.sum]
  rfl

theorem mv_poly_sum_extend_support (t : ℕ) (y : (Fin t →₀ ℕ) → K) (p : MvPolynomial (Fin t) K) (s : Finset (Fin t →₀ ℕ))
    (hs : p.support ⊆ s) : ∑ γ ∈ p.support, p.coeff γ * y γ = ∑ γ ∈ s, p.coeff γ * y γ := by
  refine Finset.sum_subset hs fun γ _ hγ => ?_
  rw [MvPolynomial.notMem_support_iff.1 hγ, zero_mul]

theorem eval_sum_add (t : ℕ) (y : (Fin t →₀ ℕ) → K) (p q : MvPolynomial (Fin t) K) :
    ∑ γ ∈ (p + q).support, (p + q).coeff γ * y γ =
      ∑ γ ∈ p.support, p.coeff γ * y γ + ∑ γ ∈ q.support, q.coeff γ * y γ := by
  classical
  rw [mv_poly_sum_extend_support t y (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
    mv_poly_sum_extend_support t y p (p.support ∪ q.support) Finset.subset_union_left,
    mv_poly_sum_extend_support t y q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

theorem eval_sum_finset (t : ℕ) (y : (Fin t →₀ ℕ) → K) (β : Type) (s : Finset β) (f : β → MvPolynomial (Fin t) K) :
    ∑ γ ∈ (∑ j ∈ s, f j).support, (∑ j ∈ s, f j).coeff γ * y γ =
      ∑ j ∈ s, ∑ γ ∈ (f j).support, (f j).coeff γ * y γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, eval_sum_add, ih]

theorem eval_monomial_reduction_valuation_roth (t : ℕ) (y : (Fin t →₀ ℕ) → K) (δ : Fin t →₀ ℕ) (c : K) :
    ∑ γ ∈ (monomial δ c).support, (monomial δ c).coeff γ * y γ = c * y δ := by
  classical
  rw [mv_poly_sum_extend_support t y _ {δ} MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem coeff_mul_linear_form_vanishes_high_degree (t : ℕ) (c : Fin t → K) (R : MvPolynomial (Fin t) K) (n : ℕ)
    (hR : ∀ γ : Fin t →₀ ℕ, n ≤ γ.degree → R.coeff γ = 0) (γ : Fin t →₀ ℕ) (hγ : n + 1 ≤ γ.degree) :
    ((∑ b, C (c b) * X b) * R).coeff γ = 0 := by
  classical
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
  split_ifs with hb
  · have h1 : Finsupp.single b 1 ≤ γ := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hb)
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le h1)
    rw [map_add, Finsupp.degree_single] at this
    rw [hR _ (by omega), mul_zero]
  · rw [mul_zero]

theorem iterated_derivation_single_add (t : ℕ) (D' : Fin t → Derivation k K K) (h' : pairwise_orthogonality D') (γ : Fin t →₀ ℕ) (b : Fin t) (x : K) :
    shift_deriv D' (Finsupp.single b 1 + γ).toMultiset.toList x = D' b (shift_deriv D' γ.toMultiset.toList x) := by
  have hp : ((Finsupp.single b 1 + γ).toMultiset.toList).Perm (b :: γ.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe]
    simp [Finsupp.toMultiset_add, Finsupp.toMultiset_single]
    rw [← Multiset.cons_coe, Multiset.coe_toList]
  rw [commuting_derivations_permutation_invariance h' hp]
  rfl

theorem eval_sum_bounded_degree (t i : ℕ) (y : (Fin t →₀ ℕ) → K) (p : MvPolynomial (Fin t) K)
    (hp : ∀ γ : Fin t →₀ ℕ, i + 1 ≤ γ.degree → p.coeff γ = 0) :
    ∑ γ ∈ p.support, p.coeff γ * y γ = ∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, p.coeff γ.1 * y γ.1 := by
  classical
  rw [mv_poly_sum_extend_support t y p ((Finset.univ : Finset (bounded_degree_finsupp_subtype_reduction_valuation_roth t i)).map
    ⟨fun γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => γ.1, Subtype.val_injective⟩), Finset.sum_map]
  · rfl
  · intro γ hγ
    rw [Finset.mem_map]
    refine ⟨⟨γ, ?_⟩, Finset.mem_univ _, rfl⟩
    by_contra hc
    exact MvPolynomial.mem_support_iff.1 hγ (hp γ (by omega))

theorem iterated_derivation_polynomial_expansion (t : ℕ) (D D' : Fin t → Derivation k K K) (h' : pairwise_orthogonality D') (E : Subfield K) (u : Fin t → K)
    (hE : ∀ a, ∀ x ∈ E, D' a x ∈ E ∧ D a x = ∑ b, D a (u b) * D' b x) (l : List (Fin t)) :
    ∃ P : MvPolynomial (Fin t) K, (∀ γ : Fin t →₀ ℕ, l.length + 1 ≤ γ.degree → P.coeff γ = 0) ∧
      (∀ γ : Fin t →₀ ℕ, l.length ≤ γ.degree → P.coeff γ = ((l.map fun a => ∑ b, C (D a (u b)) * X b).prod).coeff γ) ∧
      ∀ x ∈ E, shift_deriv D l x = ∑ γ ∈ P.support, P.coeff γ * shift_deriv D' γ.toMultiset.toList x := by
  classical
  induction l with
  | nil =>
    refine ⟨1, fun γ hγ => ?_, fun γ _ => by simp, fun x _ => ?_⟩
    · rw [MvPolynomial.coeff_one, if_neg]
      rintro rfl
      simp at hγ
    · rw [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one, if_pos rfl, one_mul]
      simp [shift_deriv]
  | cons a l ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    have hQ : ∀ δ, (∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))).coeff δ = D a (P.coeff δ) := by
      intro δ
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
    refine ⟨(∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))) + (∑ b, C (D a (u b)) * X b) * P,
      fun γ hγ => ?_, fun γ hγ => ?_, fun x hx => ?_⟩
    · rw [List.length_cons] at hγ
      rw [MvPolynomial.coeff_add, hQ, h1 γ (by omega), map_zero, zero_add]
      exact coeff_mul_linear_form_vanishes_high_degree t _ P (l.length + 1) h1 γ hγ
    · rw [List.length_cons] at hγ
      rw [List.map_cons, List.prod_cons, MvPolynomial.coeff_add, hQ, h1 γ hγ, map_zero, zero_add]
      have := coeff_mul_linear_form_vanishes_high_degree t (fun b => D a (u b)) (P - (l.map fun a => ∑ b, C (D a (u b)) * X b).prod) l.length
        (fun δ hδ => by rw [MvPolynomial.coeff_sub, h2 δ hδ, sub_self]) γ hγ
      rw [mul_sub, MvPolynomial.coeff_sub, sub_eq_zero] at this
      exact this
    · have hy : ∀ l' : List (Fin t), shift_deriv D' l' x ∈ E := by
        intro l'
        induction l' with
        | nil => exact hx
        | cons b l' ihl => exact (hE b _ ihl).1
      have hP' : (∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))) + (∑ b, C (D a (u b)) * X b) * P =
          ∑ γ ∈ P.support, (monomial γ (D a (P.coeff γ)) +
            ∑ b, monomial (Finsupp.single b 1 + γ) (D a (u b) * P.coeff γ)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        conv_lhs => rw [MvPolynomial.as_sum P, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hP', eval_sum_finset]
      show D a (shift_deriv D l x) = _
      rw [h3 x hx, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [eval_sum_add, eval_monomial_reduction_valuation_roth, eval_sum_finset]
      simp only [eval_monomial_reduction_valuation_roth, iterated_derivation_single_add t D' h']
      rw [Derivation.leibniz, (hE a _ (hy _)).2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        ring

open Classical in
theorem det_coeff_matrix_polynomial_eq (t i : ℕ) (A : Matrix (Fin t) (Fin t) K) (P : List (Fin t) → MvPolynomial (Fin t) K)
    (h1 : ∀ (l : List (Fin t)) (γ : Fin t →₀ ℕ), l.length + 1 ≤ γ.degree → (P l).coeff γ = 0)
    (h2 : ∀ (l : List (Fin t)) (γ : Fin t →₀ ℕ), l.length ≤ γ.degree → (P l).coeff γ = ((l.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ) :
    (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => (P α.1.toMultiset.toList).coeff γ.1).det = (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det := by
  have hl : ∀ α : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, α.1.toMultiset.toList.length = α.1.degree := fun α => finsupp_to_list_length_eq_degree_dup t α.1
  have hN : (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => (P α.1.toMultiset.toList).coeff γ.1).BlockTriangular
      (fun α => OrderDual.toDual α.1.degree) := by
    intro α γ hlt
    change OrderDual.toDual γ.1.degree < OrderDual.toDual α.1.degree at hlt
    have hlt' : α.1.degree < γ.1.degree := OrderDual.toDual_lt_toDual.1 hlt
    simp only [Matrix.of_apply]
    apply h1
    rw [hl]
    omega
  have hS : (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).BlockTriangular (fun α => OrderDual.toDual α.1.degree) := by
    intro α γ hlt
    change OrderDual.toDual γ.1.degree < OrderDual.toDual α.1.degree at hlt
    have hlt' : α.1.degree < γ.1.degree := OrderDual.toDual_lt_toDual.1 hlt
    simp only [Matrix.of_apply]
    apply (homogeneous_product_of_linear_forms t A _).coeff_eq_zero
    rw [hl]
    omega
  rw [hN.det, hS.det]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext x y
  have hx := x.2
  have hy := y.2
  change OrderDual.toDual x.1.1.degree = a at hx
  change OrderDual.toDual y.1.1.degree = a at hy
  have hxy : x.1.1.degree = y.1.1.degree := OrderDual.toDual.injective (hx.trans hy.symm)
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
  apply h2
  rw [hl]
  omega

theorem prod_X_eq_monomial_reduction_valuation_roth (t : ℕ) (γ : Fin t →₀ ℕ) :
    ((γ.toMultiset.toList.map fun a => (X a : MvPolynomial (Fin t) K)).prod) = monomial γ 1 := by
  have h1 : (γ.toMultiset.toList.map fun a => (X a : MvPolynomial (Fin t) K)).prod =
      ((Finsupp.toMultiset γ).map fun a => (X a : MvPolynomial (Fin t) K)).prod := by
    conv_rhs => rw [← Multiset.coe_toList (Finsupp.toMultiset γ)]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [h1]
  clear h1
  induction γ using Finsupp.induction with
  | zero => simp
  | single_add a n f ha hn ih =>
    rw [map_add, Multiset.map_add, Multiset.prod_add, ih, Finsupp.toMultiset_single, Multiset.map_nsmul,
      Multiset.map_singleton, Multiset.prod_nsmul, Multiset.prod_singleton, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem aeval_linear_form_product (t : ℕ) (A B : Matrix (Fin t) (Fin t) K) (l : List (Fin t)) :
    aeval (fun a => ∑ b, C (A a b) * X b) ((l.map fun a => ∑ b, C (B a b) * X b).prod) =
      ((l.map fun a => ∑ b, C ((B * A) a b) * X b).prod) := by
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, algebraMap_eq,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← C_mul]

theorem poly_eq_sum_monomials_bounded_degree (t i : ℕ) (p : MvPolynomial (Fin t) K)
    (hp : ∀ δ : Fin t →₀ ℕ, i < δ.degree → p.coeff δ = 0) :
    p = ∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, monomial γ.1 (p.coeff γ.1) := by
  classical
  ext δ
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hδ : δ.degree ≤ i
  · symm
    let h_gamma_nonneg : bounded_degree_finsupp_subtype_reduction_valuation_roth t i := Subtype.mk δ hδ
    refine (Finset.sum_eq_single h_gamma_nonneg ?_ ?_).trans ?_
    · intro γ _ kernel_nonzero
      have h : ¬ γ.1 = δ := fun h => kernel_nonzero (Subtype.ext h)
      simp [h]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · show (if δ = δ then p.coeff δ else 0) = p.coeff δ
      simp
  · rw [hp δ (not_le.mp hδ)]
    symm
    apply Finset.sum_eq_zero
    intro γ _
    have h : ¬ γ.1 = δ := by
      rintro rfl
      exact hδ γ.2
    simp [h]

open Classical in
theorem coeff_matrix_mul_eq (t i : ℕ) (A B : Matrix (Fin t) (Fin t) K) :
    (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((B * A) a b) * X b).prod).coeff γ.1) = (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((B) a b) * X b).prod).coeff γ.1) * (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((A) a b) * X b).prod).coeff γ.1) := by
  ext α δ
  simp only [Matrix.of_apply]
  rw [← aeval_linear_form_product t A B, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hp : ∀ δ : Fin t →₀ ℕ, i < δ.degree →
      ((α.1.toMultiset.toList.map fun a => ∑ b, C (B a b) * X b).prod).coeff δ = 0 := by
    intro δ hδ
    apply (homogeneous_product_of_linear_forms t B _).coeff_eq_zero
    rw [finsupp_to_list_length_eq_degree_dup]
    have := α.2
    omega
  conv_lhs => rw [poly_eq_sum_monomials_bounded_degree t i _ hp]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [show ∀ c : K, (monomial γ.1 c : MvPolynomial (Fin t) K) = C c * monomial γ.1 1 from
    fun c => by rw [C_mul_monomial, mul_one]]
  rw [map_mul, aeval_C, algebraMap_eq, coeff_C_mul, ← prod_X_eq_monomial_reduction_valuation_roth, map_list_prod, List.map_map]
  congr 3
  simp [Function.comp_def]

open Classical in
theorem coeff_matrix_identity_eq_one (t i : ℕ) : (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (((1 : Matrix (Fin t) (Fin t) K)) a b) * X b).prod).coeff γ.1) = 1 := by
  have hL : (fun a => ∑ b, C ((1 : Matrix (Fin t) (Fin t) K) a b) * X b) = fun a => (X a : MvPolynomial (Fin t) K) := by
    funext a
    simp [Matrix.one_apply]
  ext α γ
  simp only [Matrix.of_apply]
  rw [hL, prod_X_eq_monomial_reduction_valuation_roth, coeff_monomial, Matrix.one_apply]
  by_cases h : α = γ
  · have h' : α.1 = γ.1 := congrArg Subtype.val h
    simp [h, h']
  · have h' : ¬ α.1 = γ.1 := fun e => h (Subtype.ext e)
    simp [h, h']

open Classical in
theorem coeff_matrix_det_nonzero (t i : ℕ) (A : Matrix (Fin t) (Fin t) K) (hA : A.det ≠ 0) : (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det ≠ 0 := by
  have hmul := coeff_matrix_mul_eq t i A A⁻¹
  rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), coeff_matrix_identity_eq_one] at hmul
  intro h0
  have := congrArg Matrix.det hmul
  rw [Matrix.det_one, Matrix.det_mul, h0, mul_zero] at this
  exact one_ne_zero this

theorem valuation_mul_poly (t : ℕ) (v : surjective_valuation_structure k K) (b₀ : Fin t) (p q : MvPolynomial (Fin t) K)
    (hp : ∀ γ : Fin t →₀ ℕ, v.valuation_bound_by_exp (p.coeff γ) (γ b₀)) (hq : ∀ γ : Fin t →₀ ℕ, v.valuation_bound_by_exp (q.coeff γ) (γ b₀)) :
    ∀ γ : Fin t →₀ ℕ, v.valuation_bound_by_exp ((p * q).coeff γ) (γ b₀) := by
  classical
  intro γ
  rw [MvPolynomial.coeff_mul]
  refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have e : ((γ b₀ : ℕ) : ℤ) = (x.1 b₀ : ℤ) + (x.2 b₀ : ℤ) := by rw [← hx]; simp
  rw [e]
  exact (hp x.1).mul (hq x.2)

theorem valuation_linear_form_coeff (t : ℕ) (v : surjective_valuation_structure k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.valuation_bound_by_exp (A a b) 0) (h1 : ∀ a, v.valuation_bound_by_exp (A a b₀) 1) (a : Fin t) :
    ∀ γ : Fin t →₀ ℕ, v.valuation_bound_by_exp ((∑ b, C (A a b) * X b).coeff γ) (γ b₀) := by
  classical
  intro γ
  rw [MvPolynomial.coeff_sum]
  refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun b _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with hb
  · subst hb
    rw [mul_one]
    by_cases h_place_height_2 : b = b₀
    · subst h_place_height_2
      simpa using h1 a
    · simpa [Finsupp.single_apply, h_place_height_2] using h0 a b
  · simp

theorem valuation_coefficient_bound_reduction_valuation_roth (t : ℕ) (v : surjective_valuation_structure k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.valuation_bound_by_exp (A a b) 0) (h1 : ∀ a, v.valuation_bound_by_exp (A a b₀) 1) (l : List (Fin t)) :
    ∀ γ : Fin t →₀ ℕ, v.valuation_bound_by_exp (((l.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ) (γ b₀) := by
  classical
  induction l with
  | nil =>
    intro γ
    simp only [List.map_nil, List.prod_nil, MvPolynomial.coeff_one]
    split_ifs with hγ
    · subst hγ
      simpa using v.one_val_nonneg
    · simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact valuation_mul_poly t v b₀ _ _ (valuation_linear_form_coeff t v A b₀ h0 h1 a) ih

open Classical in
theorem valuation_determinant_bound_reduction_valuation_roth (t i : ℕ) (v : surjective_valuation_structure k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.valuation_bound_by_exp (A a b) 0) (h1 : ∀ a, v.valuation_bound_by_exp (A a b₀) 1) : v.valuation_bound_by_exp (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det (∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, (γ.1 b₀ : ℤ)) := by
  rw [Matrix.det_apply']
  refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun σ _ => ?_
  have hε : v.valuation_bound_by_exp (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simpa using v.one_val_nonneg
    · rw [h]; simpa using v.one_val_nonneg.rel_neg_x
  have hp : v.valuation_bound_by_exp (∏ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1) (σ γ) γ) (∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, (γ.1 b₀ : ℤ)) :=
    surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x (n := fun γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => (γ.1 b₀ : ℤ)) fun γ _ => by
      simp only [Matrix.of_apply]
      exact valuation_coefficient_bound_reduction_valuation_roth t v A b₀ h0 h1 _ γ.1
  simpa using hε.mul hp

theorem finsupp_update_degree_add_value (t : ℕ) (γ : Fin t →₀ ℕ) (b : Fin t) (n : ℕ) :
    (γ.update b n).degree + γ b = γ.degree + n := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.coe_update,
    Finset.sum_update_of_mem (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

theorem finsupp_value_le_degree (t : ℕ) (γ : Fin t →₀ ℕ) (b : Fin t) : γ b ≤ γ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem sum_gamma_value_eq_sum_complement_degree (t i : ℕ) (b : Fin t) :
    ∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, γ.1 b = ∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, (i - γ.1.degree) := by
  have total_coeff_degree : ∀ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, ((γ.1.update b (i - γ.1.degree)).degree ≤ i) := by
    intro γ
    have h1 := finsupp_update_degree_add_value t γ.1 b (i - γ.1.degree)
    have h2 : γ.1.degree ≤ i := γ.2
    omega
  let f : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → bounded_degree_finsupp_subtype_reduction_valuation_roth t i := fun γ => ⟨γ.1.update b (i - γ.1.degree), total_coeff_degree γ⟩
  have hf : Function.Involutive f := by
    intro γ
    apply Subtype.ext
    ext c
    by_cases hc : c = b
    · subst hc
      simp only [f, Finsupp.update_apply, ite_true]
      have h1 := finsupp_update_degree_add_value t γ.1 c (i - γ.1.degree)
      have h2 : γ.1.degree ≤ i := γ.2
      have h3 := finsupp_value_le_degree t γ.1 c
      omega
    · simp [f, Finsupp.update_apply, hc]
  rw [← Equiv.sum_comp hf.toPerm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  show (f γ).1 b = i - γ.1.degree
  simp [f, Finsupp.update_apply]

theorem weighted_sum_gamma_values (t i : ℕ) (b₀ : Fin t) : (t + 1) * ∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, γ.1 b₀ = i * Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) := by
  have cubic_diophantine_bound_for_helper_fn : ∑ b : Fin t, ∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, γ.1 b = ∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, γ.1.degree := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => (Finsupp.degree_eq_sum γ.1).symm
  simp only [sum_gamma_value_eq_sum_complement_degree t i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at cubic_diophantine_bound_for_helper_fn ⊢
  rw [add_mul, cubic_diophantine_bound_for_helper_fn, one_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun γ _ => Nat.add_sub_of_le (γ.2 : γ.1.degree ≤ i)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

theorem wronskian_proportionality_valuation_bound {t i : ℕ} {D D' : Fin t → Derivation k K K} (h : pairwise_orthogonality D) (h' : pairwise_orthogonality D') (E : Subfield K) (u : Fin t → K)
    (hE : ∀ a, ∀ x ∈ E, D' a x ∈ E ∧ D a x = ∑ b, D a (u b) * D' b x) : ∃ M : K,
    (∀ g : bounded_degree_finsupp_subtype_reduction_valuation_roth t i → K, (∀ β, g β ∈ E) → prod_X_over_list D g = M * prod_X_over_list D' g) ∧ (witness_determinant D u ≠ 0 → M ≠ 0) ∧
    ∀ (v : surjective_valuation_structure k K) (b₀), (∀ a b, v.valuation_bound_by_exp (D a (u b)) 0) → (∀ a, v.valuation_bound_by_exp (D a (u b₀)) 1) →
      valuation_bound_pred_reduction_valuation_roth v M (i * Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) / (t + 1)) := by
  classical
  choose P hP1 hP2 h_theta using iterated_derivation_polynomial_expansion t D D' h' E u hE
  have det_bound_divisibility := det_coeff_matrix_polynomial_eq t i (Matrix.of fun a b => D a (u b)) P hP1 (fun l γ hγ => by rw [hP2 l γ hγ]; rfl)
  refine ⟨(Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i => (P α.1.toMultiset.toList).coeff γ.1).det, fun g hg => ?_, fun hj => ?_,
    fun v b₀ h0 h1 => ?_⟩
  · unfold prod_X_over_list
    rw [← Matrix.det_mul]
    congr 1
    ext α β
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [h_theta _ _ (hg β), eval_sum_bounded_degree t i (fun γ => shift_deriv D' γ.toMultiset.toList (g β))]
    intro γ hγ
    have := α.2
    exact hP1 _ γ (by rw [finsupp_to_list_length_eq_degree_dup]; omega)
  · rw [det_bound_divisibility]
    exact coeff_matrix_det_nonzero t i (Matrix.of fun a b => D a (u b)) hj
  · rw [det_bound_divisibility]
    have independent_on_Z := valuation_determinant_bound_reduction_valuation_roth t i v (Matrix.of fun a b => D a (u b)) b₀ h0 h1
    have hs := weighted_sum_gamma_values t i b₀
    unfold valuation_bound_pred_reduction_valuation_roth
    rcases v.le_valuation_iff_general.1 independent_on_Z with h | h
    · exact Or.inl h
    · right
      have hs' : ((∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, γ.1 b₀ : ℕ) : ℝ) = (i : ℝ) * Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) / (t + 1) := by
        have hc : ((t : ℝ) + 1) * ((∑ γ : bounded_degree_finsupp_subtype_reduction_valuation_roth t i, γ.1 b₀ : ℕ) : ℝ) = (i : ℝ) * (Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth t i) : ℝ) := by
          exact_mod_cast hs
        rw [eq_div_iff (by positivity)]
        linarith
      have h' := (Int.cast_le (R := ℝ)).2 h
      push_cast at h' hs'
      linarith

end
end reduction_valuation_roth
