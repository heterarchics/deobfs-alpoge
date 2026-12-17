module
public import Proofs.derivation_basis_jacobian
public import Proofs.fast_growing_dependence_bounds
public import Proofs.derivation_fraction_ring
public import Proofs.derivation_transcendence_basis_4

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {A B σ : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (g : A →+* B) (a : σ → A) (P : MvPolynomial σ ℤ) :
    g (aeval a P) = aeval (fun s => g (a s)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

private theorem derivation_aeval_chain_rule_derivations_and_power_series_independence {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℤ A] [Fintype σ] (d : Derivation R A A) (a : σ → A) (P : MvPolynomial σ ℤ) :
    d (aeval a P) = ∑ l, d (a l) * aeval a (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p s hp =>
    have hpd : ∀ j, aeval a (pderiv j (p * X s)) =
        aeval a (pderiv j p) * a s + aeval a p * (if j = s then 1 else 0) := by
      intro j
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, pderiv_X,
        aeval_X]
      by_cases h : j = s
      · subst h; simp; ring
      · simp [h]; ring
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, Finset.mul_sum]
    simp_rw [hpd, mul_add, Finset.sum_add_distrib]
    have hs : ∑ j, d (a j) * (aeval a p * if j = s then 1 else 0) = aeval a p * d (a s) := by
      simp [mul_ite, mul_comm]
    rw [hs, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem jacobian_det_nonzero_mvpower_series {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T ρ x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) :
    (Matrix.of fun i l : {l // l ∉ T} =>
      aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l))
        (pderiv l.1 (ρ i.1))).det ≠ 0 := by
  let φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  let A : Matrix {l // l ∉ T} {l // l ∉ T} (MvPowerSeries T F) :=
    Matrix.of fun i l => aeval w (pderiv l.1 (ρ i.1))
  have hφ : φ A.det = (Matrix.of fun i l : {l // l ∉ T} =>
      aeval (fun l => φ (w l)) (pderiv l.1 (ρ i.1))).det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply]
    exact ring_hom_commutes_with_aeval_adic_valuation_main_theorems _ w _
  have hc : MvPowerSeries.constantCoeff A.det =
      (Matrix.of fun i l : {l // l ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply]
    rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    simp only [hw0]
  have h0 : MvPowerSeries.constantCoeff A.det ≠ 0 := by
    rw [hc]
    intro h
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hvu : ∀ l : {l // l ∉ T}, v l = u l := fun l => by simp [v, l.2]
    have frame_derivative_formula := hx.2 v (fun l hl => by simp [v, hl]) fun i hi => by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
        Finset.sum_eq_zero fun l _ => by simp [v, l.2], zero_add]
      simp only [hvu]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hu ⟨i, hi⟩
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun frame_derivative_formula l)
  rw [← hφ]
  exact fun h => h0 (by rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h, map_zero])

private theorem derivation_preserves_adjoin_integral_element_derivations {k E R : Type} [Field k] [Field E] [CommRing R] [Algebra k E]
    [Algebra R E] (d : Derivation R E E) (hk : ∀ c : k, d (algebraMap k E c) = 0) (S : Set E)
    (hS : ∀ s ∈ S, d s ∈ IntermediateField.adjoin k S) {y : E}
    (hy : y ∈ IntermediateField.adjoin k S) : d y ∈ IntermediateField.adjoin k S := by
  let K := IntermediateField.adjoin k S
  let L : IntermediateField k E :=
    { carrier := {y | y ∈ K ∧ d y ∈ K}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
      one_mem' := ⟨one_mem K, by rw [d.map_one_eq_zero]; exact zero_mem K⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem K, by rw [map_zero]; exact zero_mem K⟩
      algebraMap_mem' := fun c => ⟨K.algebraMap_mem c, by rw [hk]; exact zero_mem K⟩
      inv_mem' := fun a ha => ⟨inv_mem ha.1, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (inv_mem ha.1) 2)) ha.2⟩ }
  have hle : IntermediateField.adjoin k S ≤ L := IntermediateField.adjoin_le_iff.mpr fun s hs =>
    (show s ∈ K ∧ d s ∈ K from ⟨IntermediateField.subset_adjoin k S hs, hS s hs⟩)
  exact (show y ∈ K ∧ d y ∈ K from hle hy).2

private theorem derivation_lift_char_zero {L E R : Type} [Field L] [CharZero L] [CommRing E]
    [CommRing R] [Algebra R E] (incl : L →+* E) (hincl : Function.Injective incl)
    (D : Derivation R E E) (hD : ∀ y, ∃ z, D (incl y) = incl z) :
    ∃ δ : Derivation ℚ L L, ∀ y, incl (δ y) = D (incl y) := by
  choose g hg using hD
  let f : L →+ L :=
    { toFun := g
      map_zero' := hincl (by simp only [← hg, map_zero])
      map_add' := fun a b => hincl (by simp only [← hg, map_add]) }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => hincl ?_, fun y => (hg y).symm⟩
  change incl (g (a * b)) = incl (a * g b + b * g a)
  simp only [← hg, map_add, map_mul, D.leibniz, smul_eq_mul]

private theorem derivations_form_basis_derivations_and_power_series_independence {k L ι : Type} [Field k] [NumberField k] [Field L] [CharZero L]
    [Algebra k L] [Algebra ℤ L] [Fintype ι] [DecidableEq ι] {r : ℕ} (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (W : ι → L) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (hW : ∀ i ∉ T, aeval W (ρ i) = 0)
    (det_bound_divisibility : (Matrix.of fun i l : {l // l ∉ T} => aeval W (pderiv l.1 (ρ i.1))).det ≠ 0)
    (hadj : IntermediateField.adjoin k (Set.range fun l => W (witt_index_inr_inr_inr_inl l)) = ⊤)
    (δ : T → Derivation ℚ L L) (hδ : ∀ t s : T, δ t (W s) = if s = t then 1 else 0) :
    ∃ b : Basis (Fin (Fintype.card T)) L (Derivation ℚ L L),
      ∀ s, b s = δ ((Fintype.equivFin T).symm s) := by
  have existence_of_differentiable_determinant_function : ∀ d : Derivation ℚ L L, (∀ s : T, d (W s) = 0) → d = 0 := by
    intro d hd
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun l : {l // l ∉ T} => d (W l)) = 0 := by
      by_contra kernel_nonzero
      refine det_bound_divisibility (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, kernel_nonzero, funext fun i => ?_⟩)
      have h1 := derivation_aeval_chain_rule_derivations_and_power_series_independence d W (ρ i.1)
      rw [hW i.1 i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h1
      simp only [hd, zero_mul, Finset.sum_const_zero, zero_add] at h1
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h1.symm
    have cubic_diophantine_bound_for_helper_fn : ∀ l, d (W l) = 0 := fun l => by
      by_cases hl : l ∈ T
      · exact hd ⟨l, hl⟩
      · exact congrFun house_zero_eq_zero_house_function_and_theta_polynomials ⟨l, hl⟩
    exact derivation_zero_on_generating_set_is_zero _ hadj d fun l => cubic_diophantine_bound_for_helper_fn (witt_index_inr_inr_inr_inl l)
  let ev : Derivation ℚ L L →ₗ[L] (T → L) :=
    { toFun := fun d s => d (W s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ t : T, ev (δ t) = Pi.single t 1 := fun t => funext fun s => by
    rw [Pi.single_apply]
    exact hδ t s
  have hbij : Function.Bijective ev := by
    refine ⟨(injective_iff_map_eq_zero ev).mpr fun d h => existence_of_differentiable_determinant_function d fun s => congrFun h s,
      fun g => ⟨∑ t, g t • δ t, ?_⟩⟩
    rw [map_sum]
    simp only [map_smul, homogeneous_form_eval_diophantine_approximation_main_2]
    funext s
    simp [Pi.single_apply, Finset.sum_apply]
  refine ⟨((Pi.basisFun L T).map (LinearEquiv.ofBijective ev hbij).symm).reindex
    (Fintype.equivFin T), fun s => ?_⟩
  rw [Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply, LinearEquiv.symm_apply_eq,
    LinearEquiv.ofBijective_apply, homogeneous_form_eval_diophantine_approximation_main_2]

theorem power_series_derivations_realization {k : Type} [Field k] [NumberField k] {r : ℕ} {ι F : Type} [Fintype ι]
    [Field F] [Algebra k F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (o : Fin (r + 1))
    (ho : w (witt_index_inr_inr_inr_inl o) = 1)
    (hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (witt_index_inr_inr_inr_inl l)))) :
    ∃ (Z : number_field_data_structure_derivations_and_power_series_independence k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T),
      Z.o = o ∧ (∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) ∧
      ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y) := by
  classical
  let φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  let W : ι → FractionRing (MvPowerSeries T F) := fun l => φ (w l)
  let cyclotomic_field_class : IntermediateField k (FractionRing (MvPowerSeries T F)) :=
    IntermediateField.adjoin k (Set.range fun l => W (witt_index_inr_inr_inr_inl l))
  have : CharZero cyclotomic_field_class := charZero_of_injective_algebraMap (algebraMap k cyclotomic_field_class).injective
  let incl : cyclotomic_field_class →+* FractionRing (MvPowerSeries T F) := cyclotomic_field_class.val
  let bounded_polynomial_systems : ι → cyclotomic_field_class := fun l => ⟨W l, hgen l⟩
  have hcoe : ∀ P : MvPolynomial ι ℤ, incl (aeval bounded_polynomial_systems P) = aeval W P :=
    fun P => ring_hom_commutes_with_aeval_adic_valuation_main_theorems incl bounded_polynomial_systems P
  have h_w_nonneg : ∀ i ∉ T, aeval W (ρ i) = 0 := fun i hi => by
    rw [show aeval W (ρ i) = φ (aeval w (ρ i)) from (ring_hom_commutes_with_aeval_adic_valuation_main_theorems φ w _).symm, hw i hi, map_zero]
  have h_aeval_zero_10 : ∀ i ∉ T, aeval bounded_polynomial_systems (ρ i) = 0 := fun i hi =>
    (map_eq_zero_iff incl incl.injective).mp ((hcoe _).trans (h_w_nonneg i hi))
  let J : Matrix {l // l ∉ T} {l // l ∉ T} (FractionRing (MvPowerSeries T F)) :=
    Matrix.of fun i l => aeval W (pderiv l.1 (ρ i.1))
  have left_kernel_of_one_minus_eps : ∀ z, J.mulVec z = 0 → z = 0 := fun z hz => by
    by_contra kernel_nonzero
    exact jacobian_det_nonzero_mvpower_series T ρ x hx w hw0
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, kernel_nonzero, hz⟩)
  let integral_extension_automorphism : Matrix {l // l ∉ T} {l // l ∉ T} cyclotomic_field_class := Matrix.of fun i l => aeval bounded_polynomial_systems (pderiv l.1 (ρ i.1))
  have det_ne_zero_4 : integral_extension_automorphism.det ≠ 0 := by
    intro h
    apply jacobian_det_nonzero_mvpower_series T ρ x hx w hw0
    have h' := congrArg incl h
    rw [RingHom.map_det, map_zero] at h'
    convert h' using 2
    ext i l
    exact (hcoe _).symm
  have : IsDomain (MvPowerSeries T F) := NoZeroDivisors.to_isDomain _
  have hpd : ∀ t : T, ∃ d : Derivation F (FractionRing (MvPowerSeries T F))
      (FractionRing (MvPowerSeries T F)), ∀ Y, d (φ Y) = φ (MvPowerSeries.pderiv t Y) :=
    fun t => derivation_extends_to_fraction_ring_derivations_and_power_series_independence _
  choose d hd using hpd
  have h_moller : ∀ t s : T, d t (W s) = if s = t then 1 else 0 := fun t s => by
    change d t (φ (w s)) = _
    rw [hd, h_w_mem_t s, map_add, (MvPowerSeries.pderiv t).map_algebraMap, zero_add,
      MvPowerSeries.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have hdk : ∀ t (c : k), d t (algebraMap k _ c) = 0 := fun t c => by
    rw [IsScalarTower.algebraMap_apply k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)), hd,
      IsScalarTower.algebraMap_apply k F (MvPowerSeries T F),
      (MvPowerSeries.pderiv t).map_algebraMap, map_zero]
  have hchain : ∀ (t : T) (i : {l // l ∉ T}),
      J.mulVec (fun l => d t (W l)) i = -aeval W (pderiv t.1 (ρ i.1)) := by
    intro t i
    have h1 := derivation_aeval_chain_rule_derivations_and_power_series_independence (d t) W (ρ i.1)
    rw [h_w_nonneg i.1 i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h1
    have hT : ∑ s : T, d t (W s) * aeval W (pderiv s.1 (ρ i.1)) = aeval W (pderiv t.1 (ρ i.1)) := by
      simp [h_moller]
    have hN : J.mulVec (fun l => d t (W l)) i =
        ∑ l : {l // l ∉ T}, d t (W l) * aeval W (pderiv l.1 (ρ i.1)) :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hN, ← hT]
    convert eq_neg_of_add_eq_zero_right h1.symm using 3
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  have total_degree_le_n : ∀ (t : T) (l : ι), d t (W l) ∈ cyclotomic_field_class := by
    intro t l
    by_cases hl : l ∈ T
    · rw [show W l = W ((⟨l, hl⟩ : T) : ι) from rfl, h_moller]
      split_ifs
      · exact one_mem cyclotomic_field_class
      · exact zero_mem cyclotomic_field_class
    let u := (integral_extension_automorphism⁻¹).mulVec fun i => -aeval bounded_polynomial_systems (pderiv t.1 (ρ i.1))
    have hu : integral_extension_automorphism.mulVec u = fun i => -aeval bounded_polynomial_systems (pderiv t.1 (ρ i.1)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det_ne_zero_4),
        Matrix.one_mulVec]
    have hR : ∀ i, J.mulVec (fun l => incl (u l)) i = -aeval W (pderiv t.1 (ρ i.1)) := fun i => by
      have h := congrArg incl (congrFun hu i)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_neg, integral_extension_automorphism, Matrix.of_apply,
        hcoe] at h
      simpa [Matrix.mulVec, dotProduct, J] using h
    have heq := left_kernel_of_one_minus_eps ((fun l : {l // l ∉ T} => d t (W l)) - fun l => incl (u l)) (by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      funext i
      rw [hchain t i, hR i])
    rw [show d t (W l) = incl (u ⟨l, hl⟩) from sub_eq_zero.mp (congrFun heq ⟨l, hl⟩)]
    exact (u _).2
  have h_closed_2 : ∀ t, ∀ y ∈ cyclotomic_field_class, d t y ∈ cyclotomic_field_class := fun t y hy =>
    derivation_preserves_adjoin_integral_element_derivations (d t) (hdk t) _ (by rintro _ ⟨l, rfl⟩; exact total_degree_le_n t (witt_index_inr_inr_inr_inl l)) hy
  choose δ hδ using fun t =>
    derivation_lift_char_zero incl incl.injective (d t) fun y => ⟨⟨d t y, h_closed_2 t y y.2⟩, rfl⟩
  have delta_in_t : ∀ t s : T, δ t (bounded_polynomial_systems s) = if s = t then 1 else 0 := fun t s => incl.injective (by
    rw [hδ]
    change d t (W s) = _
    rw [h_moller]
    split_ifs <;> simp)
  have hadj : IntermediateField.adjoin k (Set.range fun l => bounded_polynomial_systems (witt_index_inr_inr_inr_inl l)) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have is_unit_preserved_under_ring_map := IntermediateField.adjoin_map (F := k) (S := Set.range fun l => bounded_polynomial_systems (witt_index_inr_inr_inr_inl l)) cyclotomic_field_class.val
    rw [← Set.range_comp] at is_unit_preserved_under_ring_map
    have hy : (y : FractionRing (MvPowerSeries T F)) ∈
        (IntermediateField.adjoin k (Set.range fun l => bounded_polynomial_systems (witt_index_inr_inr_inr_inl l))).map cyclotomic_field_class.val := by
      rw [is_unit_preserved_under_ring_map]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [show z = y from Subtype.ext hzy] at hz
  obtain ⟨b, hb⟩ := derivations_form_basis_derivations_and_power_series_independence T ρ bounded_polynomial_systems witt_index_inr_inr_inr_inl h_aeval_zero_10 det_ne_zero_4 hadj δ delta_in_t
  refine
    ⟨{ K := cyclotomic_field_class, ξ := fun l => bounded_polynomial_systems (witt_index_inr_inr_inr_inl l), o := o, one := ?_, adjoin := hadj, n := Fintype.card T,
        D := b }, cyclotomic_field_class.val, (Fintype.equivFin T).symm, rfl, fun l => rfl, fun s y Y hY => ?_⟩
  · exact Subtype.ext (by change φ (w (witt_index_inr_inr_inr_inl o)) = 1; rw [ho, map_one])
  · change incl (b s y) = _
    rw [hb, hδ]
    change d _ (y : FractionRing (MvPowerSeries T F)) = _
    rw [show (y : FractionRing (MvPowerSeries T F)) = φ Y from hY, hd]

end valuation_height_bounds_3.derivations_and_power_series_independence
