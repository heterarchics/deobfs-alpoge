import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

open Polynomial

namespace adjoin_root_etale_pushout

lemma valuation_eq_one_iff_unit_valuation_subring_unit_transfer {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  constructor
  · intro hx
    refine ⟨fun h0 => ?_, hx.le, by simp [hx]⟩
    simp [h0] at hx
  · rintro ⟨h0, h1, h2⟩
    have boolean_component_weight : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr boolean_component_weight)).mp h2)

lemma comap_valuation_eq_one_iff_adjoin_root_etale_pushout {L M : Type} [Field L] [Field M] (W : ValuationSubring M)
    (φ : L →+* M) (x : L) : (W.comap φ).valuation x = 1 ↔ W.valuation (φ x) = 1 := by
  rw [valuation_eq_one_iff_unit_valuation_subring_unit_transfer, valuation_eq_one_iff_unit_valuation_subring_unit_transfer, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀, _root_.map_ne_zero]

section pushout

variable {R R' B T : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing T] [Algebra R R']
  [Algebra R B] [Algebra R T] [Algebra R' T] [Algebra B T] [IsScalarTower R R' T]
  [IsScalarTower R B T]

lemma pushout_of_basis_agreement {ι : Type} [Fintype ι] (b : Module.Basis ι R R')
    (c : Module.Basis ι B T) (hc : ∀ j, c j = algebraMap R' T (b j)) :
    Algebra.IsPushout R B R' T := by
  refine ⟨?_⟩
  have h1 := IsBaseChange.comp_equiv b.equivFun _ (IsBaseChange.of_fintype_basis R c)
  convert h1 using 1
  refine b.ext fun j => ?_
  classical
  simp [hc, Fintype.linearCombination_apply, Finsupp.single_apply]

lemma etale_preserved_under_pushout [Algebra.IsPushout R B R' T] (z : B)
    (hz : (aeval z : R[X] →ₐ[R] B).toRingHom.Etale) :
    (aeval (algebraMap B T z) : R'[X] →ₐ[R'] T).toRingHom.Etale := by
  let _ : Algebra R[X] R'[X] := Polynomial.algebra R R'
  let _ : Algebra R[X] B := (aeval z).toRingHom.toAlgebra
  let _ : Algebra R'[X] T := (aeval (algebraMap B T z)).toRingHom.toAlgebra
  let _ : Algebra R[X] T :=
    ((aeval (algebraMap B T z)).toRingHom.comp (mapRingHom (algebraMap R R'))).toAlgebra
  have _ : IsScalarTower R[X] R'[X] T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
  have _ : IsScalarTower R' R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R[X] B T := IsScalarTower.of_algebraMap_eq' <| by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · simp [RingHom.algebraMap_toAlgebra]
  have _ : Algebra.IsPushout R[X] B R'[X] T :=
    (Algebra.IsPushout.comp_iff R R[X] R' R'[X] (T := B) (T' := T)).mp inferInstance
  exact RingHom.Etale.isStableUnderBaseChange R[X] B R'[X] T hz

end pushout

section adjoin_subalgebra

variable {R K K' : Type} [CommRing R] [Field K] [Algebra R K] [Field K'] {h : R[X]}
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K')

def pair_shift : K →+* K' := i.toRingHom.comp (AdjoinRoot.of _)

omit [Algebra (AdjoinRoot h) K'] in
@[simp] lemma finsupp_of_poly_eval (f : K) : pair_shift i f = i (AdjoinRoot.of _ f) := rfl

abbrev image_subalgebra_adjoin (B : Subalgebra R K) : Subalgebra (AdjoinRoot h) K' :=
  Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' (B : Set K))

lemma symm_adjoin_root_mk
    (upper_half_apply : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (bounded_integral_power_and_root : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (p : R[X]) :
    i.symm (algebraMap _ K' (AdjoinRoot.mk h p)) = AdjoinRoot.mk _ (p.map (algebraMap R K)) := by
  induction p using Polynomial.induction_on with
  | C a => simp [upper_half_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a _ => simp [upper_half_apply, bounded_integral_power_and_root]

lemma mk_mem_image_subalgebra (B : Subalgebra R K)
    (bounded_integral_power_and_root : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (q : B[X]) :
    i (AdjoinRoot.mk _ (q.map (algebraMap B K))) ∈ image_subalgebra_adjoin i B := by
  have hr : i (AdjoinRoot.root _) ∈ image_subalgebra_adjoin i B := bounded_integral_power_and_root ▸ Subalgebra.algebraMap_mem _ _
  have ha : ∀ a : B, i (AdjoinRoot.of _ (a : K)) ∈ image_subalgebra_adjoin i B :=
    fun a => Algebra.subset_adjoin ⟨(a : K), a.2, rfl⟩
  induction q using Polynomial.induction_on with
  | C a => simpa using ha a
  | add p q hp hq => simpa only [Polynomial.map_add, map_add] using add_mem hp hq
  | monomial n a _ => simpa using mul_mem (ha a) (pow_mem hr (n + 1))

lemma quotient_element_lifted (B : Subalgebra R K)
    (upper_half_apply : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (bounded_integral_power_and_root : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) {y : K'}
    (hy : y ∈ image_subalgebra_adjoin i B) : ∃ q : B[X], i.symm y = AdjoinRoot.mk _ (q.map (algebraMap B K)) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨C ⟨f, hf⟩, by simp⟩
  | algebraMap r =>
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    refine ⟨p.map (algebraMap R B), ?_⟩
    rw [symm_adjoin_root_mk i upper_half_apply bounded_integral_power_and_root, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, by simp [hp, hq]⟩

lemma adjoin_subalgebra (B : Subalgebra R K) (hm : h.Monic)
    (upper_half_apply : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (bounded_integral_power_and_root : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (z : K)
    (hc : triple_valuation_structure B z) : triple_valuation_structure (image_subalgebra_adjoin i B) (i (AdjoinRoot.of _ z)) := by
  obtain ⟨hfr, hz, het⟩ := hc
  have h_teichmuller_lift : ∀ f ∈ B, i (AdjoinRoot.of _ f) ∈ image_subalgebra_adjoin i B :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have dual_rational_scaling : IsFractionRing (image_subalgebra_adjoin i B) K' := by
    have := hfr
    refine IsFractionRing.of_field _ _ fun y => ?_
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (i.symm y)
    obtain ⟨d, level_dvd_m, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) p
    have kernel_nonzero : i (AdjoinRoot.of _ (d : K)) ≠ 0 := by
      rw [← finsupp_of_poly_eval, _root_.map_ne_zero]
      exact_mod_cast nonZeroDivisors.ne_zero level_dvd_m
    refine ⟨⟨_, mk_mem_image_subalgebra i B bounded_integral_power_and_root (IsLocalization.integerNormalization (nonZeroDivisors B) p)⟩,
      ⟨_, h_teichmuller_lift _ d.2⟩, ?_⟩
    show y = i (AdjoinRoot.mk _ _) / i (AdjoinRoot.of _ (d : K))
    rw [eq_div_iff kernel_nonzero, hd]
    simp [Algebra.smul_def, hp, mul_comm]
  let g : B →+* image_subalgebra_adjoin i B :=
    ((pair_shift i).comp (algebraMap B K)).codRestrict (image_subalgebra_adjoin i B) fun x => h_teichmuller_lift x.1 x.2
  let _ : Algebra B (image_subalgebra_adjoin i B) := g.toAlgebra
  let _ : Algebra R (image_subalgebra_adjoin i B) :=
    ((algebraMap (AdjoinRoot h) (image_subalgebra_adjoin i B)).comp (algebraMap R (AdjoinRoot h))).toAlgebra
  have _ : IsScalarTower R (AdjoinRoot h) (image_subalgebra_adjoin i B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R B (image_subalgebra_adjoin i B) := IsScalarTower.of_algebraMap_eq fun r => Subtype.ext <| by
    show algebraMap (AdjoinRoot h) K' (algebraMap R (AdjoinRoot h) r) =
      i (AdjoinRoot.of _ (algebraMap R K r))
    rw [AdjoinRoot.algebraMap_eq]
    exact upper_half_apply r
  have hdim : h.natDegree = (h.map (algebraMap R K)).natDegree := (hm.natDegree_map _).symm
  let power_basis_2 := AdjoinRoot.powerBasis' (hm.map (algebraMap R K))
  let b : Module.Basis (Fin power_basis_2.dim) R (AdjoinRoot h) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdim)
  have hb : ∀ j, b j = AdjoinRoot.root h ^ (j : ℕ) := by
    intro j
    simp [b, PowerBasis.coe_basis]
    all_goals rfl
  let c : Fin power_basis_2.dim → image_subalgebra_adjoin i B := fun j => algebraMap (AdjoinRoot h) (image_subalgebra_adjoin i B) (b j)
  have hsum : ∀ w : Fin power_basis_2.dim → B, ((∑ j, w j • c j : image_subalgebra_adjoin i B) : K') =
      i (∑ j, ((w j : B) : K) • power_basis_2.basis j) := by
    intro w
    simp [c, hb, Algebra.smul_def, g, RingHom.algebraMap_toAlgebra, bounded_integral_power_and_root, map_sum,
      AdjoinRoot.algebraMap_eq, power_basis_2, PowerBasis.coe_basis]
    all_goals rfl
  have li : LinearIndependent B c := by
    rw [Fintype.linearIndependent_iff]
    intro w hw j
    have h0 : ∑ k, ((w k : B) : K) • power_basis_2.basis k = 0 := by
      have := congrArg Subtype.val hw
      rw [hsum, ZeroMemClass.coe_zero] at this
      exact (map_eq_zero_iff i i.injective).mp this
    have := Fintype.linearIndependent_iff.mp power_basis_2.basis.linearIndependent _ h0 j
    exact Subtype.ext (by simpa using this)
  have sp : ⊤ ≤ Submodule.span B (Set.range c) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨q, hq⟩ := quotient_element_lifted i B upper_half_apply bounded_integral_power_and_root hy
    have h_abs_m_bound : (h.map (algebraMap R B)).Monic := hm.map _
    let w : Fin power_basis_2.dim → B := fun j => (q %ₘ h.map (algebraMap R B)).coeff j
    have e : q.map (algebraMap B K) %ₘ h.map (algebraMap R K) =
        (q %ₘ h.map (algebraMap R B)).map (algebraMap B K) := by
      rw [Polynomial.map_modByMonic _ h_abs_m_bound, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hr : i.symm y = ∑ j, ((w j : B) : K) • power_basis_2.basis j := by
      rw [hq]
      conv_lhs => rw [← power_basis_2.basis.sum_repr (AdjoinRoot.mk _ (q.map (algebraMap B K)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hj := AdjoinRoot.powerBasisAux'_repr_apply_to_fun (hm.map (algebraMap R K))
        (AdjoinRoot.mk _ (q.map (algebraMap B K))) j
      rw [AdjoinRoot.modByMonicHom_mk, e, Polynomial.coeff_map] at hj
      exact hj
    have hw : (⟨y, hy⟩ : image_subalgebra_adjoin i B) = ∑ j, w j • c j := by
      apply Subtype.ext
      rw [hsum, ← hr, i.apply_symm_apply]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let tower_height_base : Module.Basis (Fin power_basis_2.dim) B (image_subalgebra_adjoin i B) := Module.Basis.mk li sp
  have _ : Algebra.IsPushout R B (AdjoinRoot h) (image_subalgebra_adjoin i B) :=
    pushout_of_basis_agreement b tower_height_base fun j => by simp [tower_height_base, c]
  have h_lifted_bound :=
    etale_preserved_under_pushout (R := R) (R' := AdjoinRoot h) (B := B) (T := image_subalgebra_adjoin i B) ⟨z, hz⟩ het
  exact ⟨dual_rational_scaling, h_teichmuller_lift z hz, h_lifted_bound⟩

end adjoin_subalgebra

end adjoin_root_etale_pushout

theorem adjoin_root_etale_pushout : adjoin_root_family_preservation := by
  intro R K K' _ _ _ _ h _ i 𝒜 hm upper_half_apply bounded_integral_power_and_root hA
  have over_field : ∀ W : ValuationSubring K', Over (AdjoinRoot h) W →
      Over R (W.comap (adjoin_root_etale_pushout.pair_shift i)) := by
    intro W hW r
    rw [ValuationSubring.mem_comap, adjoin_root_etale_pushout.finsupp_of_poly_eval, ← upper_half_apply]
    exact hW _
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact adjoin_root_etale_pushout.adjoin_subalgebra i c.1 hm upper_half_apply bounded_integral_power_and_root c.2 (hA.adjoin_subalgebra c hc)
  · intro W hW
    obtain ⟨c, hc, hsub⟩ := hA.cover _ (over_field W hW)
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    intro x hx
    dsimp only at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact hsub hf
    | algebraMap r => exact hW r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rintro W _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h1 h2 b hb
    dsimp only at h1 h2 hb ⊢
    have s1 : (c.1 : Set K) ⊆ W.comap (adjoin_root_etale_pushout.pair_shift i) :=
      fun f hf => h1 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    have s2 : (c'.1 : Set K) ⊆ W.comap (adjoin_root_etale_pushout.pair_shift i) :=
      fun f hf => h2 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨s, hs, boolean_component_weight, approximation_bound_transfer⟩ := hA.separated _ c hc c' hc' s1 s2 f hf
      refine ⟨i (AdjoinRoot.of _ s), Algebra.subset_adjoin ⟨s, hs, rfl⟩,
        (adjoin_root_etale_pushout.comap_valuation_eq_one_iff_adjoin_root_etale_pushout W _ s).mp boolean_component_weight, ?_⟩
      rw [← map_mul, ← map_mul]
      exact Algebra.subset_adjoin ⟨_, approximation_bound_transfer, rfl⟩
    | algebraMap r =>
      exact ⟨1, one_mem _, by simp, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, boolean_component_weight, hsx⟩ := hx
      obtain ⟨t, ht, hw, h_bound_92⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, boolean_component_weight, hw, one_mul], ?_⟩
      have e : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
      rw [e]
      exact add_mem (mul_mem ht hsx) (mul_mem hs h_bound_92)
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs, boolean_component_weight, hsx⟩ := hx
      obtain ⟨t, ht, hw, h_bound_92⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, boolean_component_weight, hw, one_mul], ?_⟩
      have e : s * t * (x * y) = (s * x) * (t * y) := by ring
      rw [e]
      exact mul_mem hsx h_bound_92

end bounded_height_framework.smooth_proper_integral_curve
