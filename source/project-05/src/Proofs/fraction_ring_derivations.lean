module
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transcendence_degree_linear_independence
open MvPolynomial TrivSqZeroExt

variable {k : Type} [Field k] {r : ℕ}

abbrev fraction_ring_of_quotient (J : Ideal (MvPolynomial (Fin (r + 1)) k)) : Type :=
  FractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J)

def variables_in_fraction_ring (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime] : Fin (r + 1) → fraction_ring_of_quotient J :=
  fun l => algebraMap _ _ (Ideal.Quotient.mk J (X l))

variable (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]

theorem aeval_equals_quotient_map (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (variables_in_fraction_ring J) p = algebraMap _ (fraction_ring_of_quotient J) (Ideal.Quotient.mk J p) := by
  have h : aeval (variables_in_fraction_ring J) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) (fraction_ring_of_quotient J)).comp
        (Ideal.Quotient.mkₐ k J) :=
    algHom_ext fun l => by simp [variables_in_fraction_ring]
  exact DFunLike.congr_fun h p

theorem aeval_vanishes_iff_in_ideal (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (variables_in_fraction_ring J) p = 0 ↔ p ∈ J := by
  rw [aeval_equals_quotient_map, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem adjoin_variables_is_top_transcendence_degree_linear_independence : IntermediateField.adjoin k (Set.range (variables_in_fraction_ring J)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hmem : ∀ a : MvPolynomial (Fin (r + 1)) k ⧸ J,
      algebraMap _ (fraction_ring_of_quotient J) a ∈ IntermediateField.adjoin k (Set.range (variables_in_fraction_ring J)) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_equals_quotient_map]
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (r + 1)) k ⧸ J) z
  exact div_mem (hmem a) (hmem b)

private theorem derivation_extension_from_jacobian_condition [CharZero k] {L : Type} [Field L] [Algebra k L]
    [Algebra (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsScalarTower k (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsFractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J) L]
    (x : Fin (r + 1) → L) (hxl : ∀ l, x l = algebraMap _ L (Ideal.Quotient.mk J (X l))) (φ : Fin (r + 1) → L)
    (h : ∀ s ∈ J, ∑ l, aeval x (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k L L, ∀ l, D (x l) = φ l := by
  classical
  have hx : ∀ p, aeval x p = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have h' : aeval x = (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) L).comp (Ideal.Quotient.mkₐ k J) :=
      algHom_ext fun l => by simp [hxl]
    exact fun p => DFunLike.congr_fun h' p
  let σ₀ : MvPolynomial (Fin (r + 1)) k →ₐ[k] TrivSqZeroExt L L := aeval fun l => inl (x l) + inr (φ l)
  have h_fst_aeval : ∀ p, (σ₀ p).fst = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have hcomp : (fstHom k L L).comp σ₀ = aeval x := algHom_ext fun l => by simp [σ₀]
    exact fun p => (DFunLike.congr_fun hcomp p).trans (hx p)
  have h_snd_eq_sum : ∀ p, (σ₀ p).snd = ∑ l, aeval x (pderiv l p) * φ l := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [σ₀, algebraMap_eq_inl']
    | add p q hp hq => simp only [map_add, snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hX : (σ₀ (X i)).snd = φ i := by simp [σ₀]
      have hd : ∀ l, aeval x (pderiv l (p * X i)) =
          (if i = l then aeval x p else 0) + x i * aeval x (pderiv l p) := by
        intro l
        rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          aeval_X]
        split_ifs <;> simp [mul_comm]
      rw [map_mul, snd_mul, hp, h_fst_aeval, h_fst_aeval, hX, ← hx, ← hxl, op_smul_eq_mul, smul_eq_mul, Finset.sum_mul]
      simp only [hd, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  have existence_of_differentiable_determinant_function : ∀ s ∈ J, σ₀ s = 0 := fun s hs => by
    ext
    · rw [h_fst_aeval, fst_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
    · rw [h_snd_eq_sum, snd_zero]
      exact h s hs
  let σA : (MvPolynomial (Fin (r + 1)) k ⧸ J) →ₐ[k] TrivSqZeroExt L L := Ideal.Quotient.liftₐ J σ₀ existence_of_differentiable_determinant_function
  have h_sigma_5 : ∀ p, σA (Ideal.Quotient.mk J p) = σ₀ p := fun p => rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J), IsUnit (σA y) := by
    intro y
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (y : MvPolynomial (Fin (r + 1)) k ⧸ J)
    rw [isUnit_iff_isUnit_fst, ← hp, h_sigma_5, h_fst_aeval, isUnit_iff_ne_zero, hp]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (nonZeroDivisors.coe_ne_zero y)
  let stabilizer_fixed_points : L →+* TrivSqZeroExt L L :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (g := σA.toRingHom) hunit
  have h_sigma_f_alg_map : ∀ a, stabilizer_fixed_points (algebraMap _ L a) = σA a := fun a => IsLocalization.lift_eq _ _
  have hfst : ∀ z, (stabilizer_fixed_points z).fst = z := by
    have key : (fstHom k L L).toRingHom.comp stabilizer_fixed_points = RingHom.id _ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (RingHom.ext fun a => ?_)
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (stabilizer_fixed_points (algebraMap _ L _)).fst = algebraMap _ L _
      rw [h_sigma_f_alg_map, h_sigma_5, h_fst_aeval]
    exact fun z => RingHom.congr_fun key z
  have hk : ∀ c : k, stabilizer_fixed_points (algebraMap k L c) = inl (algebraMap k L c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (r + 1)) k ⧸ J) L, h_sigma_f_alg_map, σA.commutes, algebraMap_eq_inl']
    exact congrArg inl (IsScalarTower.algebraMap_apply k _ L c)
  let f : L →ₗ[k] L :=
    { toFun := fun z => (stabilizer_fixed_points z).snd
      map_add' := fun a b => by simp
      map_smul' := fun c z => by
        change (stabilizer_fixed_points (c • z)).snd = c • (stabilizer_fixed_points z).snd
        rw [Algebra.smul_def, map_mul, hk, snd_mul, fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def] }
  refine ⟨Derivation.mk' f fun a b => ?_, fun l => ?_⟩
  · simp [f, snd_mul, hfst, smul_eq_mul]
    ring
  · change (stabilizer_fixed_points (x l)).snd = φ l
    rw [hxl, h_sigma_f_alg_map, h_sigma_5]
    simp [σ₀]

theorem derivation_extension_from_partial_derivatives [CharZero k] (φ : Fin (r + 1) → fraction_ring_of_quotient J)
    (h : ∀ s ∈ J, ∑ l, aeval (variables_in_fraction_ring J) (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k (fraction_ring_of_quotient J) (fraction_ring_of_quotient J), ∀ l, D (variables_in_fraction_ring J l) = φ l :=
  derivation_extension_from_jacobian_condition J (variables_in_fraction_ring J) (fun _ => rfl) φ h

theorem card_bound_by_transcendence_degree [CharZero k] {ι₀ : Type} [Fintype ι₀] (v : ι₀ → Fin (r + 1) → fraction_ring_of_quotient J)
    (boolean_component_weight : LinearIndependent (fraction_ring_of_quotient J) v)
    (h : ∀ j, ∀ s ∈ J, ∑ l, aeval (variables_in_fraction_ring J) (pderiv l s) * v j l = 0) :
    (Fintype.card ι₀ : Cardinal) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (variables_in_fraction_ring J))) := by
  classical
  choose D hD using fun j => derivation_extension_from_partial_derivatives J (v j) (h j)
  have hli : LinearIndependent (fraction_ring_of_quotient J) D := by
    rw [Fintype.linearIndependent_iff] at boolean_component_weight ⊢
    intro g hg
    refine boolean_component_weight g (funext fun l => ?_)
    have hl := congrArg (fun d : Derivation k (fraction_ring_of_quotient J) (fraction_ring_of_quotient J) => d (variables_in_fraction_ring J l)) hg
    simpa [hD, Finset.sum_apply] using hl
  obtain ⟨n, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := fraction_ring_of_quotient J)
    (K := fraction_ring_of_quotient J) (adjoin_variables_is_top_transcendence_degree_linear_independence J)
  obtain ⟨b, -⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := fraction_ring_of_quotient J) hy
  have : Module.Finite (fraction_ring_of_quotient J) (Derivation k (fraction_ring_of_quotient J) (fraction_ring_of_quotient J)) :=
    Module.Finite.of_basis b
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hcard
  rw [adjoin_variables_is_top_transcendence_degree_linear_independence, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast hcard

end valuation_height_bounds_4.derivation_height_main.transcendence_degree_linear_independence
