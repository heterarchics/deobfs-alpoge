module
public import Proofs.valuation_dominance_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.number_theoretic_property_implies_schwarz_lemma
open MvPolynomial

private theorem eval_preserves_subfield {E σ : Type} [Field E] (F' : Subfield E) (z : σ → E) (hz : ∀ i, z i ∈ F')
    (P : MvPolynomial σ E) (hP : ∀ m, P.coeff m ∈ F') : eval z P ∈ F' := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun m _ => mul_mem (hP m) (prod_mem fun i _ => pow_mem (hz i) _)

private theorem ring_hom_preserves_subfield_charzero {E ι : Type} [Field E] [CharZero E] (F' : Subfield E)
    (ψ : MvPolynomial ι ℚ →+* E) (frame_derivative_formula : ∀ i, ψ (X i) ∈ F') (g : MvPolynomial ι ℚ) : ψ g ∈ F' := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have h := eq_ratCast (ψ.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h
    rw [h]; exact SubfieldClass.ratCast_mem F' c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (frame_derivative_formula i)

private theorem ring_hom_unique_on_mvpolynomial {ι B : Type} [Field B]
    (f g : MvPolynomial ι ℚ →+* B) (h : ∀ i, f (X i) = g (X i)) (p : MvPolynomial ι ℚ) : f p = g p := by
  have hfg : f = g := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) h
    have h1 := eq_ratCast (f.comp MvPolynomial.C) c
    have h2 := eq_ratCast (g.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  rw [hfg]

theorem specialization_preserves_rational_relations {E C σ K' : Type} [Field E] [Field C] [Algebra E C] [Field K'] [CharZero K']
    (ι : K' →+* C) (y : σ → C) (F' : Subfield E) (S : Finset K')
    (hS : ∀ t ∈ S, ∃ P Q : MvPolynomial σ E, (∀ m, P.coeff m ∈ F') ∧ (∀ m, Q.coeff m ∈ F') ∧ aeval y Q ≠ 0 ∧
      ι t * aeval y Q = aeval y P) :
    ∃ q : MvPolynomial σ E, aeval y q ≠ 0 ∧ ∀ z : σ → E, (∀ i, z i ∈ F') → def_specialization E y z → aeval z q ≠ 0 →
      ∃ φ : Algebra.adjoin ℚ (S : Set K') →+* E, (∀ t, φ t ∈ F') ∧
        ∀ (t : Algebra.adjoin ℚ (S : Set K')) (P Q : MvPolynomial σ E), aeval y Q ≠ 0 →
          ι t * aeval y Q = aeval y P → φ t * aeval z Q = aeval z P := by
  classical
  haveI : CharZero C := charZero_of_injective_ringHom ι.injective
  haveI : CharZero E := (algebraMap E C).charZero
  choose! P Q hP hQ q_in_witt_ideal hPQ using hS
  let q : MvPolynomial σ E := ∏ t ∈ S, Q t
  have hq : aeval y q ≠ 0 := by
    simp only [q, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun t ht => q_in_witt_ideal t ht
  refine ⟨q, hq, fun z h_factorization_3 hspec hqz => ?_⟩
  have h_eval_ne_zero_4 : eval z q ≠ 0 := by rwa [← coe_aeval_eq_eval]
  let L := Localization.Away q
  have hunit : ∀ t : (S : Set K'), IsUnit (algebraMap _ L (Q t)) := fun t =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem Q (show (t : K') ∈ S from t.2)))
      (IsLocalization.Away.algebraMap_isUnit (S := L) q)
  let w : ↥(S : Set K') → L := fun t => algebraMap _ L (P t) * ↑(hunit t).unit⁻¹
  let away_lift_hom : L →+* C := IsLocalization.Away.lift q (g := (aeval y).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  let lifted_ring_hom : L →+* E := IsLocalization.Away.lift q (g := eval z) (isUnit_iff_ne_zero.mpr h_eval_ne_zero_4)
  have h_y_def_4 : ∀ a, away_lift_hom (algebraMap _ L a) = aeval y a := fun a => IsLocalization.Away.lift_eq _ _ a
  have h_ratio_quantity_eq : ∀ a, lifted_ring_hom (algebraMap _ L a) = eval z a := fun a => IsLocalization.Away.lift_eq _ _ a
  have v_le_bound_expr : ∀ h : L, away_lift_hom h = 0 → lifted_ring_hom h = 0 := by
    intro h hh
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q h
    have hY := congrArg away_lift_hom ha
    have hX := congrArg lifted_ring_hom ha
    rw [map_mul, hh, zero_mul, h_y_def_4] at hY
    have ha0 : eval z a = 0 := by rw [← coe_aeval_eq_eval]; exact hspec a hY.symm
    rw [map_mul, map_pow, h_ratio_quantity_eq, h_ratio_quantity_eq, ha0] at hX
    exact (mul_eq_zero.mp hX).resolve_right (pow_ne_zero _ h_eval_ne_zero_4)
  have hw : ∀ t, away_lift_hom (w t) = ι t := fun t => by
    simp only [w, map_mul, map_units_inv, IsUnit.unit_spec, h_y_def_4]
    rw [← div_eq_mul_inv, div_eq_iff (q_in_witt_ideal t t.2)]
    exact (hPQ t t.2).symm
  let θ : MvPolynomial (S : Set K') ℚ →+* L :=
    eval₂Hom ((algebraMap (MvPolynomial σ E) L).comp (algebraMap ℚ (MvPolynomial σ E))) w
  let π : MvPolynomial (S : Set K') ℚ →ₐ[ℚ] Algebra.adjoin ℚ (S : Set K') :=
    aeval fun t => ⟨t, Algebra.subset_adjoin t.2⟩
  have h_pi_aeval : ∀ g, (π g : K') = aeval Subtype.val g := fun g =>
    ring_hom_unique_on_mvpolynomial ((Algebra.adjoin ℚ (S : Set K')).val.toRingHom.comp π.toRingHom)
      (aeval Subtype.val).toRingHom (fun i => by simp [π]) g
  have h_pi_surjective : Function.Surjective (π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')) := by
    intro a
    have hmem : (a : K') ∈ (aeval (R := ℚ) (Subtype.val : ↥(S : Set K') → K')).range := by
      rw [← Algebra.adjoin_eq_range]; exact a.2
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext (by rw [AlgHom.coe_toRingHom, h_pi_aeval]; exact hg)⟩
  have hθ : ∀ g, away_lift_hom (θ g) = ι (aeval Subtype.val g) := fun g =>
    ring_hom_unique_on_mvpolynomial (away_lift_hom.comp θ) (ι.comp (aeval Subtype.val).toRingHom) (fun t => by simp [θ, hw]) g
  let ψ : MvPolynomial (S : Set K') ℚ →+* E := lifted_ring_hom.comp θ
  have existence_of_differentiable_determinant_function : RingHom.ker (π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')) ≤
      RingHom.ker ψ := by
    intro g hg
    rw [RingHom.mem_ker] at hg ⊢
    have hg' : π g = 0 := hg
    have h0 : ι (aeval Subtype.val g) = 0 := by rw [← h_pi_aeval, hg']; simp
    exact v_le_bound_expr _ (by rw [hθ, h0])
  let ρ := (π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')).liftOfSurjective h_pi_surjective ⟨ψ, existence_of_differentiable_determinant_function⟩
  have hρ : ∀ a, ρ a ∈ F' := by
    intro a
    obtain ⟨g, rfl⟩ := h_pi_surjective a
    rw [RingHom.liftOfSurjective_comp_apply]
    refine ring_hom_preserves_subfield_charzero F' ψ (fun t => ?_) g
    simp only [ψ, θ, RingHom.comp_apply, eval₂Hom_X', w, map_mul, map_units_inv, IsUnit.unit_spec, h_ratio_quantity_eq]
    exact mul_mem (eval_preserves_subfield F' z h_factorization_3 _ (hP t t.2))
      (inv_mem (eval_preserves_subfield F' z h_factorization_3 _ (hQ t t.2)))
  refine ⟨ρ, hρ, fun t P' Q' _ hPQ' => ?_⟩
  obtain ⟨g, rfl⟩ := h_pi_surjective t
  rw [RingHom.liftOfSurjective_comp_apply]
  have hgt : ι ((π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')) g : K') = away_lift_hom (θ g) := by
    rw [hθ, AlgHom.coe_toRingHom, h_pi_aeval]
  have h0 := v_le_bound_expr (θ g * algebraMap _ L Q' - algebraMap _ L P') (by
    rw [map_sub, map_mul, h_y_def_4, h_y_def_4, ← hgt, hPQ', sub_self])
  rw [map_sub, map_mul, h_ratio_quantity_eq, h_ratio_quantity_eq, sub_eq_zero] at h0
  simp only [ψ, RingHom.comp_apply, coe_aeval_eq_eval]
  exact h0

end valuation_height_bounds_3.derivation_height_main.number_theoretic_property_implies_schwarz_lemma
