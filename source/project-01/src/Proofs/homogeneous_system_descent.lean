import Proofs.good_valuation_transfer
import Proofs.weighted_formal_derivative

set_option autoImplicit false
noncomputable section
open MvPolynomial hiding funext
namespace ideal_saturation_main_theorems.B.asymptotic_height_bound
open ideal_saturation_main_theorems.weighted_derivative_properties hiding index_type_constructor norm constancy
theorem nz {N : ℕ} {A K : Type} [CommRing A] [Field K] {ψ : A →+* K} {z : Fin N → K} {f : exponential_map_posdef N A} (h : eval₂ ψ z f ≠ 0) : f ≠ 0 := fun e => h (by rw [e, eval₂_zero])
section
variable {σ : monomial_kind} {A k J J' : Type} [CommRing A] [Field k] (P P₂ : algebraic_patch_data σ A) (φ : A →+* k) (x : Fin σ.N' → k)
theorem equiv_centers (o : auxiliary_data_spectral_sl2_analytic) [Fintype J'] {G' : J' → exponential_map_posdef σ.N' A} (fg_implies_finite_span : homogeneous_effective_property (σ.r * σ.n) σ.d' 0 0 G')
    (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧ ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (hom₂ : ∀ β, (P₂.h β).IsHomogeneous σ.e ∧ (P₂.u β).IsHomogeneous σ.e ∧ ∀ i, P₂.ψ β i (σ.l β i) = P₂.h β ∧ ∀ j, (P₂.ψ β i j).IsHomogeneous σ.e) (on : is_pull_family (gen G') φ x)
    (V : ∀ (f : exponential_map_posdef σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, is_pull_family (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, P.h β ≠ 0 → eval₂ φ x (P.h β) ≠ 0) (p2_eval_nonzero : ∀ β, P₂.h β ≠ 0 → eval₂ φ x (P₂.h β) ≠ 0)
    (product_at_index_definition : ∀ β β', P.h β ≠ 0 → P₂.h β' ≠ 0 → ∀ w : Fin σ.r × Fin σ.n → _, (∀ a j, adjugate_times_eval φ x (w a) (G' j) = 0) → P₂.eval_2 φ β' x w = P.eval_2 φ β x w) : same_exterior_form G' P P₂ := by
  intro K _ ψ z label_set β β' h h' w hw
  have cr := o.cramer
  obtain ⟨ι, κ, g, -, h4⟩ := fg_implies_finite_span.2.1 K ψ z label_set
  rw [eval₂_mul, mul_ne_zero_iff] at h4
  obtain ⟨μ₀, -, h_sub_ne_zero, -⟩ := differentiability_determinant.extend_derivations_to_adjoin (Matrix.of fun r s => eval₂ ψ z (pderiv s (G' (ι r)))) κ
    (fun h0 => h4.2 ((RingHom.map_det (eval₂Hom ψ z) _).trans h0)) rfl (fun j s => eval₂ ψ z (extended_jacobian_entry (G' ∘ ι) κ j (X s))) _ h4.2
    (fun j => funext fun r => (weighted_derivative_substitution ψ z cr (G' ∘ ι) κ j (G' (ι r))).trans
      ((congrArg (eval₂ ψ z) ((cr _ _ A (G' ∘ ι) κ j).2.1 r)).trans (eval₂_zero _ _)))
    fun j i hi => by
      rw [(cr _ _ A (G' ∘ ι) κ j).2.2.1 i hi]
      split_ifs
      exacts [rfl, eval₂_zero _ _]
  refine term_mul (fun μ => ?_) fun a => (h_sub_ne_zero (w a)).2 (funext fun r => hw a _ (Ideal.subset_span ⟨ι r, rfl⟩))
  obtain ⟨_, _, can⟩ := fg_implies_finite_span.2.2
  obtain ⟨v, _, v1, v2, -⟩ := can.2 k φ x on.1 on.2
  have e := product_at_index_definition β β' (nz h) (nz h') (fun a i => eval₂ φ x (extended_jacobian_entry (G' ∘ ι) κ ((μ₀ ∘ μ) a) (X i))) fun a j => (weighted_derivative_substitution φ x cr _ κ _ _).trans
    (Eq.trans (congrArg (eval₂ φ x) (congrArg Matrix.det (Matrix.ext fun r q => by cases r using Fin.cases <;> rfl)))
      (((((o.gen _ A J' G').1 k φ x).2 on).2 _ v ⟨v1, v2⟩).2.2 (Fin.cons j ι) (Fin.cons (μ₀ (μ a)) κ)))
  have lie_subalgebra_construction := fun β => cramer_numerator_homogeneous P β (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => fg_implies_finite_span.1 _) (hom β).1 (hom β).2.1 fun i => ((hom β).2.2 i).2
  have h_cramer_result := cramer_numerator_homogeneous P₂ β' (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => fg_implies_finite_span.1 _) (hom₂ β').1 (hom₂ β').2.1 fun i => ((hom₂ β').2.2 i).2
  refine (via_cramer_numerator P₂ ψ β' z (G' ∘ ι) κ (μ₀ ∘ μ) cr).trans (Eq.trans ?_ (via_cramer_numerator P ψ β z (G' ∘ ι) κ (μ₀ ∘ μ) cr).symm)
  rw [via_cramer_numerator P₂ φ β' x _ _ _ cr, via_cramer_numerator P φ β x _ _ _ cr, div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ (p2_eval_nonzero β' (nz h')))
    (by rw [eval₂_pow]; exact pow_ne_zero _ (val β (nz h))), ← eval₂_mul, ← eval₂_mul, ← sub_eq_zero, ← eval₂_sub] at e
  rw [div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ h') (by rw [eval₂_pow]; exact pow_ne_zero _ h), ← eval₂_mul, ← eval₂_mul,
    ← sub_eq_zero, ← eval₂_sub]
  exact V _ _ ((h_cramer_result.mul ((hom β).1.pow _)).sub ((lie_subalgebra_construction β).mul ((hom₂ β').1.pow _))) e K ψ z label_set
theorem index_type_constructor (o : auxiliary_data_spectral_sl2_analytic) [Fintype J] {G : J → exponential_map_posdef σ.N A} {G' : J' → exponential_map_posdef σ.N' A} {y : Fin σ.r → Fin σ.N → k} {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d)
    (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧ ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (val_compatibility : ∀ (K : Type) [Field K] (ψ : A →+* K) z, is_pull_family (gen G') ψ z → ∃ β, eval₂ ψ z (P.h β) ≠ 0)
    (V : ∀ (f : exponential_map_posdef σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, is_pull_family (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, P.h β ≠ 0 → eval₂ φ x (P.h β) ≠ 0 ∧ ∀ i, P.scaled_y0 φ β x i = (y i (σ.l β i))⁻¹ • y i) (hy : ∀ i j, eval₂ φ (y i) (G j) = 0) (sf : same_exterior_form G' P P) : patching_condition G G' P := by
  have one : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i, eval₂ ψ z (P.h β) ≠ 0 → P.scaled_y0 ψ β z i (σ.l β i) = 1 := fun ψ z β i h => by
    rw [algebraic_patch_data.scaled_y0, ((hom β).2.2 i).1, div_self h]
  have ev : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i j, eval₂ ψ z (P.h β) ≠ 0 →
      eval₂ ψ z (aeval (P.ψ β i) (G j)) = eval₂ ψ z (P.h β) ^ d * eval₂ ψ (P.scaled_y0 ψ β z i) (G j) := fun ψ z β i j h => by
    rw [← spec_condition_a.gl_one_section_exists ψ _ _ (hG j)]
    refine (eval₂Hom_bind₁ ψ z (P.ψ β i) (G j)).trans (congrArg (eval₂ ψ · (G j)) (funext fun t => ?_))
    exact (mul_div_cancel₀ _ h).symm
  refine ⟨hom, fun K _ ψ z label_set => ⟨val_compatibility K ψ z label_set, fun β h => ⟨fun i => ((o.gen _ A J G).1 K ψ _).1.2
    ⟨fun e => one_ne_zero ((one ψ z β i h).symm.trans (congrFun e _)), fun j => ?_⟩, fun β' h' => ⟨fun i => ⟨P.scaled_y0 ψ β' z i (σ.l β i), funext fun j => ?_⟩,
      sf K ψ z label_set β β' h h'⟩⟩⟩⟩
  · refine (mul_eq_zero.1 ((ev ψ z β i j h).symm.trans (V _ _ ((hG j).aeval _ ((hom β).2.2 i).2) ?_ K ψ z label_set))).resolve_left (pow_ne_zero _ h)
    rw [ev φ x β i j (val β (nz h)).1, (val β (nz h)).2, spec_condition_a.gl_one_section_exists φ _ _ (hG j), hy, mul_zero, mul_zero]
  · have e : ∀ {K : Type} [Field K] (ψ : A →+* K) z, eval₂ ψ z (P.h β) ≠ 0 → eval₂ ψ z (P.h β') ≠ 0 →
        (eval₂ ψ z (P.ψ β' i j * P.h β - P.ψ β' i (σ.l β i) * P.ψ β i j) = 0 ↔ P.scaled_y0 ψ β' z i j = P.scaled_y0 ψ β' z i (σ.l β i) * P.scaled_y0 ψ β z i j) :=
      fun ψ z a b => by
        rw [eval₂_sub, eval₂_mul, eval₂_mul, sub_eq_zero, algebraic_patch_data.scaled_y0, algebraic_patch_data.scaled_y0, algebraic_patch_data.scaled_y0, div_mul_eq_mul_div, div_left_inj' b, ← mul_div_assoc,
          eq_div_iff a]
    refine (e ψ z h h').1 (V _ _ (((((hom β').2.2 i).2 j).mul (hom β).1).sub ((((hom β').2.2 i).2 _).mul (((hom β).2.2 i).2 j)))
      ((e φ x (val β (nz h)).1 (val β' (nz h')).1).2 ?_) K ψ z label_set)
    have t := one φ x β i (val β (nz h)).1
    simp only [(val β (nz h)).2, (val β' (nz h')).2, Pi.smul_apply, smul_eq_mul] at t ⊢
    linear_combination -((y i (σ.l β' i))⁻¹ * y i j) * t
end
variable {k E L J : Type} [Field k] [Field E] [Field L] [Algebra E L] [Algebra k L] {σ : monomial_kind} {p : ℕ} {G' : J → exponential_map_posdef σ.N' E} {P : algebraic_patch_data σ E}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} (h : reduction_data_ambient_hypotheses_valuation_transfer G' P x D ω z)
include h
theorem loc_scale {c : Fin σ.N'} (hc : z c ≠ 0) : reduction_data_ambient_hypotheses_valuation_transfer G' P x D ω ((z c)⁻¹ • z) := by
  have c0 : (z c)⁻¹ ≠ 0 := inv_ne_zero hc
  have sc : ∀ {f : exponential_map_posdef σ.N' E} {d}, f.IsHomogeneous d → aeval ((z c)⁻¹ • z) f = (z c)⁻¹ ^ d * aeval z f := spec_condition_a.gl_one_section_exists (algebraMap E L) _ z
  have q : ∀ {f : exponential_map_posdef σ.N' E} β, f.IsHomogeneous σ.e → aeval ((z c)⁻¹ • z) f / aeval ((z c)⁻¹ • z) (P.h β) = aeval z f / aeval z (P.h β) := fun β t => by
    rw [sc t, sc (h.hom β).1, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
  refine ⟨h.fg_implies_finite_span, ⟨smul_ne_zero c0 h.build_monic_poly.1, fun f d t => ?_⟩, ?_, h.pos, h.hom, h.cover, fun β n => ?_⟩
  · rw [sc t, mul_eq_zero_iff_left (pow_ne_zero _ c0)]
    exact h.build_monic_poly.2 f d t
  · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c0]
    exact h.top
  · rw [show P.scaled_y0 (algebraMap E L) β ((z c)⁻¹ • z) = P.scaled_y0 (algebraMap E L) β z from funext fun i => funext fun j => q β (((h.hom β).2.2 i).2 j),
      q β (h.hom β).2.1, sc (h.hom β).1]
    exact ⟨mul_ne_zero (pow_ne_zero _ c0) (h.val β n).1, (h.val β n).2⟩
theorem constancy (o : auxiliary_data_spectral_sl2_analytic) [CharZero E] [Fintype J] {c : Fin σ.N'} (zc : z c = 1) {η : Fin σ.r × Fin σ.n → L} (bounded_function_finset : IsTranscendenceBasis E η)
    (kill : ∀ u e, D (.inr u) (algebraMap E L e) = 0) (du : ∀ u v : Fin σ.r × Fin σ.n, D (.inr u) (η v) = if u = v then 1 else 0)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → L) (hw : ∀ a j, adjugate_times_eval (algebraMap E L) z (w a) (G' j) = 0) :
    ∃ t, ∀ (P : algebraic_patch_data σ E) x, reduction_data_ambient_hypotheses_valuation_transfer G' P x D ω z → ∀ β, P.h β ≠ 0 → P.eval_2 (algebraMap E L) β z w = t := by
  choose D' hD using fun u => shift_deriv (w := w u - w u c • z) o h.fg_implies_finite_span.1 h.build_monic_poly zc (by simp [zc]) h.top fun j => by
    rw [det_divisible_sub _ _ _ _ (h.fg_implies_finite_span.1 j), hw, (gen_G_is_transcendence_basis o h.fg_implies_finite_span.1 h.build_monic_poly).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero, mul_zero, sub_zero]
  refine ⟨ω * (Matrix.of fun u v : Fin σ.r × Fin σ.n => D' u (η v)).det, fun P x h β n => ?_⟩
  rw [← (h.val β n).2.2, mul_assoc, mul_comm (Matrix.det _), ← Matrix.det_mul, equals_scaled]
  refine congrArg (fun M : Matrix _ _ L => _ * M.det) (Matrix.ext fun u v => Eq.trans ?_ (weighted_derivative_properties.exp o bounded_function_finset (fun u => up (D (.inr u)) (kill u)) du (D' u) _))
  rw [algebraic_patch_data.scaled_y0, Derivation.leibniz_div, parametrized_family_existence _ (hD u), parametrized_family_existence _ (hD u), det_divisible_sub _ _ _ _ (h.hom β).1, det_divisible_sub _ _ _ _ (((h.hom β).2.2 _).2 _)]
  simp only [Matrix.of_apply, smul_eq_mul]
  ring
end ideal_saturation_main_theorems.B.asymptotic_height_bound

namespace ideal_saturation_main_theorems.B
open asymptotic_height_bound in
theorem ambient_hypotheses_imply_descent_conclusion : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → descent_conclusion := by
  intro open_ball k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z₀ fiber_over_set hp₀ hq₀
  have o := open_ball.toauxiliary_data_spectral_sl2_analytic
  have := RingHom.charZero (algebraMap k ℂ)
  have := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hp₀.build_monic_poly.1
  obtain ⟨z, zc, hp, hq⟩ : ∃ z : Fin N' → L, z c = 1 ∧ reduction_data_ambient_hypotheses_valuation_transfer G' P x D ω z ∧ reduction_data_ambient_hypotheses_valuation_transfer G' P₂ x₂ D ω z := ⟨_, inv_mul_cancel₀ hc, loc_scale hp₀ hc, loc_scale hq₀ hc⟩
  clear hp₀ hq₀
  have product_at_index_definition := constancy hp o zc ga.basis (fun u t => by
    rw [((o.derivation_axioms_2 k L).2.2 E).2 p τ δ hb.basis hb.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl)))
    fun u v => (ga.dual (.inr u) (.inr v)).trans (if_congr Sum.inr_injective.eq_iff rfl rfl)
  obtain ⟨T₁, f₁, h₁⟩ := o.prop_finite_descent _ _ _ _ _ E _ G' hp.fg_implies_finite_span
  obtain ⟨T₂, f₂, h₂⟩ := uniform_lifting_and_separation.nz (fun J _ F f h => (o.sat N' E (gen F)).2.2.2.2.1 f fun k _ φ x t => h k φ x (((o.gen _ E J F).1 k φ x).1.1 t))
    (F₀ := G') (H₀ := P.h) fun K _ φ w t => hp.cover K φ w (((o.gen _ E _ G').1 K φ w).1.2 t)
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A τ₁ y₁ G₁ galois_group_eq P₁ P₃ _ sub _ _ g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result => ?_⟩
  have i : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have s : T₁ ∪ T₂ ⊆ Set.range (A.val : A →+* E) := fun t m => ⟨⟨t, sub m⟩, rfl⟩
  generalize (A.val : A →+* E) = ι at i s g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
  have fg_implies_finite_span := h₁ A ι galois_group_eq i (Set.subset_union_left.trans s) g2
  subst g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
  have on := weighted_derivative_properties.gen_G_is_transcendence_basis o hp.fg_implies_finite_span.1 hp.build_monic_poly
  have substitution_preserves_property : ∀ {f : exponential_map_posdef N' A}, f ≠ 0 → map ι f ≠ 0 := fun h e => h (map_injective ι i (e.trans (map_zero _).symm))
  have hm : ∀ (Q : algebraic_patch_data ⟨N, n, d, N', d', r, q, e', l, S⟩ A) x, reduction_data_ambient_hypotheses_valuation_transfer (span_2 ι galois_group_eq) (Q.span_2 ι) x D ω z → ∀ β, (Q.h β).IsHomogeneous e' ∧ (Q.u β).IsHomogeneous e' ∧
      ∀ i, Q.ψ β i (l β i) = Q.h β ∧ ∀ j, (Q.ψ β i j).IsHomogeneous e' := fun Q _ hp β => ⟨.of_map i (hp.hom β).1, .of_map i (hp.hom β).2.1,
    fun t => ⟨map_injective ι i ((hp.hom β).2.2 t).1, fun j => .of_map i (((hp.hom β).2.2 t).2 j)⟩⟩
  have V := fun f t (hf : IsHomogeneous f t) (u : eval₂ ((algebraMap E L).comp ι) z f = 0) =>
    open_ball.cone_finite_set_vanishing _ _ A E _ ι galois_group_eq f i fg_implies_finite_span.2.1 ((hp.build_monic_poly.2 _ t (hf.map ι)).2 ((eval₂_map ι z _ f).trans u))
  have sf : ∀ (Q : algebraic_patch_data ⟨N, n, d, N', d', r, q, e', l, S⟩ A) x, reduction_data_ambient_hypotheses_valuation_transfer (span_2 ι galois_group_eq) (Q.span_2 ι) x D ω z → same_exterior_form galois_group_eq P₁ Q := fun Q x' hq =>
    equiv_centers P₁ Q ((algebraMap E L).comp ι) z o fg_implies_finite_span (hm _ _ hp) (hm _ _ hq)
      (((o.gen _ A _ galois_group_eq).1 L _ z).1.2 ⟨on.1, fun j => (eval₂_map ι z _ _).symm.trans (on.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩) V
      (fun β t => (eval₂_map ι z _ _).symm.trans_ne (hp.val β (substitution_preserves_property t)).1) (fun β t => (eval₂_map ι z _ _).symm.trans_ne (hq.val β (substitution_preserves_property t)).1) fun β β' t t' w hw =>
        (product_at_index_definition w fun u j => (weighted_derivative_properties.weighted_derivative_commutes_with_ring_map _ z _ ι _).trans (hw u j)).elim fun _ ht =>
          ((weighted_derivative_properties.comp_gen_ring_hom_compatibility_3 _ β' z Q ι w).symm.trans (ht _ _ hq β' (substitution_preserves_property t'))).trans ((weighted_derivative_properties.comp_gen_ring_hom_compatibility_3 _ β z P₁ ι w).symm.trans (ht _ _ hp β (substitution_preserves_property t))).symm
  exact ⟨fg_implies_finite_span, index_type_constructor P₁ ((algebraMap E L).comp ι) z o (y := x) (fun j => .of_map i (fiber_over_set.fg_implies_finite_span.1 j)) (hm _ _ hp)
    (fun K _ ψ w t => h₂ A ι i (Set.subset_union_right.trans s) galois_group_eq P₁.h (fun _ => rfl) (fun _ => rfl) K ψ w (((o.gen _ A _ galois_group_eq).1 K ψ w).1.1 t)) V
    (fun β u => ⟨(eval₂_map ι z _ _).symm.trans_ne (hp.val β (substitution_preserves_property u)).1, fun t => (congrFun (weighted_derivative_properties.eval_compose_ring_hom_id_eq_eval _ β z P₁ ι) t).symm.trans ((hp.val β (substitution_preserves_property u)).2.1 t)⟩)
    (fun t j => (eval₂_map ι _ _ _).symm.trans ((fiber_over_set.on t).2 _ (Ideal.subset_span ⟨j, rfl⟩))) (sf _ _ hp), sf _ _ hq⟩
end ideal_saturation_main_theorems.B
