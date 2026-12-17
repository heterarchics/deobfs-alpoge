import Proofs.algebraic_independence_transfer_3
import Proofs.galois_descent_theta_functions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.galois_vanishing_ratios
open MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.F (proportional_entries_from)

def projected_sym_set {κ : Type} (p q : κ → ℂ) : Subsemiring (ℂ × ℂ) where
  carrier := {z | ∃ d f : MvPolynomial κ ℤ, aeval q d ≠ 0 ∧ aeval p d * z.1 = aeval p f ∧ aeval q d * z.2 = aeval q f}
  mul_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', f * f', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', d' * f + d * f', by rw [map_mul]; exact mul_ne_zero a a',
    by simp only [map_mul, map_add, ← b, ← b', Prod.fst_add]; ring, by simp only [map_mul, map_add, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨1, 0, by simp⟩

theorem ring_hom_common_zero (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {κ : Type} {ζ : ℂ} {P : Set (κ → ℂ)} (H : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ P, σ ∘ p ∈ P)
    {p q : κ → ℂ} (hp : p ∈ P) {o : κ} (e : p o = ζ) (e' : q o = ζ)
    (h : ∀ f : MvPolynomial κ ℤ, aeval p f = 0 → aeval q f = 0) (F : MvPolynomial κ ℂ) :
    (∀ x ∈ P, eval x F = 0) → eval q F = 0 := by
  classical
  induction hn : F.support.card using Nat.strong_induction_on generalizing F with | _ n ih =>
  intro z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ F.support → R.support ⊆ F.support → m ∈ F.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ F.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  obtain rfl | ne := eq_or_ne F 0
  · simp
  obtain ⟨m, hm⟩ := ne_zero_iff.1 ne
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity, field_extension_rational_function_closure⟩ : ∃ Q : MvPolynomial κ ℂ, F.coeff m • Q = F ∧ Q.coeff m = 1 ∧ Q.support ⊆ F.support ∧
      ∀ x ∈ P, eval x Q = 0 := ⟨(F.coeff m)⁻¹ • F, smul_inv_smul₀ hm F, by simp [hm], support_smul, fun x a => by simp [z x a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → map σ.toRingHom Q - Q = 0
  · have k : ∀ m, Q.coeff m ∈ Subfield.closure {ζ} := fun m => matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.group_action_fixes_z a2 (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) fun σ a =>
        (coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ (a ζ (Subfield.subset_closure rfl)))))
    have r : ∀ u ∈ Subring.closure {ζ}, ∃ f : MvPolynomial κ ℤ, aeval p f = u ∧ aeval q f = u := fun u hu => by
      induction hu using Subring.closure_induction with
      | mem x hx => exact ⟨X o, by simp [e, hx.symm], by simp [e', hx.symm]⟩
      | zero => exact ⟨0, by simp⟩
      | one => exact ⟨1, by simp⟩
      | add _ _ _ _ a b => exact a.elim fun f a => b.elim fun g b => ⟨f + g, by simp [a, b]⟩
      | neg _ _ a => exact a.elim fun f a => ⟨-f, by simp [a]⟩
      | mul _ _ _ _ a b => exact a.elim fun f a => b.elim fun g b => ⟨f * g, by simp [a, b]⟩
    have m1 : ∀ m, (Q.coeff m, Q.coeff m) ∈ projected_sym_set p q := fun m => by
      obtain ⟨u, hu, v, boolean_component_weight, w⟩ := Subfield.mem_closure_iff.1 (k m)
      obtain rfl | v0 := eq_or_ne v 0
      · rw [← w, div_zero]; exact zero_mem _
      obtain ⟨f, f1, f2⟩ := r u hu
      obtain ⟨g, g1, g2⟩ := r v boolean_component_weight
      exact ⟨g, f, g2 ▸ v0, by rw [g1, f1, ← w, mul_div_cancel₀ _ v0], by rw [g2, f2, ← w, mul_div_cancel₀ _ v0]⟩
    obtain ⟨d, f, d0, d1, d2⟩ : ∑ m ∈ Q.support, (Q.coeff m, Q.coeff m) * ∏ i ∈ m.support, (p i, q i) ^ m i ∈ projected_sym_set p q :=
      sum_mem fun m _ => mul_mem (m1 m) (prod_mem fun i _ => pow_mem (show (p i, q i) ∈ projected_sym_set p q from ⟨1, X i, by simp⟩) _)
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Prod.pow_fst, Prod.pow_snd,
      ← eval_eq] at d1 d2
    rw [field_extension_rational_function_closure p hp, mul_zero] at d1
    rw [h f d1.symm, mul_eq_zero, or_iff_right d0] at d2
    rw [← q_bracket_bound, smul_eval, d2, mul_zero]
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((support_map_subset σ.toRingHom Q).trans ev_negation_identity) ev_negation_identity (mem_support_iff.2 hm) (by simp [coeff_map, pm_identity])
  have minimum_exponential_sum_implies_zero_derivative : ∀ x ∈ P, eval x (map σ.toRingHom Q - Q) = 0 := fun x b => by
    rw [map_sub, field_extension_rational_function_closure x b, sub_zero, ← map_zero σ.toRingHom, ← field_extension_rational_function_closure _ (H σ.symm (σ.symm_apply_eq.2 a.symm) x b), map_eval]
    congr 2; funext i; simp
  generalize map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := ne_zero_iff.1 c
  rw [← sub_add_cancel F ((F.coeff j / R.coeff j) • R), map_add, ih _ (Finset.card_lt_card (lt subset_rfl (support_smul.trans r1.1)
    (r1.1 (mem_support_iff.2 hj)) (by simp [hj]))) _ rfl fun x b => by simp [z x b, minimum_exponential_sum_implies_zero_derivative x b], smul_eval,
    ih _ (Finset.card_lt_card r1) R rfl minimum_exponential_sum_implies_zero_derivative, mul_zero, add_zero]

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ}
theorem base_three_property_automorphism_valuation_transfer (C : D.galois_descent_data_approximation_admissibility) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem ring_equiv_fixes_zeta3 (h : is_admissible_algebraic_number C ζ) {σ : ℂ ≃+* ℂ} (e : σ ζ = ζ) : σ (C.ζ 3) = C.ζ 3 :=
  (IntermediateField.adjoin_simple_le_iff (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q =>
    map_ratCast σ q)).2 e h.2
theorem proportional_ratios {κ A : Type} {θ : A → κ → ℂ} {v : κ → ℂ} {x : A} (h : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds v (θ x)) (c₀ : κ) :
    (v c₀ ≠ 0 ↔ θ x c₀ ≠ 0) ∧ ∀ c, v c / v c₀ = proportional_entries_from θ c₀ x c := by
  obtain ⟨s, s0, e⟩ := h
  simp only [proportional_entries_from, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]
  simp [s0]
theorem equiv_preserves_nonvanishing_and_ratio (h : is_admissible_algebraic_number C ζ) {σ : ℂ ≃+* ℂ} (e : σ ζ = ζ) {x x' u} (m : C.is_Galois_equivariant_pair σ x x' u) (c₀) :
    (C.θ 3 x c₀ ≠ 0 ↔ C.θ 3 x' c₀ ≠ 0) ∧ ∀ c, σ (proportional_entries_from (C.θ 3) c₀ x c) = proportional_entries_from (C.θ 3) c₀ x' c := by
  have := proportional_ratios ((C.ex 3 σ three_pos dvd_rfl (ring_equiv_fixes_zeta3 h e)).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 c₀
  exact ⟨σ.map_ne_zero_iff.symm.trans this.1, fun c => (map_div₀ σ _ _).trans (this.2 c)⟩
theorem verschiebung_mul {m l Y} (Λ : AuxiliaryDataStructure C ζ m l Y) {F : Type} (g h : Λ.G) (U : _ → F) : Λ.iterated_power_tower_bounded_height_finiteness h (Λ.iterated_power_tower_bounded_height_finiteness g U) = Λ.iterated_power_tower_bounded_height_finiteness (g * h) U := rfl

theorem fintype_ring_homs_bound (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) : h_linear_dependence_transfer := by
  intro D C ζ hz m l Y Λ c₀ x hx x' hx' U' h0 k_nonneg H
  classical
  have := Fintype.ofFinite Λ.G
  by_contra! ne
  obtain ⟨w, hw⟩ : ∃ w : Fin m × Fin Λ.k → ℂ, ∀ g, ∑ a, w a * U' a - ∑ a, w a * Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ x') a ≠ 0 := by
    by_contra! a
    refine (Finset.prod_ne_zero_iff (s := Finset.univ) (f := fun g : Λ.G =>
      ∑ a : Fin m × Fin Λ.k, (X a * MvPolynomial.C (U' a - Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ x') a) : MvPolynomial _ ℂ))).2 (fun g _ e => ne g (_root_.funext fun b => ?_))
      (MvPolynomial.funext fun w => ?_)
    · simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single b 1)) e
    · obtain ⟨g, e⟩ := a w
      rw [map_prod, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ g) (by simpa [mul_sub] using e)
  generalize ht : ∑ a, w a * U' a = t at hw
  obtain ⟨k, -, hk⟩ := (base_three_property_automorphism_valuation_transfer C).full
  obtain ⟨⟨𝓜, hM⟩, -⟩ := h_algebra_closure_prop D
  have list_to_fin_function : ∀ i, ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, C.θ 3 (multiplicative_action_instance γ y) i = D.twisted_determinant (γ.1.map Int.cast) y ^ (k * 1) * C.θ 3 y i := fun i => ((hk 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2
  obtain ⟨P, hP, eisenstein_e2⟩ := (hk (Λ.j * Fintype.card Λ.G) (∏ g : Λ.G, (t • (fun y => C.θ 3 y c₀) ^ Λ.j -
      ∑ a, w a • fun y => Λ.iterated_power_tower_bounded_height_finiteness g (Λ.b y) a))).1 ⟨(hM _).1 (prod_mem fun g _ => sub_mem
        (𝓜.smul_mem (pow_mem ((hM _).2 ((base_three_property_automorphism_valuation_transfer C).jet_implies c₀)) _) _) (sum_mem fun a _ => 𝓜.smul_mem ((hM _).2 (Λ.jet_implies _)) _)),
      fun γ hγ y hy => by
    rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (Equiv.mulLeft (Λ.ι ⟨γ, hγ⟩)), ← mul_assoc, pow_mul _ (k * Λ.j),
      ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((base_three_property_automorphism_valuation_transfer C).model.ne y hy)
    have mv : ∀ a, Λ.iterated_power_tower_bounded_height_finiteness (Λ.ι ⟨γ, hγ⟩ * g) (Λ.b (multiplicative_action_instance γ y)) a = D.twisted_determinant (γ.1.map Int.cast) y ^ (k * Λ.j) * Λ.iterated_power_tower_bounded_height_finiteness g (Λ.b y) a := fun a =>
      mul_right_cancel₀ (pow_ne_zero Λ.j hi) ((Λ.co_exp_ad_eq_xi ⟨γ, hγ⟩ y hy a.1 (g.1 a.2) i).trans (by
        rw [list_to_fin_function i γ hγ y hy, AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness]; ring))
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, Finset.sum_apply, smul_eq_mul, Equiv.coe_mulLeft, mv, list_to_fin_function c₀ γ hγ y hy,
      mul_sub, Finset.mul_sum]
    exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ => by ring)⟩
  replace eisenstein_e2 : ∀ y ∈ D.X, C.θ 3 y c₀ ≠ 0 → eval (proportional_entries_from (C.θ 3) c₀ y) P = ∏ g, (t - ∑ a, w a * Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ y) a) := fun y a b => by
    rw [show proportional_entries_from (C.θ 3) c₀ y = (C.θ 3 y c₀)⁻¹ • C.θ 3 y from _root_.funext fun _ => div_eq_inv_mul _ _, matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.homogeneous_poly_scaling_analytic_independent_extension hP, ← eisenstein_e2 y a,
      Finset.prod_apply, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, Finset.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum, AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness, AuxiliaryDataStructure.U]
    exact congrArg₂ _ (by rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ b), mul_one])
      (Finset.sum_congr rfl fun _ _ => by rw [inv_pow, div_eq_mul_inv]; ring)
  have ev : ∀ y ∈ D.X, C.θ 3 y c₀ ≠ 0 → ∀ V, eval (Sum.elim (fun o : Option _ => o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) V)
      (∏ g : Λ.G, (MvPolynomial.C t - ∑ a, MvPolynomial.C (w a) * X (.inr (a.1, g.1 a.2))) - rename (fun c => .inl (some c)) P) =
      ∏ g, (t - ∑ a, w a * Λ.iterated_power_tower_bounded_height_finiteness g V a) - ∏ g, (t - ∑ a, w a * Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ y) a) := fun y a b V => by
    rw [map_sub, eval_rename, ← eisenstein_e2 y a b]
    simp [AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness, Function.comp_def]
  have := ring_hom_common_zero a2 (ζ := ζ) (P := {p | ∃ y ∈ D.X, C.θ 3 y c₀ ≠ 0 ∧ ∃ g, p =
      Sum.elim (fun o : Option _ => o.elim ζ (proportional_entries_from (C.θ 3) c₀ y)) (Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ y))}) (by
    rintro σ e _ ⟨y, a, b, g, rfl⟩
    obtain ⟨y', u, mk, -⟩ := (C.ex 3 σ three_pos dvd_rfl (ring_equiv_fixes_zeta3 hz e)).1 y a
    obtain ⟨g', -, hg⟩ := Λ.p_adic_main_theorem σ y y' u e mk
    refine ⟨y', (C.wf _ _ _ _ mk).2.1, (equiv_preserves_nonvanishing_and_ratio hz e mk c₀).1.1 b, g' * g, _root_.funext ?_⟩
    rintro ((_ | c) | a)
    exacts [e, (equiv_preserves_nonvanishing_and_ratio hz e mk c₀).2 c, hg c₀ _ _]) ⟨x, hx, h0, 1, rfl⟩ (o := .inl none) rfl rfl H _ (by
    rintro _ ⟨y, a, b, g, rfl⟩
    rw [ev y a b, ← Equiv.prod_comp (Equiv.mulLeft g) fun g => t - ∑ a, w a * Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ y) a]
    exact sub_self _)
  rw [ev x' hx' k_nonneg, Finset.prod_eq_zero (Finset.mem_univ 1) (sub_eq_zero.2 ht.symm), zero_sub, neg_eq_zero] at this
  exact Finset.prod_ne_zero_iff.2 (fun g _ => hw g) this

end almost_complex_lattice_automorphic.H.galois_vanishing_ratios
