module
public import Proofs.valuation_poly_annihilation
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section not_algebraically_independent_wrt_bound
variable {e : ℕ} {ι τ E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

private theorem aeval_optionEquivLeft_eval2 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem not_algebraically_independent_wrt_bound.mono {e' : ℕ} {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : not_algebraically_independent_wrt_bound e W T w) (he : e' ≤ e) :
    not_algebraically_independent_wrt_bound e' W T w :=
  ⟨h.1, fun hx => h.2 (hx.mono he)⟩

theorem from_nonvanishing [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (hs : def_specialization E W w)
    (hind : AlgebraicIndependent E fun t : T => W t)
    (h : ∀ H : MvPolynomial ι ℤ, bounded_height_number_field_structure e H → aeval W H ≠ 0 → aeval w H ≠ 0) : not_algebraically_independent_wrt_bound e W T w := by
  refine ⟨hs, ?_⟩
  rintro ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩
  refine h (rename Subtype.val H) (h_second_component_16.rename _) ?_ ?_
  · rw [aeval_rename]
    intro h0
    apply h_alg_indep_apply
    have h1 : aeval (fun t : T => W t) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := algebraicIndependent_iff.1 hind _ h1
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h2, map_zero])
  · rw [aeval_rename]; exact h_coeff_degree_3

theorem def_specialization.invert_evaluation {W : ι → Ω} {w : ι → E} (hs : def_specialization E W w) (B : MvPolynomial ι E)
    (hB : aeval w B ≠ 0) :
    def_specialization E (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (fun o : Option ι => o.elim (aeval w B)⁻¹ w) := by
  classical
  have hB' : aeval W B ≠ 0 := fun h0 => hB (hs B h0)
  intro Q hQ
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft E ι Q := ⟨_, rfl⟩
  have key : ∀ {A : Type} [Field A] [Algebra E A] (v : ι → A), aeval v B ≠ 0 →
      aeval (fun o : Option ι => o.elim (aeval v B)⁻¹ v) Q * aeval v B ^ p.natDegree =
        aeval v (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * B ^ (p.natDegree - i)) := by
    intro A _ _ v boolean_component_weight
    rw [aeval_optionEquivLeft_eval2, ← hp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have epsilon_bound_v2 : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, map_pow]
    change aeval v (p.coeff i) * ((aeval v) B)⁻¹ ^ i * (aeval v) B ^ p.natDegree = _
    rw [mul_assoc, inv_pow, pow_sub₀ _ boolean_component_weight epsilon_bound_v2, mul_comm (_⁻¹)]
  have h1 := key W hB'
  rw [hQ, zero_mul] at h1
  have h2 := key w hB
  rw [hs _ h1.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB)

theorem nonvanishing_via_algebraic_independence [CharZero E] {W : ι → Ω} {w : ι → E} (hs : def_specialization E W w) (j : τ → ι)
    (hind : AlgebraicIndependent E (W ∘ j)) (hw : ¬ bounded_algebraic_dependence e (w ∘ j)) (A : MvPolynomial ι E)
    (hA : bounded_dependence_with_constant e (W ∘ j) (aeval W A)) (h0 : aeval W A ≠ 0) : aeval w A ≠ 0 := by
  classical
  intro h_submodule_le
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := hA
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => h_alg_indep_apply ((optionEquivLeft ℤ τ).injective (by rw [← hp, h, map_zero]))
  obtain ⟨m, hm⟩ : ∃ m, m = p.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have zero_character_bounded_denominator : q.coeff 0 = p.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have hqa : q.eval₂ (aeval (W ∘ j)).toRingHom (aeval W A) = 0 := by
    rw [aeval_optionEquivLeft_eval2, ← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_coeff_degree_3
    exact (mul_eq_zero.1 h_coeff_degree_3).resolve_left (pow_ne_zero _ h0)
  have key : ∀ {B : Type} [CommRing B] [Algebra E B] (v : ι → B),
      aeval v ((q.map ((MvPolynomial.map (algebraMap ℤ E)).comp (rename j).toRingHom)).eval A) =
        q.eval₂ (aeval (v ∘ j)).toRingHom (aeval v A) := by
    intro B _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := hs _ ((key W).trans hqa)
  rw [key, h_submodule_le, Polynomial.eval₂_at_zero, zero_character_bounded_denominator] at h1
  refine hw ⟨p.trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 hp0, ?_, h1⟩
  rw [Polynomial.trailingCoeff, hp]
  exact h_second_component_16.v_bound_preserved_under_coeff_extraction _

theorem not_algebraically_independent_wrt_bound.aeval_nonzero_transfer [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : not_algebraically_independent_wrt_bound e W T w)
    (hind : AlgebraicIndependent E fun t : T => W t) {a : Ω} (A B : MvPolynomial ι E) (hB : aeval w B ≠ 0)
    (ha : a * aeval W B = aeval W A) (hsize : bounded_dependence_with_constant e (fun t : T => W t) a) (h0 : a ≠ 0) :
    aeval w A ≠ 0 := by
  have hB' : aeval W B ≠ 0 := fun h0 => hB (h.1 B h0)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {F : Type} [Field F] [Algebra E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (X none * rename some A) = u * aeval v A := by
    intro F _ _ v u
    rw [map_mul, aeval_X, aeval_rename]
    rfl
  have ha' : aeval (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (X none * rename some A) = a := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, ← ha]
    field_simp
  have key := nonvanishing_via_algebraic_independence (h.1.invert_evaluation B hB) (fun t : T => some (t : ι)) hind h.2
    (X none * rename some A) (by rw [ha']; exact hsize) (by rw [ha']; exact h0)
  exact fun hA => key (by rw [homogeneous_form_eval_diophantine_approximation_main_2, hA, mul_zero])

end not_algebraically_independent_wrt_bound

theorem bounded_finset_derivation_height_main.mono {g g' : ℕ} {E : Type} [Field E] {V : Finset E} (h : bounded_finset_derivation_height_main g V) (hg : g ≤ g') :
    bounded_finset_derivation_height_main g' V :=
  ⟨h.1.trans hg, fun t ht => (h.2 t ht).mono hg⟩

theorem bounded_finset_derivation_height_main.stab_union {g g' : ℕ} {E : Type} [Field E] [DecidableEq E] {V V' : Finset E} (h : bounded_finset_derivation_height_main g V)
    (h' : bounded_finset_derivation_height_main g' V') : bounded_finset_derivation_height_main (g + g') (V ∪ V') := by
  refine ⟨(Finset.card_union_le V V').trans (Nat.add_le_add h.1 h'.1), fun t ht => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact (h.2 t ht).mono (Nat.le_add_right g g')
  · exact (h'.2 t ht).mono (Nat.le_add_left g' g)

namespace number_field_setup

theorem setup_satisfies_conditions.mono {S : number_field_setup} {g g' : ℕ} {θ : S.k} (h : S.setup_satisfies_conditions g θ) (hg : g ≤ g') : S.setup_satisfies_conditions g' θ := by
  obtain ⟨hι, hD, hL⟩ := h
  obtain ⟨h1, ⟨μ, hμ, hb, hz⟩, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := hD
  refine ⟨hι, ⟨h1, ⟨μ, hμ, hb.mono hg, hz⟩, h3.trans hg, h4.trans hg, h5.trans hg, reduction_coordinate_height_dichotomy.trans hg, fun i => ?_,
    fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := z_sub_x_ne_zero a b l; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := hL j l; exact ⟨q, hq.mono hg, e⟩

theorem good_tuple_condition_transcendence_setup.mono {S : number_field_setup} {g g' : ℕ} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {δ : S.G.pointed_stalk_hom L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (h : S.good_tuple_condition_transcendence_setup g δ o b T) (hg : g ≤ g') : S.good_tuple_condition_transcendence_setup g' δ o b T :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).mono hg⟩

theorem good_element_transcendence_setup.mono {S : number_field_setup} {g g' : ℕ} {θ : S.k} (h : S.good_element_transcendence_setup g θ) (hg : g ≤ g') : S.good_element_transcendence_setup g' θ := by
  obtain ⟨hS, hΛ, K₀, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, Z, orthogonal_pair_l, ζ, T₀, morphism_evaluation_at_points, hloc⟩ := h
  exact ⟨hS.mono hg, hΛ, K₀, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, Z, orthogonal_pair_l, ζ, T₀, morphism_evaluation_at_points.mono hg, hloc⟩

def valuation_data_structure_transcendence_setup.mono {S : number_field_setup} {g g' : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T) (hg : g ≤ g') : S.valuation_data_structure_transcendence_setup g' P o ξ T where
  H := Ψ.H
  Q := Ψ.Q
  η := Ψ.η
  p := Ψ.p
  lam := Ψ.lam
  n := Ψ.n
  V := Ψ.V
  sized := Ψ.sized.mono hg
  basis := Ψ.basis
  map_4 := ⟨Ψ.map_4.1, Ψ.map_4.2.1, fun l => (Ψ.map_4.2.2 l).mono hg⟩
  frobenius_twisted_eq := Ψ.frobenius_twisted_eq
  approximation_closed_under_subtraction := by obtain ⟨o', b, T', h⟩ := Ψ.approximation_closed_under_subtraction; exact ⟨o', b, T', h.mono hg⟩
  le := Ψ.le
  exists_mth_root_in_idele_group := Ψ.exists_mth_root_in_idele_group
  index := ⟨Ψ.index.1, Ψ.index.2.1.trans hg, Ψ.index.2.2⟩
  constants := ⟨Ψ.constants.1.mono hg, Ψ.constants.2.1.trans hg, Ψ.constants.2.2⟩
  frame := Ψ.frame
  h_col_matrix_zero := Ψ.h_col_matrix_zero
  basis_decomposition_implies_property := Ψ.basis_decomposition_implies_property

end number_field_setup
end valuation_height_bounds_4.derivation_height_main
