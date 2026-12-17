import Proofs.empty_module_15
import Proofs.valuation_height_axioms
import Proofs.polynomial_height_bounds_3
set_option autoImplicit false

namespace bounded_ackermann_dependence_framework
open MvPolynomial bounded_polynomial_systems.algebraic_independence_bounding bounded_polynomial_systems.option_elimination_reduction hilbert_function_degree_bounds hilbert_function_degree_bounds.B.Z
open Fintype (card)
namespace polynomial_data_structure
theorem le_shift_bound {j R M k : ℕ} (hM : Le j R M) (hk : Le j R k) : Le (j + 4 + 2) R (aux_bound_exp M k) := by
  unfold aux_bound_exp
  exact .pow (Le.mono (.add (.add hk hM) .le_of_le_default) (by omega)) (.mul .le_of_le_default (.pow (.add hM .le_of_le_default) .le_of_le_default))
theorem difference_of_variables_degree_one {σ : Type} (a b : σ) : main_estimates_and_descent 1 (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩
  · simp only [coeff_sub, X, coeff_monomial]
    split_ifs <;> simp
  · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
theorem preserved_under_ring_hom_algebraic_dependence_degree_transfer {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {t : σ → A} (h : bounded_algebraic_dependence g t) : bounded_algebraic_dependence g (φ ∘ t) :=
  let ⟨H, a, b, c⟩ := h; ⟨H, a, b, (aeval_commute_algHom φ t H).symm.trans (by rw [c, map_zero])⟩

variable {L τ κ : Type} [Field L] [CharZero L]
noncomputable def option_polynomial_system (H : κ → MvPolynomial (Option τ) ℤ) (R : MvPolynomial (Option κ) ℤ) (j : ℕ) :
    Option κ ⊕ Option κ → MvPolynomial (Option τ ⊕ κ ⊕ Option κ) ℤ
  | .inl (some l) => rename (fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) (H l)
  | .inl none => rename (fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) R
  | .inr (some l) => rename (.inl ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (some l))) - 1
  | .inr none => rename (.inr ∘ .inl) ((optionEquivLeft ℤ κ R).coeff j) * X (.inr (.inr none)) - 1
variable {H : κ → MvPolynomial (Option τ) ℤ} {R : MvPolynomial (Option κ) ℤ} {j : ℕ}
omit [CharZero L] in
theorem option_system_vanishing_equivalence {c : Option τ → L} : (∃ z, ∀ i, aeval (Sum.elim c z) (option_polynomial_system H R j i) = 0) ↔ ∃ w : κ → L,
    (∀ l, aeval (fun o : Option τ => o.elim (w l) (c ∘ some)) (H l) = 0 ∧ aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      aeval (fun o : Option κ => o.elim (c none) w) R = 0 ∧ aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 := by
  have E : ∀ (z : κ ⊕ Option κ → L) l, (Sum.elim c z ∘ fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) =
    fun o => o.elim (z (.inl l)) (c ∘ some) := fun z l => funext (by rintro (_ | _) <;> rfl)
  have E' : ∀ z : κ ⊕ Option κ → L, (Sum.elim c z ∘ fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) =
    fun o => o.elim (c none) (z ∘ .inl) := fun z => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, Option.forall, option_polynomial_system, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E, E']
  exact ⟨fun ⟨z, s⟩ => ⟨z ∘ .inl, fun l => ⟨s.1.2 l, left_ne_zero_of_mul_eq_one (s.2.2 l)⟩, s.1.1, left_ne_zero_of_mul_eq_one s.2.1⟩,
    fun ⟨w, p, q⟩ => ⟨Sum.elim w fun o => o.elim (aeval w ((optionEquivLeft ℤ κ R).coeff j))⁻¹
      fun l => (aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹, ⟨q.1, fun l => (p l).1⟩, mul_inv_cancel₀ q.2,
        fun l => mul_inv_cancel₀ (p l).2⟩⟩
theorem complex_e_root [Fintype τ] [Fintype κ] {y : τ → L} {w : κ → L} {a : L} {k M : ℕ} (i : AlgebraicIndependent ℚ y) (h : ∀ l, bounded_dependence_with_constant k y (w l))
    (b : main_estimates_and_descent k R) (e : aeval (fun o : Option κ => o.elim a w) R = 0) (n : aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0)
    (hM : card κ + (card κ + 1) ≤ M) : bounded_dependence_with_constant (aux_bound_exp M (k + 2)) y a := by
  choose H H0 derivation_height_bounds matrix_degree_bounds_and_growth using h
  obtain ⟨μ, o, m, h⟩ := B.rel (Option τ) _ _ M (k + 2) (option_polynomial_system H R j) (by simpa only [Fintype.card_sum, Fintype.card_option] using hM) (by
    rintro ((_ | l) | (_ | l))
    · exact mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence b _)
    · exact mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence (derivation_height_bounds l) _)
    · exact height_of_sub (height_mul_approximation_height_integral (height_of_rename_algebraic_adjoin_dependence (height_of_coeff_via_option_equiv b _) _) (X_is_unit _)) box_power
    · exact height_of_sub (height_mul_approximation_height_integral (height_of_rename_algebraic_adjoin_dependence (height_of_coeff_via_option_equiv (derivation_height_bounds l) _) _) (X_is_unit _)) box_power)
    fun Ω _ _ c s i => by
      obtain ⟨w, p, q, r⟩ := option_system_vanishing_equivalence.1 s
      have := encard_cover_bound (u := c ∘ some) (alg_indep_iff_over_Z_and_Q.1 i) (by
        rintro (_ | t)
        exacts [adjoin_algebraic_trans (by rintro _ ⟨l, rfl⟩; exact root_of_bounded_poly_bounded (p l).1 (p l).2) (root_of_bounded_poly_bounded q r), mem_is_adjoin_algebraic ⟨t, rfl⟩])
      simp at this
  exact ⟨μ, o, m, h L _ (option_system_vanishing_equivalence.2 ⟨w, fun l => ⟨matrix_degree_bounds_and_growth l, lead i (H0 l)⟩, e, n⟩)⟩
end polynomial_data_structure

theorem algebraic_identity_TEPQ : height_amplification_under_independence := fun L τ κ _ _ _ _ g y w i card_complement_singleton_eq_d obtain_pair_2 h => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap algebraic_height_dependence.algebraic_closure_Q_ideal_saturation_main_theorems L).injective
  have : Algebra.IsAlgebraic ℤ algebraic_height_dependence.algebraic_closure_Q_ideal_saturation_main_theorems := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 (AlgebraicClosure.isAlgebraic ℚ)
  have descend_2 : ∀ {σ : Type} {u : σ → L}, AlgebraicIndependent algebraic_height_dependence.algebraic_closure_Q_ideal_saturation_main_theorems u → AlgebraicIndependent ℚ u := fun i =>
    alg_indep_iff_over_Z_and_Q.2 (i.restrictScalars (algebraMap ℤ algebraic_height_dependence.algebraic_closure_Q_ideal_saturation_main_theorems).injective_int)
  have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  have n0_cubed_le_n : Le 3 (T 0 g) (2 * g + 1 + 2) := .add (.add (.mul .le_of_le_default x) .le_of_le_default) .le_of_le_default
  have F : B.good_tuple_structure_truncated_gauge_approximation (2 * g) y w := ⟨descend_2 i, by omega, fun l => monotone_upper_algebraic_adjoin_dependence (h l).2 (by omega)⟩
  have relative_trdeg_of_embeddings : ∀ (R : MvPolynomial (Option κ) ℤ) (a : L) (j : ℕ), main_estimates_and_descent (2 * g + 1) R → aeval (fun o : Option κ => o.elim a w) R = 0 →
      aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 → cardinality_bounded_dependence_with_constant y (T 20 g) a := fun R a j b e n =>
    ⟨card_complement_singleton_eq_d.trans (shifted_iterate_le_self _ _), monotone_upper_algebraic_adjoin_dependence (polynomial_data_structure.complex_e_root (M := 2 * g + 1) (descend_2 i) (fun l => monotone_upper_algebraic_adjoin_dependence (h l).2 (by omega)) b e n (by omega))
      (T_inequality_via_sum_indices (3 + 4 + 2) 0 (polynomial_data_structure.le_shift_bound (n0_cubed_le_n.Le_antitone (by omega)) n0_cubed_le_n))⟩
  refine ⟨fun P a b n e => ?_, fun a q => ⟨card_complement_singleton_eq_d.trans (shifted_iterate_le_self _ _), monotone_upper_algebraic_adjoin_dependence (B.algebraic_identity_TEPQ L τ κ _ y w a F (precompose_monotone (t := w) id q (by omega)))
      (T_inequality_via_sum_indices (8 + (3 + 1)) 0 (Le.T 8 (n0_cubed_le_n.Le_antitone (by omega))))⟩,
    fun a cons_none_inr_embedding ⟨_, H, H0, b, e⟩ => relative_trdeg_of_embeddings H a (optionEquivLeft ℤ κ H).natDegree (mv_poly_approximation_monotone b) e (lead (descend_2 cons_none_inr_embedding) H0),
    fun n => monotone_upper_algebraic_adjoin_dependence (F.floor_difference (u := w) (k := 2 * g + 1) (fun l => nontrivial_lower_bound l (by omega)) (by omega) (by omega) fun i => n (i.extendScalars algebraic_height_dependence.algebraic_closure_Q_ideal_saturation_main_theorems))
      (T_inequality_via_sum_indices (3 + 4 + 2) 0 (polynomial_data_structure.le_shift_bound (.mul .le_of_le_default (.mul .le_of_le_default x)) n0_cubed_le_n)),
    fun g1 t => ⟨card_complement_singleton_eq_d, X none - X (some t), sub_ne_zero.2 (X_injective.ne nofun), mv_poly_approximation_monotone (polynomial_data_structure.difference_of_variables_degree_one _ _), by simp⟩,
    fun c e => ⟨card_complement_singleton_eq_d, precompose_injective (f := fun _ : Unit => none) (fun _ _ _ => rfl) (polynomial_data_structure.preserved_under_ring_hom_algebraic_dependence_degree_transfer (algebraMap algebraic_height_dependence.algebraic_closure_Q_ideal_saturation_main_theorems L) e) le_rfl⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, aeval w (P.coeff j) ≠ 0 := not_forall.1 fun z => n (Polynomial.ext fun j => by rw [Polynomial.coeff_map]; exact z j)
  obtain ⟨R, rfl⟩ := (optionEquivLeft ℤ κ).surjective P
  exact relative_trdeg_of_embeddings R a j ((interleaved_element_construction κ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R b) ((optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence a w R).symm.trans e) hj
end bounded_ackermann_dependence_framework
