import Proofs.empty_module_15
import Proofs.polynomial_vanishing_height
import Proofs.adjoin_algebraic_closure
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace hilbert_function_degree_bounds.B
open MvPolynomial bounded_polynomial_systems.algebraic_independence_bounding bounded_polynomial_systems.option_elimination_reduction Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem mv_poly_approximation_monotone (h : main_estimates_and_descent g P) (l : g ≤ g' := by omega) : main_estimates_and_descent g' P := (interleaved_element_construction σ σ g g' P P).1 l h
theorem X_is_unit (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) := (interleaved_element_construction σ σ 0 0 0 0).2.2.1 i
theorem base_parameter_b {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : main_estimates_and_descent g (C m : MvPolynomial σ ℤ) := (interleaved_element_construction σ σ g 0 0 0).2.2.2.1 m h
theorem index_three : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := (interleaved_element_construction σ σ g 0 0 0).2.1
theorem box_power : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := base_parameter_b Nat.one_le_two_pow
theorem height_of_sub (h : main_estimates_and_descent g P) (h' : main_estimates_and_descent g Q) : main_estimates_and_descent (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (interleaved_element_construction σ σ g 0 P _).2.2.2.2.2.1 h ((interleaved_element_construction σ σ g 0 Q 0).2.2.2.2.1 h')
theorem height_mul_approximation_height_integral (h : main_estimates_and_descent g P) (h' : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) := (interleaved_element_construction σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem height_of_rename_algebraic_adjoin_dependence (h : main_estimates_and_descent g P) (f : σ → τ) : main_estimates_and_descent g (rename f P) := (interleaved_element_construction σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem height_of_coeff_via_option_equiv {R : MvPolynomial (Option σ) ℤ} (h : main_estimates_and_descent g R) (j) : main_estimates_and_descent g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((interleaved_element_construction σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem precompose_injective {f : σ → τ} (i : f.Injective) (h : bounded_algebraic_dependence g (t ∘ f)) (l : g ≤ g') : bounded_algebraic_dependence g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence b f), (aeval_rename _ _ _).trans c⟩
theorem monotone_upper_algebraic_adjoin_dependence (h : bounded_algebraic_dependence g t) (l : g ≤ g') : bounded_algebraic_dependence g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, mv_poly_approximation_monotone b, c⟩
theorem nontrivial_lower_bound (i : τ) [Nontrivial A] (l : 1 ≤ g) : bounded_rational_expression g t (t i) := ⟨X i, 1, mv_poly_approximation_monotone (X_is_unit i), box_power, by simp, by simp⟩
theorem precompose_monotone (f : σ → τ) {a} (h : bounded_rational_expression g (t ∘ f) a) (l : g ≤ g') : bounded_rational_expression g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence a f), mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : multivariate_polynomial_vanishing_condition := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := objective_function γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), mv_poly_approximation_monotone b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := finite_vanishing_set_exists Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (alg_indep_iff_over_Z_and_Q.2 i)
  · rwa [← aeval_commute_algHom, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← aeval_commute_algHom, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem good_tuple_structure_truncated_gauge_approximation.from_sum_elim_card_bound (F : good_tuple_structure_truncated_gauge_approximation g y w) (q : ∀ i, bounded_rational_expression k (Sum.elim y w) (u i)) (epsilon_choice_satisfies_compatible : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : bounded_algebraic_dependence (aux_bound_exp M (k + 2)) u := by
  choose H H0 derivation_height_bounds matrix_degree_bounds_and_growth using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (filtration_matroid H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence (derivation_height_bounds l) _)
    · exact mv_poly_approximation_monotone (height_of_sub (height_mul_approximation_height_integral (height_of_rename_algebraic_adjoin_dependence (height_of_coeff_via_option_equiv (derivation_height_bounds l) _) _) (X_is_unit _)) box_power)
    · exact height_of_sub (height_mul_approximation_height_integral (height_of_rename_algebraic_adjoin_dependence (hb i) _) (X_is_unit _)) (mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence (ha i) _))
    · exact height_of_sub (height_mul_approximation_height_integral (height_of_rename_algebraic_adjoin_dependence (hb i) _) (X_is_unit _)) box_power)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using cardinality_bound_from_system s i)
  exact ⟨μ, o, m, h L u (combined_system_solution_equivalence.2 ⟨y, w, fun l => ⟨matrix_degree_bounds_and_growth l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem good_tuple_structure_truncated_gauge_approximation.floor_difference (F : good_tuple_structure_truncated_gauge_approximation g y w) (q : ∀ i, bounded_rational_expression k w (u i)) (epsilon_choice_satisfies_compatible : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    bounded_algebraic_dependence (aux_bound_exp (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := alg_indep_not_indep_extension (alg_indep_iff_over_Z_and_Q.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.from_sum_elim_card_bound (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [nontrivial_lower_bound (t := Sum.elim y w) (.inl t) (by omega), precompose_monotone (t := Sum.elim y w) .inr (q l) le_rfl]) epsilon_choice_satisfies_compatible.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (interleaved_element_construction T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, basis_enum i e a⟩

theorem algebraic_identity_TEPQ : height_amplification_under_independence := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine monotone_upper_algebraic_adjoin_dependence (F.from_sum_elim_card_bound (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [precompose_monotone (t := Sum.elim y w) .inr q (by omega), nontrivial_lower_bound (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
    unfold aux_bound_exp
    exact T_inequality_via_sum_indices 8 0 (.pow (.add (.add (.add (.add x .le_of_le_default) .le_of_le_default) (.add (.mul .le_of_le_default x) .le_of_le_default)) .le_of_le_default)
      (.mul .le_of_le_default (.pow (.add (.add (.mul .le_of_le_default x) .le_of_le_default) .le_of_le_default) .le_of_le_default)))

end hilbert_function_degree_bounds.B
