import Proofs.polynomial_vanishing_height
import Proofs.adjoin_algebraic_closure
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace hilbert_function_degree_bounds.B
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem monotone_in_degree_log_derivative_valuation_pairs_2 (h : bounded_height_number_field_conditions g P) (l : g ≤ g' := by omega) : bounded_height_number_field_conditions g' P := (trace_ball σ σ g g' P P).1 l h
theorem height_of_variable_algebraic_adjoin_dependence (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := (trace_ball σ σ 0 0 0 0).2.2.1 i
theorem base_parameter_b {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) := (trace_ball σ σ g 0 0 0).2.2.2.1 m h
theorem index_three : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := (trace_ball σ σ g 0 0 0).2.1
theorem box_power : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := base_parameter_b Nat.one_le_two_pow
theorem height_of_sub (h : bounded_height_number_field_conditions g P) (h' : bounded_height_number_field_conditions g Q) : bounded_height_number_field_conditions (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (trace_ball σ σ g 0 P _).2.2.2.2.2.1 h ((trace_ball σ σ g 0 Q 0).2.2.2.2.1 h')
theorem height_of_mul (h : bounded_height_number_field_conditions g P) (h' : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) := (trace_ball σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem rename_log_derivative_valuation_pairs (h : bounded_height_number_field_conditions g P) (f : σ → τ) : bounded_height_number_field_conditions g (rename f P) := (trace_ball σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem height_of_coeff_via_option_equiv {R : MvPolynomial (Option σ) ℤ} (h : bounded_height_number_field_conditions g R) (j) : bounded_height_number_field_conditions g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((trace_ball σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem precompose_injective {f : σ → τ} (i : f.Injective) (h : has_small_degree_annihilator g (t ∘ f)) (l : g ≤ g') : has_small_degree_annihilator g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs b f), (aeval_rename _ _ _).trans c⟩
theorem monotone_upper_algebraic_adjoin_dependence (h : has_small_degree_annihilator g t) (l : g ≤ g') : has_small_degree_annihilator g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, monotone_in_degree_log_derivative_valuation_pairs_2 b, c⟩
theorem nontrivial_lower_bound (i : τ) [Nontrivial A] (l : 1 ≤ g) : bounded_rational_expression g t (t i) := ⟨X i, 1, monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_variable_algebraic_adjoin_dependence i), box_power, by simp, by simp⟩
theorem precompose_monotone (f : σ → τ) {a} (h : bounded_rational_expression g (t ∘ f) a) (l : g ≤ g') : bounded_rational_expression g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs a f), monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : poly_property_implication := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := lifts_to_property γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), monotone_in_degree_log_derivative_valuation_pairs_2 b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := orbit_set_is_closed Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (alg_indep_iff_rank_eq_card.2 i)
  · rwa [← eval_analytic_at, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← eval_analytic_at, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem smooth_nonvanishing_theta_structure.main_conclusion (F : smooth_nonvanishing_theta_structure g y w) (q : ∀ i, bounded_rational_expression k (Sum.elim y w) (u i)) (epsilon_choice_satisfies_compatible : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : has_small_degree_annihilator (aux_bound_exp M (k + 2)) u := by
  choose H H0 derivation_height_bounds hermite_polynomial_family using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (main_result H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs (derivation_height_bounds l) _)
    · exact monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_mul (rename_log_derivative_valuation_pairs (height_of_coeff_via_option_equiv (derivation_height_bounds l) _) _) (height_of_variable_algebraic_adjoin_dependence _)) box_power)
    · exact height_of_sub (height_of_mul (rename_log_derivative_valuation_pairs (hb i) _) (height_of_variable_algebraic_adjoin_dependence _)) (monotone_in_degree_log_derivative_valuation_pairs_2 (rename_log_derivative_valuation_pairs (ha i) _))
    · exact height_of_sub (height_of_mul (rename_log_derivative_valuation_pairs (hb i) _) (height_of_variable_algebraic_adjoin_dependence _)) box_power)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using cardinality_bound_from_system s i)
  exact ⟨μ, o, m, h L u (combined_system_solution_equivalence.2 ⟨y, w, fun l => ⟨hermite_polynomial_family l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem smooth_nonvanishing_theta_structure.eval_zero_implies_coefficient_zero (F : smooth_nonvanishing_theta_structure g y w) (q : ∀ i, bounded_rational_expression k w (u i)) (epsilon_choice_satisfies_compatible : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    has_small_degree_annihilator (aux_bound_exp (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := alg_indep_not_indep_extension (alg_indep_iff_rank_eq_card.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.main_conclusion (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [nontrivial_lower_bound (t := Sum.elim y w) (.inl t) (by omega), precompose_monotone (t := Sum.elim y w) .inr (q l) le_rfl]) epsilon_choice_satisfies_compatible.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (trace_ball T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, basis_enum i e a⟩

theorem adjoin_algebraic_of_algebraically_independent : master_axioms := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine monotone_upper_algebraic_adjoin_dependence (F.main_conclusion (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [precompose_monotone (t := Sum.elim y w) .inr q (by omega), nontrivial_lower_bound (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
    unfold aux_bound_exp
    exact T_inequality_via_sum_indices 8 0 (.pow (.add (.add (.add (.add x .le_of_le_default) .le_of_le_default) (.add (.mul .le_of_le_default x) .le_of_le_default)) .le_of_le_default)
      (.mul .le_of_le_default (.pow (.add (.add (.mul .le_of_le_default x) .le_of_le_default) .le_of_le_default) .le_of_le_default)))

end hilbert_function_degree_bounds.B
