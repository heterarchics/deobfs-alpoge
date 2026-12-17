module
public import Proofs.interpolation_swap_structure
public import Proofs.low_rank_approximate_existence
public import Proofs.field_sum_inequality
public import Proofs.height_error_bounds
public import Proofs.independent_family_restrict
public import Proofs.vector_family_update

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.option_elimination_and_rearrangement

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

theorem log_one_plus_h_le_T {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos valuation_subring_integral
  push_cast at h2
  nlinarith

theorem pair_rearrangement_preserves_property {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : product_finite_type → (A × B) × C} (h : uniform_random_variable Z) :
    uniform_random_variable (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact independent_family_measure.indep_equiv_map h e

theorem add_group_shift_preserves_property {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : product_finite_type → (A × B) × C}
    (h : uniform_random_variable Z) (f : B → A) : uniform_random_variable (shifted_pair (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : uniform_random_variable (shifted_pair (shifted_pair (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    independent_family_measure.indep_equiv_map h e
  exact independent_family_measure.indep_fst h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

def option_elim_position_map (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem option_elim_position_injective {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (option_elim_position_map pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [option_elim_position_map, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

theorem triple_decomposition (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, product_finite_type → vec_mod_q D (reindexed_Q γ)) (h : uniform_random_variable (fun o γ => X γ o)) :
    uniform_random_variable (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds reindexed_Q (option_elim_position_map pos α₀ y) (option_elim_position_injective hpos hy) X h
  let e : (∀ β, vec_mod_q D (reindexed_Q (option_elim_position_map pos α₀ y β))) ≃
      ((vec_mod_q D (reindexed_Q (pos α₀)) × vec_mod_q D (reindexed_Q y)) × ∀ α : {α // α ≠ α₀}, vec_mod_q D (reindexed_Q (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact independent_family_measure.indep_equiv_map h1 e

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.option_elimination_and_rearrangement

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap_structure.height_bound_for_large_conductor (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation) (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (sigma_or_identity : L ≃ₐ[ℚ] L) (tangent_cone_condition : swap_structure I sigma_or_identity) (q : ℕ), 2 * field_degree_bound_field_galois_approximation sc g ≤ q →
      (w.res p).integrated tangent_cone_condition.E.cur.D.mk_step_function_data OnePoint.infty q ≤ tangent_cone_condition.E.residual_bound_expression (6 * tangent_cone_condition.E.tolerance_epsilon * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := field_single_index_bound hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g r_val σ p κ hypothesis_8 h_decidable_eq_4 K ν h_indexed_family alg_closure_param reindexed_Q log_scaled_ceil_bound a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I sigma_or_identity tangent_cone_condition q hq
  have hx0 : pos α₀ = x := I.pos_eq_x
  subst hx0
  have h_sc_lower_bound : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.h_lower_bound_25
    calc (100 : ℝ) ≤ r_val := h
      _ ≤ r_val ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card tangent_cone_condition.C := by
    have kernel_nonzero_2 : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr kernel_nonzero_2
    have hpos : 0 < Fintype.card tangent_cone_condition.C := Fintype.card_pos_iff.mpr ⟨tangent_cone_condition.D.c₀⟩
    have h1 := tangent_cone_condition.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC tangent_cone_condition.D.c₀
  have hu : p.1.ι (tangent_cone_condition.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : tangent_cone_condition.E.theta_automorphic_forms.τ = σ := tangent_cone_condition.hE.1
    have key : p.1.ι (tangent_cone_condition.E.theta_automorphic_forms.τ • tangent_cone_condition.E.ul w₀) = p.1.ι (tangent_cone_condition.E.theta_automorphic_forms.τ • tangent_cone_condition.E.ul tangent_cone_condition.E.c₀) := by
      rw [hτ, K.frob, K.frob, tangent_cone_condition.E.ul_c0_eq_zero, tangent_cone_condition.term_yvutsn, h0, map_zero]
    have := tangent_cone_condition.E.inj key
    rw [tangent_cone_condition.c0_eq] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((tangent_cone_condition.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    option_elimination_and_rearrangement.log_one_plus_h_le_T h_sc_lower_bound (NumberField.house_nonneg _) (tangent_cone_condition.D.house_bound_by_infinite_places_place_valuation_product_bounds w₀)
  have hDX : tangent_cone_condition.D.theta_automorphic_forms.X = X (pos α₀) := tangent_cone_condition.hD.2.2.1
  have h_d_le_pow : tangent_cone_condition.D.theta_automorphic_forms.U (.inr ()) = X y := tangent_cone_condition.hD.2.2.2.2.2.1
  have h_eval_ne_prob : tangent_cone_condition.E.theta_automorphic_forms.X = X (pos α₀) := tangent_cone_condition.hE.2.2.1
  have hT := option_elimination_and_rearrangement.triple_decomposition reindexed_Q I.curve_exponent_enumeration_injective (α₀ := α₀) I.y_not_in_range X I.unit_interval_measure
  have h_cubic : uniform_random_variable (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (pos α.1) o),
      tangent_cone_condition.D.theta_automorphic_forms.X o, tangent_cone_condition.D.Y o)) := by
    have h := option_elimination_and_rearrangement.pair_rearrangement_preserves_property hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.curve_exponent_enumeration_injective.ne α.2) _ _
    simp only [e1, lattice_search_data.Y, hDX, h_d_le_pow]
    exact h
  have h_proper_analytic_52 : uniform_random_variable (fun t α => Function.update X (pos α₀) (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (pos α) t) := by
    have hb := option_elimination_and_rearrangement.add_group_shift_preserves_property hT
      (fun b => basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q (pos α₀)) (tangent_cone_condition.D.ul w₀ * lift_vec_to_O (w.basis_poly_term 1) b))
    have maps_to_approx : tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀ = fun o => X (pos α₀) o + basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q (pos α₀)) (tangent_cone_condition.D.ul w₀ * lift_vec_to_O (w.basis_poly_term 1) (X y o)) := by
      funext o
      simp only [lattice_search_data.def_height_bounds_and_constructions_4, lattice_search_data.Y, hDX, h_d_le_pow]
      rfl
    have hb' : uniform_random_variable (shifted_pair (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (family_update_independence.proper_subtree (fun α => X (pos α)) α₀)) := by
      rw [maps_to_approx]; exact hb
    have h2 := family_update_independence.independence_via_updated_family (fun α => X (pos α)) α₀ hb'
    have h_sum_elim_eq := Function.update_comp_eq_of_injective' X I.curve_exponent_enumeration_injective α₀ (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀)
    have he : (fun t α => Function.update X (pos α₀) (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) α t := by
      funext t α; exact congrFun (congrFun h_sum_elim_eq α) t
    rw [he]; exact h2
  have hus : tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 w₀ = K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (pos α)) := tangent_cone_condition.proper_analytic_action_2 _ h_proper_analytic_52
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g r_val σ p κ K α₀ (fun α => reindexed_Q (pos α))
    (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α)) I.aux_height_data_5 (fun α => Function.update X (pos α₀) (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (pos α))
    (reindexed_Q y) tangent_cone_condition.D.theta_automorphic_forms.X tangent_cone_condition.D.Y I.aux_height_data_3 (by exact_mod_cast I.ratio) h_cubic (tangent_cone_condition.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (tangent_cone_condition.D.def_height_bounds_and_constructions_4 w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : inner_product_form (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 w₀)) (tangent_cone_condition.E.field_access tangent_cone_condition.E.theta_automorphic_forms.X) ≤ 6 * tangent_cone_condition.E.tolerance_epsilon * √sc.T := by
    rw [hus, h_eval_ne_prob, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * tangent_cone_condition.E.tolerance_epsilon * √sc.T := by
    have h_sub_ne_zero := zpow_nonneg valuation_subring_integral.le (-9 : ℤ)
    unfold lattice_search_data.tolerance_epsilon
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h_sub_ne_zero)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, v_bound_2, hpr, hxn⟩ := tangent_cone_condition.E_ul_v w₀
  have h_destructured_2 : probability_x (fun o => V₀ o ≠ tangent_cone_condition.E.theta_automorphic_forms.V none o + tangent_cone_condition.E.ul w₀ * tangent_cone_condition.E.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [tangent_cone_condition.term_yvutsn]; exact hpr
  exact tangent_cone_condition.E.bounded_by_error_expr w₀ V₀ v_bound_2 h_destructured_2 (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 w₀) hxn _ hθ₀ hθ q hq

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
