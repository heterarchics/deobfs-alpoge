module
public import Proofs.interpolation_swap_structure
public import Proofs.lipschitz_cone_evaluation
public import Proofs.field_sum_index_bound
public import Proofs.asymptotic_height_bounds
public import Proofs.independent_family_restriction
public import Proofs.vector_family_update

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.option_elimination_and_rearrangement

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

theorem log_one_plus_u_bound {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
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

theorem pair_rearrangement_preserves_property {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : saturation_set → (A × B) × C} (h : proper_analytic_action_data Z) :
    proper_analytic_action_data (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact independent_family_measure.equiv_preserves_valid_config h e

theorem add_group_shift_preserves_property {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : saturation_set → (A × B) × C}
    (h : proper_analytic_action_data Z) (f : B → A) : proper_analytic_action_data (pair_height_add (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : proper_analytic_action_data (pair_height_add (pair_height_add (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    independent_family_measure.equiv_preserves_valid_config h e
  exact independent_family_measure.joint_valid_implies_component_valid h2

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

theorem triple_decomposition (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, saturation_set → uniform_ball D (algebraic_closure_Q_in_C γ)) (h : proper_analytic_action_data (fun o γ => X γ o)) :
    proper_analytic_action_data (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer.independent_family_composition algebraic_closure_Q_in_C (option_elim_position_map pos α₀ y) (option_elim_position_injective hpos hy) X h
  let e : (∀ β, uniform_ball D (algebraic_closure_Q_in_C (option_elim_position_map pos α₀ y β))) ≃
      ((uniform_ball D (algebraic_closure_Q_in_C (pos α₀)) × uniform_ball D (algebraic_closure_Q_in_C y)) × ∀ α : {α // α ≠ α₀}, uniform_ball D (algebraic_closure_Q_in_C (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact independent_family_measure.equiv_preserves_valid_config h1 e

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.option_elimination_and_rearrangement

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap_structure.height_bound_for_large_conductor (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (sigma_or_identity : L ≃ₐ[ℚ] L) (shift_le_out : swap_structure I sigma_or_identity) (q : ℕ), 2 * field_degree_bound_field_galois_approximation sc g ≤ q →
      (w.res p).integrated shift_le_out.E.cur.D.prime_power_vanishing OnePoint.infty q ≤ shift_le_out.E.error_bound_expression_height_bounds_and_constructions (6 * shift_le_out.E.tolerance_epsilon * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := field_single_index_bound hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g r_val σ p κ hypothesis_8 h_decidable_eq_4 K ν h_indexed_family alg_closure_param algebraic_closure_Q_in_C log_scaled_ceil_bound a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi' I sigma_or_identity shift_le_out q hq
  have hx0 : pos α₀ = x := I.pos_eq_x
  subst hx0
  have h_sc_lower_bound : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.h_lower_bound_17
    calc (100 : ℝ) ≤ r_val := h
      _ ≤ r_val ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card shift_le_out.C := by
    have kernel_nonzero : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr kernel_nonzero
    have hpos : 0 < Fintype.card shift_le_out.C := Fintype.card_pos_iff.mpr ⟨shift_le_out.D.c₀⟩
    have h1 := shift_le_out.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC shift_le_out.D.c₀
  have hu : p.1.ι (shift_le_out.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : shift_le_out.E.signed_divisors.τ = σ := shift_le_out.hE.1
    have key : p.1.ι (shift_le_out.E.signed_divisors.τ • shift_le_out.E.ul w₀) = p.1.ι (shift_le_out.E.signed_divisors.τ • shift_le_out.E.ul shift_le_out.E.c₀) := by
      rw [hτ, K.frob, K.frob, shift_le_out.E.ul_c0_eq_zero, shift_le_out.term_mpxtrk, h0, map_zero]
    have := shift_le_out.E.inj key
    rw [shift_le_out.c0_eq] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((shift_le_out.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    option_elimination_and_rearrangement.log_one_plus_u_bound h_sc_lower_bound (NumberField.house_nonneg _) (shift_le_out.D.abs_le_mul_height_one w₀)
  have hDX : shift_le_out.D.signed_divisors.X = X (pos α₀) := shift_le_out.hD.2.2.1
  have h_d_le_pow : shift_le_out.D.signed_divisors.U (.inr ()) = X y := shift_le_out.hD.2.2.2.2.2.1
  have h_eval_ne_prob : shift_le_out.E.signed_divisors.X = X (pos α₀) := shift_le_out.hE.2.2.1
  have hT := option_elimination_and_rearrangement.triple_decomposition algebraic_closure_Q_in_C I.curve_exponent_enumeration_injective (α₀ := α₀) I.y_not_in_range X I.equiv_extension_preserves_injectivity
  have h_cubic : proper_analytic_action_data (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (pos α.1) o),
      shift_le_out.D.signed_divisors.X o, shift_le_out.D.Y o)) := by
    have h := option_elimination_and_rearrangement.pair_rearrangement_preserves_property hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.curve_exponent_enumeration_injective.ne α.2) _ _
    simp only [e1, field_construction_data_main_existence_theorem_3.Y, hDX, h_d_le_pow]
    exact h
  have h_proper_analytic_25 : proper_analytic_action_data (fun t α => Function.update X (pos α₀) (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (pos α) t) := by
    have hb := option_elimination_and_rearrangement.add_group_shift_preserves_property hT
      (fun b => basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C (pos α₀)) (shift_le_out.D.ul w₀ * inv_apply_2 (w.ext_galois_basis 1) b))
    have maps_to_approx : shift_le_out.D.def_height_bounds_and_constructions_4 w₀ = fun o => X (pos α₀) o + basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C (pos α₀)) (shift_le_out.D.ul w₀ * inv_apply_2 (w.ext_galois_basis 1) (X y o)) := by
      funext o
      simp only [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_4, field_construction_data_main_existence_theorem_3.Y, hDX, h_d_le_pow]
      rfl
    have hb' : proper_analytic_action_data (pair_height_add (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (family_update_independence.proper_subtree (fun α => X (pos α)) α₀)) := by
      rw [maps_to_approx]; exact hb
    have h2 := family_update_independence.linear_update_preserves_property (fun α => X (pos α)) α₀ hb'
    have h_sum_elim_eq := Function.update_comp_eq_of_injective' X I.curve_exponent_enumeration_injective α₀ (shift_le_out.D.def_height_bounds_and_constructions_4 w₀)
    have he : (fun t α => Function.update X (pos α₀) (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) α t := by
      funext t α; exact congrFun (congrFun h_sum_elim_eq α) t
    rw [he]; exact h2
  have hus : shift_le_out.U_linearity w₀ = K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (pos α)) := shift_le_out.proper_analytic_action _ h_proper_analytic_25
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g r_val σ p κ K α₀ (fun α => algebraic_closure_Q_in_C (pos α))
    (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α)) I.aux_height_data_2 (fun α => Function.update X (pos α₀) (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (pos α))
    (algebraic_closure_Q_in_C y) shift_le_out.D.signed_divisors.X shift_le_out.D.Y I.aux_height_data (by exact_mod_cast I.ratio) h_cubic (shift_le_out.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (shift_le_out.D.def_height_bounds_and_constructions_4 w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : fin_sum_inclusion (w.field_map p (shift_le_out.U_linearity w₀)) (shift_le_out.E.is_eisenstein_conjugate shift_le_out.E.signed_divisors.X) ≤ 6 * shift_le_out.E.tolerance_epsilon * √sc.T := by
    rw [hus, h_eval_ne_prob, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * shift_le_out.E.tolerance_epsilon * √sc.T := by
    have h_sub_ne_zero := zpow_nonneg valuation_subring_integral.le (-9 : ℤ)
    unfold field_construction_data_main_existence_theorem_3.tolerance_epsilon
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h_sub_ne_zero)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, v_bound, hpr, hxn⟩ := shift_le_out.E_ul_v w₀
  have h_destructured_4 : probability_x (fun o => V₀ o ≠ shift_le_out.E.signed_divisors.V none o + shift_le_out.E.ul w₀ * shift_le_out.E.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [shift_le_out.term_mpxtrk]; exact hpr
  exact shift_le_out.E.bounded_by_error_expr w₀ V₀ v_bound h_destructured_4 (shift_le_out.U_linearity w₀) hxn _ hθ₀ hθ q hq

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
