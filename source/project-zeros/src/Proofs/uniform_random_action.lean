module
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.uniform_random_variable_action_projections

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem bijection_preserves_independence {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {E : product_finite_type → Γ'} (h : uniform_random_variable E) {f : Γ' → Δ'}
    (hf : Function.Bijective f) : uniform_random_variable (f ∘ E) :=
  h.comp (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (Equiv.ofBijective f hf))

theorem exists_aux_type_left_insertion (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : product_finite_type → Γ} {X : product_finite_type → Δ}
    (h : uniform_random_variable (shifted_pair A X)) : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair (shifted_pair A U) X) := by
  obtain ⟨U, hU, hi⟩ := exists_independent_rename Φ h.1
  have h3 : uniform_random_variable (shifted_pair U (shifted_pair A X)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hU, h, hi⟩
  exact ⟨U, bijection_preserves_independence h3 (f := fun x => ((x.2.1, x.1), x.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩)⟩

theorem exists_aux_type_right_insertion (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : product_finite_type → Γ} {X : product_finite_type → Δ}
    (h : uniform_random_variable (shifted_pair A X)) : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair A (shifted_pair X U)) := by
  obtain ⟨U, hU, hi⟩ := exists_independent_rename Φ h.1
  have h3 : uniform_random_variable (shifted_pair U (shifted_pair A X)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hU, h, hi⟩
  exact ⟨U, bijection_preserves_independence h3 (f := fun x => (x.2.1, x.2.2, x.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)⟩

theorem bijective_action_preserves_property {Γ' : Type} [Fintype Γ'] {act : Γ' → Δ → Γ'}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : product_finite_type → Γ'} {X : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair A X)) :
    uniform_random_variable (shifted_pair (fun o => act (A o) (X o)) X) := by
  refine bijection_preserves_independence h (f := fun p : Γ' × Δ => (act p.1 p.2, p.2)) ⟨?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rw [(hb d).1 h1]
  · rintro ⟨c, d⟩
    obtain ⟨a, ha⟩ := (hb d).2 c
    exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩

omit [Fintype Γ] [Fintype Δ] in
theorem is_lipschitz_uniform_random_variable_action_projections {Γ' : Type} (Z : product_finite_type → Γ') (u u' : w.A.M.F) : dist (preserves_truncation Z u) (preserves_truncation Z u') ≤ dist u u' := by
  simpa [preserves_truncation] using (katet_metric_space.proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2)).dist_le_mul u u'

omit [Fintype Γ] [Fintype Δ] in
theorem action_invariance_of {fst_projection_fn : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => fst_projection_fn a d)
    (A : product_finite_type → Γ) (X : product_finite_type → Δ) (u : w.A.M.F) :
    preserves_truncation (shifted_pair X fun o => fst_projection_fn (A o) (X o)) u = preserves_truncation (shifted_pair X A) u := by
  refine barycenter_eq_of_equivalent (fun o o' e => ?_) (fun o o' e => ?_) u
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.1, e.2]⟩
  · simp only [Prod.mk.injEq] at e ⊢
    refine ⟨e.1, (h₀ (X o)).1 ?_⟩
    simp only
    rw [e.2, e.1]

theorem le_fst_projection {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {fst_projection_fn : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => fst_projection_fn a d) (hfst : ∀ p d, (act p d).1 = fst_projection_fn p.1 d)
    {ξ : approximation_data_field_sieve_construction w (Γ × Φ)} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le fst_projection_fn (push ξ) y δ := by
  refine ⟨h₀, fun A X h_mul_le_16 => ?_⟩
  obtain ⟨U, hU⟩ := exists_aux_type_left_insertion Φ h_mul_le_16
  obtain ⟨hAU, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_lift_preserves_pair : (fun o => act (shifted_pair A U o) (X o)) =
      shifted_pair (fun o => fst_projection_fn (A o) (X o)) (fun o => (act (A o, U o) (X o)).2) :=
    funext fun o => Prod.ext (hfst _ _) rfl
  have hU' := bijective_action_preserves_property h.1 hU
  rw [h_lift_preserves_pair] at hU'
  obtain ⟨indep_pair_4, -, hi'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU'
  have hd := h.2 (shifted_pair A U) X hU
  rw [h_lift_preserves_pair] at hd
  have w_field_2 : is_nonpositive_on_special_set (y.Y X) := zero_implies_vanishing_under_hypothesis w.A.prod (y.mean X hX)
  have p1 := projection_commutes_with_addition hi.symm (fun _ _ e => congrArg Prod.fst e) w_field_2 (y.fix X hX) (ξ.fix _ hAU)
  have p2 := projection_commutes_with_addition hi'.symm (fun _ _ e => congrArg Prod.fst e) w_field_2 (y.fix X hX) (ξ.fix _ indep_pair_4)
  rw [action_invariance_of h₀] at p2
  rw [push_y_evaluates_component ξ A U hAU, push_y_evaluates_component ξ _ _ indep_pair_4, op_commutativity _ (y.Y X), op_commutativity _ (y.Y X), ← p1, ← p2]
  refine (is_lipschitz_uniform_random_variable_action_projections _ _ _).trans ?_
  rw [op_commutativity (y.Y X), op_commutativity (y.Y X)]
  exact hd

theorem le_snd_projection {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {fst_projection_fn : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = fst_projection_fn a p.1) {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le fst_projection_fn ξ (push y) δ := by
  have h₀ : ∀ d, Function.Bijective fun a => fst_projection_fn a d := fun d => by
    obtain ⟨φ⟩ := ‹Nonempty Φ›
    simpa only [hsnd] using h.1 (d, φ)
  refine ⟨h₀, fun A X h_mul_le_16 => ?_⟩
  obtain ⟨U, hU⟩ := exists_aux_type_right_insertion Φ h_mul_le_16
  obtain ⟨hA, h_x_le_u, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hact : (fun o => act (A o) (shifted_pair X U o)) = fun o => fst_projection_fn (A o) (X o) :=
    funext fun o => hsnd _ _
  have hU' := bijective_action_preserves_property h.1 hU
  rw [hact] at hU'
  obtain ⟨hA', -, hi'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU'
  have hd := h.2 A (shifted_pair X U) hU
  rw [hact] at hd
  have p1 := projection_commutes_with_addition hi (fun _ _ e => congrArg Prod.fst e) (zero_implies_vanishing_under_hypothesis w.A.prod (ξ.mean A hA)) (ξ.fix A hA)
    (y.fix _ h_x_le_u)
  have p2 := projection_commutes_with_addition hi' (fun _ _ e => congrArg Prod.fst e) (zero_implies_vanishing_under_hypothesis w.A.prod (ξ.mean _ hA'))
    (ξ.fix _ hA') (y.fix _ h_x_le_u)
  have e : ∀ u : w.A.M.F, preserves_truncation (shifted_pair (fun o => fst_projection_fn (A o) (X o)) X) u = preserves_truncation (shifted_pair A X) u := by
    intro u
    rw [barycenter_eq_of_equivalent (Z' := shifted_pair X fun o => fst_projection_fn (A o) (X o)) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩), action_invariance_of h₀,
      barycenter_eq_of_equivalent (Z := shifted_pair X A) (Z' := shifted_pair A X) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)]
  rw [e] at p2
  rw [push_y_evaluates_component y X U h_x_le_u, ← p1, ← p2]
  exact (is_lipschitz_uniform_random_variable_action_projections _ _ _).trans hd

theorem le_product_projection {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {fst_projection_fn : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => fst_projection_fn a d)
    (hfst : ∀ p r, (act p r).1 = fst_projection_fn p.1 r.1) {ξ : approximation_data_field_sieve_construction w (Γ × Φ)} {y : approximation_data_field_sieve_construction w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le fst_projection_fn (push ξ) (push y) δ :=
  le_snd_projection (act := fun a r => fst_projection_fn a r.1) (fun _ _ => rfl)
    (le_fst_projection (fst_projection_fn := fun a r => fst_projection_fn a r.1) (fun r => h₀ r.1) hfst h)

end spectral_character_approximation.matrix_word_data.uniform_random_variable_action_projections
