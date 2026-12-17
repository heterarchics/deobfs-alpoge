import Proofs.diophantine_implication_chains

set_option autoImplicit false
noncomputable section
open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.D
attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems witt_ideal

theorem conditional_positive_result : base_hypotheses_bundle → uniform_degree_bound_existence → finite_orbit_finiteness_condition → finite_classification_over_K_condition → ∀ a b, 0 < a → vanishing_to_gl_transform a b → finite_bertini_kolmogorov_classification_2.theta_algebraicity_bound_property a b := by
  classical
  intro o up perm_cond_apply iterated_power_tower_bounded_height_finiteness a b a0 equiv_fin_to_finsupp N n d K _ _ T fg
  obtain ⟨D, up⟩ := up N d
  choose c hc using fun s => perm_cond_apply a b a0 equiv_fin_to_finsupp s N n D K T fg
  have cl : ∀ s (z : approximate_eigen_valuation s N (AlgebraicClosure K)), ∃ c' : Finset (approximate_eigen_valuation s N K), ∀ F, valuation_scaled_gl_equivalence n D a b T F → ∀ h : GL (Fin N) (AlgebraicClosure K),
      matrix_substitution_polynomial h.val (map (algebraMap K _) F) = z → ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * matrix_substitution_polynomial γ.val F ∈ c' := fun s z => by
    by_cases ex : ∃ F, valuation_scaled_gl_equivalence n D a b T F ∧ ∃ h : GL (Fin N) (AlgebraicClosure K), matrix_substitution_polynomial h.val (map (algebraMap K _) F) = z
    · obtain ⟨F₀, f₀, h₀, e₀⟩ := ex
      refine (iterated_power_tower_bounded_height_finiteness s N n D a b K (AlgebraicClosure K) T F₀ a0 (o.prop_fg_over_q K fg) f₀).imp fun c' q F f h e => q F f ⟨h₀ * h⁻¹, ?_⟩
      rw [Units.val_mul, ← (o.matrix_substitution_polynomial s N _ _).2.1, e₀, ← e, (o.matrix_substitution_polynomial s N _ _).2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (o.matrix_substitution_polynomial s N _ _).1]
    · exact ⟨∅, fun F f h e => (ex ⟨F, f, h, e⟩).elim⟩
  choose c' hc' using cl
  refine ⟨insert ⊥ ((Finset.range (bounded_multi_indices N D).card).biUnion fun s => (c s).biUnion fun z => (c' s z).image (witt_ideal D)), fun I h ln sum_is_type_fn => ?_⟩
  obtain ⟨h', subring_of_pairs⟩ := up n a b K I h
  rcases o.ideal_saturation N n D a b K I a0 h' ln with rfl | ⟨s, hs, F, holds_commutation_under_algebra_map, rfl⟩
  · exact ⟨1, Finset.mem_insert.2 (.inl (o.move N K ⊥ 1).1)⟩
  have e : ∀ (u : Kˣ) (g : GL (Fin N) K), witt_ideal D (C (u : K) * matrix_substitution_polynomial g.val F) = move g (witt_ideal D F) := fun u g =>
    (((o.h_invariance_props s N n D a b K _).1 (((o.h_invariance_props s N n D a b K F).1 holds_commutation_under_algebra_map).1 g).1).2.1 u).2.trans (((o.h_invariance_props s N n D a b K F).1 holds_commutation_under_algebra_map).1 g).2
  have f : valuation_scaled_gl_equivalence n D a b T F := ⟨holds_commutation_under_algebra_map, fun O hO => by
    obtain ⟨g, m⟩ := subring_of_pairs O (sum_is_type_fn O hO)
    have ge := (((o.h_invariance_props s N n D a b K F).1 holds_commutation_under_algebra_map).1 g).1
    obtain ⟨u, p⟩ := ((o.stable_form_prop s N n D a b K O _ ge.additive_map_vanishes_on_closure).1 ge.ne).1
    exact ⟨u, g, p, by rwa [e]⟩⟩
  obtain ⟨k, m⟩ := hc s F f
  obtain ⟨u, γ, w⟩ := hc' s _ F f k rfl
  exact ⟨γ, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨_, w, e u γ⟩⟩⟩)⟩

end ideal_saturation_main_theorems.D
