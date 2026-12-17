import Proofs.equiv_polynomial_axioms
import Proofs.spanning_integral_element
set_option autoImplicit false

open MvPolynomial derivation_frame_existence derivation_frame_existence.primcodable_structure
open Filter hiding map
namespace ideal_saturation_main_theorems.E
open floor_interval_norm_bounds

theorem floor_interval_norm_bounds.from_avg (o : auxiliary_data_spectral_sl2_analytic) (wd : bounded_coefficient_characterization) (fourier_coefficient : finite_set_approximation_property_main_implication_chain_5) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → exponential_map_posdef N (Subfield.closure (Set.range y)))
    (hG : ∀ j, (G j).IsHomogeneous d) (hn : n + 1 ≤ N) (g : good_polynomial_structure_ideal_saturation_main_theorems n d a b (matrix_determinant_polynomial_ideal_saturation_main_theorems G)) : ∃ k, exists_nonzero_valuation_condition n a b k (span_2 (algebraMap _ ℂ) G) y := by
  have eval_composed_with_w_nonzero := fun T f => den y (T := T) f
  generalize Subfield.closure (Set.range y) = K at G hG g eval_composed_with_w_nonzero
  obtain ⟨-, -, main_composite_result_height_bounds, primrec2_pair_fst, -⟩ := o.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d K G hG
  obtain ⟨α, hα⟩ := ne_zero_iff.1 g.ne
  have ge : gen G = gen (logHeight_sum_bound d (matrix_determinant_polynomial_ideal_saturation_main_theorems G)) := le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.span_subset_span K _ _ ((Submodule.smul_mem_iff _ hα).1 (primrec2_pair_fst α j))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (main_composite_result_height_bounds β)))
  obtain ⟨⟨-, sum_is_type_fn, mv_poly_add_coeff⟩, sp, -⟩ := g.nice
  rw [← ge] at mv_poly_add_coeff sp
  obtain ⟨T₁, e', γ, f₁, h₁⟩ := fourier_coefficient N n d a b K _ G hn ⟨hG, (o.smooth N _ K _ _ _ G 1 (ge.trans (o.move N K _ 1).1.symm)).2 sum_is_type_fn, mv_poly_add_coeff⟩
  obtain ⟨P, P', pp, on⟩ := basis_repr_decomposition (S := {x | is_pull_family (gen G) (algebraMap K (AlgebraicClosure K)) x}) (sp _ _)
  obtain ⟨ψ⟩ : Nonempty (AlgebraicClosure K →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  choose S wrap_function_as_code hS using fun t : AlgebraicClosure K => product_powers ((Algebra.IsIntegral.isIntegral (R := K) t).map ψ)
  have fin : (T₁ ∪ ⋃ u : Fin N × Fin N, S (P u.1 u.2) ∪ S (P' u.1 u.2)).Finite := f₁.union (Set.finite_iUnion fun u => (wrap_function_as_code _).union (wrap_function_as_code _))
  obtain ⟨U, u0, hU⟩ := eval_composed_with_w_nonzero _ fin
  obtain ⟨k, ⟨⟨nat_index_eq, pair_two_eq_add⟩, pair_three_eq_mul, pair_four_eq_neg⟩, pair_five_eq_inv⟩ := (((h₁.and (eventually_ge_atTop e')).and ((wd _ U 0).2.1.and ((eventually_all_finite fin).2 fun t m =>
    (hU t m).elim fun Q q => (wd _ Q 0).2.1.mono fun k w => (⟨Q, w, q⟩ : primcodable_structure.Val k y (aeval y U * t))))).and
      (eventually_all.2 fun u : Fin N × Fin N => (hS (P u.1 u.2)).and (hS (P' u.1 u.2)))).exists
  refine ⟨k, _, u0, ⟨U, pair_three_eq_mul, rfl⟩, ⟨e', pair_two_eq_add, _, nat_index_eq ℂ _ _ (Set.image_subset_iff.2 fun t m => pair_four_eq_neg t (.inl m))⟩, P.map ψ, P'.map ψ,
    by rw [← Matrix.map_mul, pp, Matrix.map_one _ (map_zero ψ) (map_one ψ)], fun i => ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (eval_map _ _ _).trans ((comp_aeval_apply (P i) ψ (G j)).symm.trans ((congrArg ψ ((on i).2 _ (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero ψ)))
  · exact (pair_five_eq_inv (i, j)).1.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ pair_four_eq_neg t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inl m.1⟩)), h.2⟩
  · exact (pair_five_eq_inv (i, j)).2.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ pair_four_eq_neg t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inr m.1⟩)), h.2⟩

theorem floor_interval_norm_bounds.alg_indep_elim {N T d : ℕ} {J : Type} (y : Fin T → ℂ) (G : J → exponential_map_posdef N ℂ) (im : ∀ j, closure_under_ops_analytic_closure_operations (zero_adjoined_range y) d (G j)) :
    ∃ G₀ : J → exponential_map_posdef N (Subfield.closure (Set.range y)), span_2 (algebraMap _ ℂ) G₀ = G := by
  have : ∀ j, G j ∈ Set.range (map (algebraMap (Subfield.closure (Set.range y)) ℂ)) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, q⟩ := mem_coeffs_iff.1 m
    have z := (im j).2 α
    rw [← q] at z
    refine ⟨⟨c, z.elim (fun z => ?_) fun z => Subfield.subset_closure z⟩, rfl⟩
    rw [z]
    exact zero_mem _
  choose G₀ h using this
  exact ⟨G₀, _root_.funext h⟩

theorem floor_interval_norm_bounds.holds_commutation_under_algebra_map (o : auxiliary_data_spectral_sl2_analytic) (wd : bounded_coefficient_characterization) (gi : complex_equivalence_condition) (fourier_coefficient : finite_set_approximation_property_main_implication_chain_5) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → exponential_map_posdef N ℂ)
    (ap : ∀ e, approximation_sequence n d a b e G) (im : ∀ j, closure_under_ops_analytic_closure_operations (zero_adjoined_range y) d (G j)) : ∃ k, exists_nonzero_valuation_condition n a b k G y := by
  obtain ⟨⟨-, hn⟩, ho, -⟩ := ap 0
  have g := (gi s N n d a b G ho).2 ap
  obtain ⟨G₀, e⟩ := alg_indep_elim y G im
  have hG : ∀ j, (G₀ j).IsHomogeneous d := fun j => IsHomogeneous.of_map (algebraMap _ ℂ).injective (by
    have := ho j
    rw [← e] at this
    exact this)
  have p := (o.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d _ G₀ hG).2.2.2.2.2.2.1 ℂ (algebraMap _ ℂ)
  rw [e] at p
  rw [← p] at g
  rw [← e]
  exact from_avg o wd fourier_coefficient y G₀ hG hn (((o.h_invariance_props s N n d a b _ (matrix_determinant_polynomial_ideal_saturation_main_theorems G₀)).2 ℂ _).1 g)

theorem main_type_signature_conclusion : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → finite_set_approximation_property_main_implication_chain_5 → distance_completeness dependent_solution_bound := by
  intro o e gi fourier_coefficient D
  unfold dependent_solution_bound
  rcases Classical.em (∀ e, approximation_sequence D.n D.d D.a D.b e D.G) with ap | ap
  · rcases Classical.em (∀ j, closure_under_ops_analytic_closure_operations (zero_adjoined_range D.y) D.d (D.G j)) with im | im
    · obtain ⟨k, h⟩ := holds_commutation_under_algebra_map o e.bounded_coeff_char gi fourier_coefficient D.y D.G ap im
      exact ⟨k, fun _ _ _ => h⟩
    · exact ⟨0, fun _ _ q => absurd q im⟩
  · obtain ⟨k, h⟩ := not_forall.1 ap
    exact ⟨k, fun _ q => absurd (q k le_rfl) h⟩

end ideal_saturation_main_theorems.E
