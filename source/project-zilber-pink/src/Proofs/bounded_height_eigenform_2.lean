import Proofs.automorphic_function_character
import Proofs.ackermann_growth_bound_2
import Proofs.parameter_relation_monotone

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.theta_operator_algebra automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open theta_series_lie_algebra (co at_5 coefficient_sum_type)
open approximation_growth_bounds (E Le growth_param_conditions approximate_function le_R_implies_le_E)
open fast_growing_bounds_algebraic.B (bounded_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)

variable {b b' : ℕ} (l : b ≤ b')
include l
theorem period_structure_conditions.mono {g r M a : ℕ} (h : period_structure_conditions g r M a b) : period_structure_conditions g r M a b' :=
  ⟨h.law, h.low, fun T m => (h.grow_function T m).imp fun _ p => ⟨p.1.trans l, p.2⟩, fun T m => (h.construct_lattice_data T m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
theorem poly_degree_bound_structure.mono {D κ} [Fintype κ] {t : _ → κ → ℂ} {Λ a j 𝒥} (h : poly_degree_bound_structure D t Λ a j b 𝒥) : poly_degree_bound_structure D t Λ a j b' 𝒥 :=
  ⟨h.jet_implies, h.law, h.low, fun y m => (h.construct_lattice_data y m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
theorem diophantine_approximation_data_diophantine_homogeneous_fraction_bounds.mono {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲} (h : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e b) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e b' := ⟨h.1.trans l, h.2.1.trans l, fun _ _ _ => fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds (h.2.2.1 _ _ _) l,
  fun t m A p q i => (h.2.2.2 t m A p q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p)⟩
theorem subset_bounded_height_polynomials_and_eigenform_existence {Γ} : approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ b ⊆ approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ b' := fun _ ⟨k, p, s, f, h, q⟩ =>
  ⟨k, p.trans l, s, f, fun c m => ⟨fun i => fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds ((h c m).1 i) l, (h c m).2⟩, q⟩
omit l
theorem arithmetical_definability {F k R} (g : fast_growing_bounds_algebraic.fast_growing_structure F) (b : growth_param_conditions R) (l : k ≤ 999) : E k R ≤ F R := iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) g b le_rfl l
theorem result_bounded_height_polynomials_and_eigenform_existence (bound_iterated : theta_series_lie_algebra.germ_valuation_axioms) (weight_div_mul_left : theta_series_lie_algebra.pair_product_compatibility_axioms) : def_main_theorem_part1 := by
  rintro fs sc sr up F isomorphism_property_F n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R property_embedding_monotone_in_R cs p_lifts_to_ring q0 rat_matrix_to_real_matrix bal iterated_schwartz_lemma_alg_closed Γ lb δ _ ⟨𝒢, hG, rfl⟩
  have h_block_diag_support : growth_param_conditions (R + M) := iterated_schwartz_lemma_alg_closed.product_with_multiplier.mono le_add_self
  obtain ⟨a, p, fs⟩ := fs g M r (E 95 (R + M)) (iterated_schwartz_lemma_alg_closed.mono le_rfl le_self_add) ⟨approximation_growth_bounds.E_monotone 95 le_add_self, le_R_implies_le_E 95 (property_embedding_monotone_in_R.2.1.trans le_self_add)⟩
  obtain ⟨a', p', j, pj, 𝒥, sc, ms⟩ := sc n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R property_embedding_monotone_in_R cs p_lifts_to_ring q0 rat_matrix_to_real_matrix bal iterated_schwartz_lemma_alg_closed
  rw [approximation_growth_bounds.E_add_cancel] at p fs
  replace up := up n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ a a' j _ 𝒥 (h_block_diag_support.E _) p (approximation_growth_bounds.up p') (approximation_growth_bounds.up pj)
    ((sr n D μ₀ h₀ g r B 𝔲 e R property_embedding_monotone_in_R).mono (approximation_growth_bounds.up (approximation_growth_bounds.E_monotone 3 le_self_add))) fs (sc.mono (approximation_growth_bounds.up le_rfl))
    (fun γ h => ⟨lb.1.1 γ h, let ⟨β, y, δ, δ', z, w, v⟩ := lb.2 γ h; ⟨β, y, δ, ⟨δ', z, w⟩, v⟩⟩) δ
  obtain ⟨π₁, π₂, π, -⟩ := (bound_iterated g' 0).2 g r M
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ μ ∈ affine_set D μ₀, (show matrix_quadratic_form_bounds.triplet_structure (g' + 0) from τ (e.σ μ).2) ∈ theta_series_lie_algebra.extended_siegel_domain g' 0 := fun μ m =>
    ⟨(ms _ (scaled_y0 e m).2.1).1, ms _ (scaled_y0 e m).2.1⟩
  have ev : ∀ μ ∈ affine_set D μ₀, ∀ P, eval (slice_by_index (co M) (fun y => matrix_quadratic_form_bounds.rational_theta_series M (τ y)) (e.σ μ)) (rename (fun k => (π₁ k, (π₂ k).2)) P) =
      eval (co M (reindexed_product_function e τ μ)) P := fun μ m P => by
    rw [eval_rename]
    have : ∀ k : coefficient_sum_type g' 0 M, co M (show matrix_quadratic_form_bounds.triplet_structure (g' + 0) from τ (e.σ μ).2) k = matrix_quadratic_form_bounds.rational_theta_series M (τ (e.σ μ).2) k.2 := by
      rintro ⟨_ | o, c⟩
      exacts [(((bound_iterated g' 0).1 _ (max_bound_bounded_arithmetic_instances_3_2 μ m)).2.2.2 M (none, c)).2, o.1.1.elim0]
    exact congrArg (eval · P) (funext fun k => ((π _ (scaled_y0 e m).1 _ (max_bound_bounded_arithmetic_instances_3_2 μ m) k).trans (congrArg (_ * ·) (this _))).symm)
  have le : E 2 (δ + E (1 + 95) (R + M)) ≤ F (δ + R + M) := by
    have extract_witness_from_existential_bounded_field_degree_framework := h_block_diag_support.mono (show _ ≤ δ + R + M by omega)
    exact (approximation_growth_bounds.E_monotone 2 (approximate_function (k := 1 + 95) extract_witness_from_existential_bounded_field_degree_framework (.add (.le_of_le_R (le_R_implies_le_E _ (by omega))) (.le_of_le_R (approximation_growth_bounds.E_monotone _ (by omega)))))).trans
      ((approximation_growth_bounds.E_add_cancel _ _ _).trans_le (arithmetical_definability isomorphism_property_F extract_witness_from_existential_bounded_field_degree_framework (by norm_num)))
  refine separating_extension (D := D.bot_2) (fun _ => And.left) fun μ m z => ?_
  obtain ⟨P, hP, z⟩ : ∃ P ∈ 𝒢, eval (co M (reindexed_product_function e τ μ)) P ≠ 0 := by
    by_contra! y
    exact z ⟨m, ((weight_div_mul_left g r g' 0).1 _ _).1.2 ⟨(scaled_y0 e m).1, max_bound_bounded_arithmetic_instances_3_2 μ m⟩, y⟩
  obtain ⟨T, u, v⟩ := up (rename _ P) ⟨(hG P hP).1.imp fun _ y => ⟨y.1, y.2.rename_isHomogeneous⟩, fun _ => trivial⟩
  obtain ⟨f, y, w⟩ : ∃ f ∈ T, f μ ≠ 0 := by
    by_contra! y
    exact z ((ev μ m P).symm.trans (v.ge ⟨m, y⟩).2)
  exact ⟨f, subset_bounded_height_polynomials_and_eigenform_existence le (u y), w, fun ν k => (v.le ⟨k.1, (ev ν k.1 P).trans (k.2.2 P hP)⟩).2 f y⟩
end diophantine_approximation_bounds_7.direct_sum_decomposition
