import Proofs.rapid_growth_sequences
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.smoothness_elimination_density.T
open Matrix almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar paired_relation_structure embedding_data_automorphic_transfer_framework is_zariski_dense_subset root_system_parameters transfer_structure_linear_algebra_transfer definable_by_bounded_degree_polynomials Int is_good_basis lift_property_through_extension lam_power_invariance_axioms derivation_as_end)
open matrix_determinant_diophantine_approximation (main_hypothesis_bundle_derivations_valuations_frobenius involutive_structure)
open matrix_determinant_diophantine_approximation.J (equivariant_function_characterization_filtered_ring_approximation meet_infimum_predicate_transfer compatible_structure_canonical_family)
variable {D₀ : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D₀.n ℝ} (t₀ : Fin 2 → sq_matrix D₀.n ℚ) (n w₀ : ℕ)

def local_data_structure_p_adic_valuation_galois_2 (D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (t : Fin 2 → sq_matrix D.n ℚ) (M : ℕ) : Prop :=
  irreducibility_and_nonzero D ∧ D.n ≤ n ∧ theta_functoriality D₀ D ι X X ∧ root_system_parameters D ι t₀ t ∧ 0 < M ∧ 3 ∣ M ∧ M ≤ X ∧ n ≤ X
def uniform_existence (P : (ℕ → ℕ) → ∀ D : data_bundle_almost_complex_lattice_automorphic, (Fin 2 → sq_matrix D.n ℚ) → ℕ → Prop) : Prop :=
  ∃ C, ∀ s, neighborhood_structure C s → ∀ D ι t M, local_data_structure_p_adic_valuation_galois_2 t₀ n D ι (s 0) t M → P s D t M
def small_leading_coefficient : Prop := ∃ c : ℕ, ∀ D ι X t M, local_data_structure_p_adic_valuation_galois_2 t₀ n D ι X t M → ∀ w B, w₀ ∣ w → ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), analytic_set_structure D M w z ∧
  spectral_gap_data D t M B ((X + M + w + 2) ^ c) fun y => z y ≠ 0 → nonvanishing_up_to_scalar ((X + M + w + B + 2) ^ c : ℕ) (z y)
def zero_locus_property : Prop := uniform_existence t₀ n fun s D t M => ∀ P, spectral_gap_data D t M (s 2) (s 0) P → ∃ S, is_zariski_dense_subset D M (s 0) S ∧ ∀ y ∈ S, D.sd y = 0 ∧ P y
def matrix_entry_bounded_approximation : Prop := uniform_existence t₀ n fun s D _ M => ∃ w, w₀ ∣ w ∧ w ≤ s 1 ∧ ∀ r (z : vec_2 D.n ℝ → Fin r → ℂ), analytic_set_structure D M w z → embedding_data_automorphic_transfer_framework D M w z (s 1)
def lie_ideal_dimension_bounds : Prop := uniform_existence t₀ n fun s D t M => ∀ w P, w₀ ∣ w → w ≤ s 1 → (∀ y ∈ D.X, ∃ f, D.symplectic_change_of_basis M w f ∧ f y ≠ 0) →
  spectral_gap_data D t M (s 5) (s 1) P → ∃ (r : ℕ) (u : vec_2 D.n ℝ → Fin r → ℂ) (S : _), analytic_set_structure D M w u ∧ is_zariski_dense_subset D M (s 3) S ∧
    ∀ y ∈ S, P y ∧ nonvanishing_up_to_scalar (s 6) (u y)
def multiplicative_factorization_x : Prop := uniform_existence t₀ n fun s D t M => ∀ (k k' m m' : ℕ) (a : vec_2 D.n ℝ → Fin m → ℂ) (b : vec_2 D.n ℝ → Fin m' → ℂ) M' Δ, 0 < k →
  w₀ ∣ k' → k + k' + m + m' ≤ s 0 → (∀ i, D.symplectic_change_of_basis M k (a · i)) → embedding_data_automorphic_transfer_framework D M' k' b Δ → M' ∣ M →
  (∀ f, D.symplectic_change_of_basis M (k * k') f → Int D.X Set.univ k' f a) → spectral_gap_data D t M (s 5) (s 1) (fun y => nonvanishing_up_to_scalar (s 6) (a y) ∧ nonvanishing_up_to_scalar (s 6) (b y)) →
    ∃ d ρ : ℂ, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (s 7) d ∧ paired_relation_structure D.X (s 7) d k' k (fun y => ρ • a y) b
def approximation_condition_torus_fourier_theta_series : Prop := uniform_existence t₀ n fun s D t M => ∀ w r (z : vec_2 D.n ℝ → Fin r → ℂ), w₀ ∣ w → embedding_data_automorphic_transfer_framework D M w z (s 0) →
  spectral_gap_data D t M (s 5) (s 1) (fun y => nonvanishing_up_to_scalar (s 6) (z y)) → ∃ β lam, transfer_structure_linear_algebra_transfer D M w z β lam (s 3) (s 7)
def hypothesis_structure_nonzero_weights (S : zeta_measure_structure) (C : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℚ) (M Y w : ℕ) {r : ℕ} (z : vec_2 D.n ℝ → Fin r → ℂ) : Prop :=
  w₀ ∣ w ∧ definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) z ∧ ∀ s, neighborhood_structure C s → Y ≤ s 0 → embedding_data_automorphic_transfer_framework D M w z (s 1) ∧
    (∃ β lam, transfer_structure_linear_algebra_transfer D M w z β lam (s 4) (s 17)) ∧ ∀ i, spectral_gap_data D t M (s i) (s 2) fun y => nonvanishing_up_to_scalar (s (i + 10)) (z y)
def ideal_extension_sum (S : zeta_measure_structure) (C : ℕ) : Prop := ∀ D ι Y t M, local_data_structure_p_adic_valuation_galois_2 t₀ n D ι Y t M → ∃ (w r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), hypothesis_structure_nonzero_weights w₀ S C D t M Y w z
variable {t₀ n w₀}

theorem local_data_structure_p_adic_valuation_galois_2.mono {D ι X X' t M} (h : local_data_structure_p_adic_valuation_galois_2 t₀ n D ι X t M) (l : X ≤ X') : local_data_structure_p_adic_valuation_galois_2 t₀ n D ι X' t M :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h; ⟨a, b, monotone_pair_relation_in_Y c l l, d, e, f, g.trans l, i.trans l⟩
theorem nonvanishing_bound_exists (h : descent_approximation_framework.linear_independence_span_bound) (c : main_hypothesis_bundle_derivations_valuations_frobenius D₀ y₀ t₀) (n : ℕ) : ∃ w₀, 0 < w₀ ∧ small_leading_coefficient t₀ n w₀ := by
  obtain ⟨c, w₀, p, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨w₀, p, c, fun D ι X t M ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, m0, ad_J_is_idempotent_cubed, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q M w B m0 ad_J_is_idempotent_cubed d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, equivariant_function_characterization_filtered_ring_approximation.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    monotone_in_bound_schwarz_lemma_monotonicity_3 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem zero_locus_holds (commutator_x : m_def_5) (h : matrix_determinant_diophantine_approximation.vanishing_on_orbit_implies_zero) (c : involutive_structure D₀ y₀ t₀) : zero_locus_property t₀ n := by
  obtain ⟨c, _, -, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨c + n ^ 2, fun s q D ι t M ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, m0, _, l, _⟩ P ⟨k, span_of_algebra_map_image, v, f, nz, p⟩ => ⟨{y | is_pull_family D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j auxiliary_approximation_existence_transcendence_valuation_bounds g fg z => minimal_primes_degree_bound commutator_x fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q _ _ _ (s 2) _
      (compatible_structure_canonical_family L.field_property_instance m0) ?_ (meet_infimum_predicate_transfer (bounded_fn_mul fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.b_matrix_equality_from_gamma 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem bounded_approximation_holds_transfer_approximation (h : matrix_determinant_diophantine_approximation.extension_rank_statement) (c : involutive_structure D₀ y₀ t₀) (p : 0 < w₀) (zp : small_leading_coefficient t₀ n w₀) : matrix_entry_bounded_approximation t₀ n w₀ := by
  obtain ⟨c, _, -, h⟩ := h w₀ p D₀ y₀ t₀ c n
  refine ⟨c, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, m0, ad_J_is_idempotent_cubed, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q M m0 ad_J_is_idempotent_cubed
  have e' : ∀ r (z : vec_2 D.n ℝ → Fin r → ℂ), analytic_set_structure D M w z → embedding_data_automorphic_transfer_framework D M w z (s 1) := fun r z b =>
    transfer_monotone (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem nonvanishing_support_holds (commutator_x : m_def_5) (zp : small_leading_coefficient t₀ n w₀) (property_embedding_monotone_in_R : zero_locus_property t₀ n) : lie_ideal_dimension_bounds t₀ n w₀ := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C, property_embedding_monotone_in_R⟩ := property_embedding_monotone_in_R
  refine ⟨c + C, fun s q D ι t M a w P d l nz p => ?_⟩
  have iterated_schwartz_lemma_alg_closed := a.2.2.2.2.2.2.1
  have := q.b_matrix_equality_from_gamma 0 1
  have := q.b_matrix_equality_from_gamma 1 2
  have := q.b_matrix_equality_from_gamma 2 3
  have := q.b_matrix_equality_from_gamma 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := property_embedding_monotone_in_R _ (q.coprimality_of_Z_up 3).bounded_of_succ D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.tower_le_prod commutator_x z).compose_bounded_search_witness dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, monotone_in_bound_schwarz_lemma_monotonicity_3 ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem existence_nonvanishing_evaluation_transfer_approximation {D : data_bundle_almost_complex_lattice_automorphic} {r M M' w Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (e : embedding_data_automorphic_transfer_framework D M' w z Δ) (d : M' ∣ M) (k : ℕ) :
    ∀ y ∈ D.X, ∃ f, D.symplectic_change_of_basis M (k * w) f ∧ f y ≠ 0 := fun _ m => (Function.ne_iff.1 (implies_nonvanishing_schwarz_lemma_monotonicity e m)).elim fun i n =>
  ⟨_, power_of_bounded_function_q_submodule_and_formal_series (bound_monotone_in_modulus (e.theta_specialization i) d) k, pow_ne_zero k n⟩
theorem mapped_series_eq_zero_iff (commutator_x : m_def_5) (h : lift_property_through_extension) (zp : small_leading_coefficient t₀ n w₀) (em : matrix_entry_bounded_approximation t₀ n w₀) (psi_alpha : lie_ideal_dimension_bounds t₀ n w₀) : multiplicative_factorization_x t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, em⟩ := em
  obtain ⟨C', psi_alpha⟩ := psi_alpha
  refine ⟨c + C + C', fun s q D ι t M a k k' m m' A b M' Δ kappa_injective d l fa prime_bound matrix_fderiv ia p => ?_⟩
  have iterated_schwartz_lemma_alg_closed := a.2.2.2.2.2.2.1
  have := q.b_matrix_equality_from_gamma 0 1
  have := q.b_matrix_equality_from_gamma 1 6
  obtain ⟨w, downward_map, -, e⟩ := em s q.bounded_of_succ D ι t M a
  obtain ⟨r, z, fin2_to_int_embedding, -⟩ := zp.choose_spec D ι _ t M a w 0 downward_map
  obtain ⟨r', u, S, bu, property_embedding_monotone_in_R, hp⟩ := psi_alpha s q.bounded_of_succ D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (existence_nonvanishing_evaluation_transfer_approximation prime_bound matrix_fderiv k) p
  obtain ⟨d, ρ, d0, hz, iterated_power_tower_bounded_height_finiteness⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z fin2_to_int_embedding) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) kappa_injective
    prime_bound.pos.2.2.2.1 (by omega) (condition_monotone_in_K_transfer_approximation property_embedding_monotone_in_R (q.p 1 3 (by omega))) fa (fun i => bound_monotone_in_modulus (prime_bound.theta_specialization i) matrix_fderiv) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), prime_bound.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (existence_of_indexing_transfer_approximation commutator_x prime_bound)
    (fun _ => implies_nonvanishing_schwarz_lemma_monotonicity prime_bound) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.matrix_determinant_and_nullspace.mono hz this, bound_monotone_in_B_transfer_approximation iterated_power_tower_bounded_height_finiteness this⟩
theorem vanishing_iff_original (commutator_x : m_def_5) (h : lam_power_invariance_axioms) (psi_alpha : lie_ideal_dimension_bounds t₀ n w₀) : approximation_condition_torus_fourier_theta_series t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, psi_alpha⟩ := psi_alpha
  refine ⟨c + C, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (commutator_x D).1
  have bounded_of_succ : derivation_as_end D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.b_matrix_equality_from_gamma 0 6
  obtain ⟨r', u, S, bu, property_embedding_monotone_in_R, hp⟩ := psi_alpha s q.bounded_of_succ D ι t M a (w * (w * (derivation_as_end D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact existence_nonvanishing_evaluation_transfer_approximation e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) property_embedding_monotone_in_R
    bu.1 bu.iff hp
  exact ⟨β, lam, relation_monotone_in_K_H h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem existence_bound_constant {S : zeta_measure_structure} (commutator_x : m_def_5) (span_inclusion : matrix_determinant_diophantine_approximation.theta_condition S) (f_preserves_bound : matrix_determinant_diophantine_approximation.growth_param_conditions D₀) (zp : small_leading_coefficient t₀ n w₀) (property_embedding_monotone_in_R : zero_locus_property t₀ n) (em : matrix_entry_bounded_approximation t₀ n w₀)
    (real_span_lie : multiplicative_factorization_x t₀ n w₀) (lm : approximation_condition_torus_fourier_theta_series t₀ n w₀) : ∃ C, ideal_extension_sum t₀ n w₀ S C := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C₁, property_embedding_monotone_in_R⟩ := property_embedding_monotone_in_R
  obtain ⟨C₂, em⟩ := em
  obtain ⟨C₃, real_span_lie⟩ := real_span_lie
  obtain ⟨C₄, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, neighborhood_structure (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, neighborhood_structure (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨rapid_growth_sequence _ Y, canonical_sequence_satisfies_P, rfl, fun _ => neighborhood_structure.upper_tail_sup⟩
  have iterated_schwartz_lemma_alg_closed := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.bounded_of_succ D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have int_weight_to_lie := e m z b
  have w_is_grade_zero := int_weight_to_lie.pos.2.2.2.1
  have := int_weight_to_lie.pos.2.2.2.2
  have := q.b_matrix_equality_from_gamma 0 1
  have := q.b_matrix_equality_from_gamma 1 2
  have := q.b_matrix_equality_from_gamma 2 3
  have := q.b_matrix_equality_from_gamma 2 4
  have := q.b_matrix_equality_from_gamma 4 7
  have matrix_left_inverse := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : spectral_gap_data D t M (r 7) (r 2) fun y => nonvanishing_up_to_scalar (r 8) (z y) := p.compose_bounded_search_witness dvd_rfl le_rfl matrix_left_inverse fun y m h =>
    monotone_in_bound_schwarz_lemma_monotonicity_3 (h (implies_nonvanishing_schwarz_lemma_monotonicity int_weight_to_lie m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, neighborhood_structure (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → spectral_gap_data D t M (s 0) (r 2) fun y => nonvanishing_up_to_scalar (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.b_matrix_equality_from_gamma 0 1
    have := q'.b_matrix_equality_from_gamma 1 7
    have := q'.b_matrix_equality_from_gamma 7 8
    have := q'.b_matrix_equality_from_gamma 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have w_relation_result := e m' z' b'
    have := w_relation_result.pos.2.2.2.2
    replace p' : spectral_gap_data D t M (s 7) (r 2) fun y => nonvanishing_up_to_scalar (s 8) (z' y) := p'.compose_bounded_search_witness dvd_rfl le_rfl matrix_left_inverse fun y m h =>
      monotone_in_bound_schwarz_lemma_monotonicity_3 (h (implies_nonvanishing_schwarz_lemma_monotonicity w_relation_result m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, iterated_power_tower_bounded_height_finiteness⟩ := real_span_lie _ (q.convex_combination_probabilistic_independence_bounds_3 q' g 2 2).bounded_of_succ D ι t M a2 w w m m' z z' M _ w_is_grade_zero d (show _ ≤ r 2 by omega) int_weight_to_lie.theta_specialization w_relation_result dvd_rfl
      (fun f => int_weight_to_lie.int M w f a.2.2.2.2.1) ((p.tower_le_prod commutator_x (p'.compose_bounded_search_witness dvd_rfl (g 7) le_rfl fun _ _ => id)).compose_bounded_search_witness dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨monotone_in_bound_schwarz_lemma_monotonicity_3 h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.compose_bounded_search_witness dvd_rfl (by omega) le_rfl fun y m h => monotone_in_bound_schwarz_lemma_monotonicity_3 (bounded_under_scalar_mul (bound_implies_pointwise_estimate (B := s 9) iterated_power_tower_bounded_height_finiteness δ0 w_is_grade_zero (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := property_embedding_monotone_in_R _ (q.coprimality_of_Z_up 2).bounded_of_succ D ι t M a2 _ (p.compose_bounded_search_witness dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, span_inclusion D M w m z _ A _ (matrix_determinant_diophantine_approximation.J.tower_one_lower_bound f_preserves_bound a.2.2.1) int_weight_to_lie b.2 (condition_monotone_in_K_transfer_approximation h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, spectral_gap_data D t M (s i) (s 2) fun y => nonvanishing_up_to_scalar (s (i + 10)) (z y) := fun i => (key _ (q'.coprimality_of_Z_up i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.b_matrix_equality_from_gamma 0 (i + 1))]))).compose_bounded_search_witness dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := transfer_monotone int_weight_to_lie (ge s q' l 1)
  have := q'.b_matrix_equality_from_gamma 0 1
  exact ⟨e1, lm _ (q'.convex_combination_probabilistic_independence_bounds_3 q' (fun _ => le_rfl) 1 10).bounded_of_succ D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.T
