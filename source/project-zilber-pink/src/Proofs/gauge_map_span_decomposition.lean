import Proofs.shimura_motivic_growth_conditions
import Proofs.rational_bounded_decomposition
import Proofs.adjoint_lie_algebra_2
import Proofs.lie_algebra_bilinear_form

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition.bounded_rational_matrix_shadowing_orbit_matrix_bounds
open Matrix Complex almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_forms_lie_algebra.B theta_series_lie_algebra.axiom_dimension_formula theta_series_lie_algebra.LT.block_matrix_bilinear
open matrix_quadratic_form_bounds (triplet_structure matrix_over Lie fin_g_coproduct cast_to_complex symm_implies)
open theta_series_lie_algebra (extended_siegel_domain map_finset_sum_matrix combine_integrals real_cast_bound_at_level toC cons_bit)
open approximation_growth_bounds (E Le)
open fast_growing_bounds_algebraic.B (bounded_mul_monotonicity_growth_bounds theorem_height_additivity bounded_monotone_monotonicity_growth_bounds morphism_data_spectral_diophantine_framework)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ}

theorem T_decomposition (h4 : theta_series_lie_algebra.complex_conjugation_axioms) {T : triplet_structure (g' + 0)} (h : T ∈ extended_siegel_domain g' 0) : theta_series_lie_algebra.to_onnf_abbrev T = real_cast_bound_at_level (cast_to_complex T) := by
  have e : ∀ p : fin_g_coproduct g', (theta_series_lie_algebra.g_inverse_lipschitz g' 0).symm p = .inl p := fun p => (theta_series_lie_algebra.g_inverse_lipschitz g' 0).symm_apply_eq.2 (by rcases p with p | p <;> rfl)
  rw [(h4 _ _ T h).2.2.1]
  ext p q
  change fromBlocks _ _ _ _ ((theta_series_lie_algebra.g_inverse_lipschitz g' 0).symm p) ((theta_series_lie_algebra.g_inverse_lipschitz g' 0).symm q) = _
  rw [e, e]
  rfl
theorem span_element_scaling {ι : Type} {b : ℕ} {f : ι → ℚ} (h : ∀ i, fast_growing_bounds_algebraic.rational_bounded_by b (f i)) :
    ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = b.factorial * f i ∧ |k i| ≤ (b.factorial * b : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)
theorem relation_implies_opaque_property (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) {b : ℕ} {q : ℚ} (h : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry b q) : fast_growing_bounds_algebraic.rational_bounded_by b q := by
  obtain ⟨P, a, b', c, e⟩ := h
  obtain ⟨u, v⟩ := (bounded_complex_number_property_holds_root_norm_and_integrality b q ⟨P, a, b', c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  rw [Int.abs_eq_natAbs] at v
  exact ⟨Nat.cast_le.1 v, u⟩
variable {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (c : automorphic_forms_lie_algebra.group_action_separation_structure B.D.L B.D.y₀ (g' + 0) m)
def combined_gauge_map : Fin n ⊕ Fin m → matrix_over ((g + g') + (r + 0)) ℚ :=
  Sum.elim (fun i => map_finset_sum_matrix (e.ρ (Pi.single i 1)) (∑ k, e.α k i • c.ρ k)) fun k => map_finset_sum_matrix 0 (c.z k)
def real_to_complex (R : Type) [Field R] (x : vec_2 n R) (w : vec_2 m R) : matrix_over ((g + g') + (r + 0)) R :=
  map_finset_sum_matrix (∑ i, x i • (e.ρ (Pi.single i 1)).map (Rat.cast : ℚ → R)) (continuous_linear_map_pi_proj R c (e.α.map (Rat.cast : ℚ → R) *ᵥ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w)
theorem real_to_complex_eq_smul (R : Type) [Field R] [CharZero R] (v : Fin n ⊕ Fin m → R) :
    ∑ a, v a • (combined_gauge_map e c a).map (Rat.cast : ℚ → R) = real_to_complex e c R (v ∘ .inl) (v ∘ .inr) := eigenvector_separation fun p q => by
  simp only [real_to_complex, Matrix.sum_apply, Matrix.smul_apply, map_apply, Fintype.sum_sum_type, combined_gauge_map, Sum.elim_inl, Sum.elim_inr, blockDiag_apply_eq_fromBlocks]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem gauge_combine_rational_simplification (x : vec_2 n ℚ) (w : vec_2 m ℚ) : real_to_complex e c ℚ x w = map_finset_sum_matrix (e.ρ x) (continuous_linear_map_pi_proj ℚ c (e.α *ᵥ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) := by
  refine congrArg (map_finset_sum_matrix · _) ?_
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul e.ρ _ _).symm
theorem mem_span_iff_decomposition {A} : A ∈ Submodule.span ℚ (Set.range (combined_gauge_map e c)) ↔ ∃ x w, A = map_finset_sum_matrix (e.ρ x) (continuous_linear_map_pi_proj ℚ c (e.α *ᵥ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans ((real_to_complex_eq_smul e c ℚ v).trans (gauge_combine_rational_simplification e c _ _))⟩,
    fun ⟨x, w, h⟩ => ⟨Sum.elim x w, ((real_to_complex_eq_smul e c ℚ (Sum.elim x w)).trans (gauge_combine_rational_simplification e c x w)).trans h.symm⟩⟩
def h_lift_zmod : Lie ((g + g') + (r + 0)) := { Submodule.span ℚ (Set.range (combined_gauge_map e c)) with
  lie_mem' := fun {A A'} h h' => by
    obtain ⟨x, w, rfl⟩ := (mem_span_iff_decomposition e c).1 h
    obtain ⟨x', w', rfl⟩ := (mem_span_iff_decomposition e c).1 h'
    refine (mem_span_iff_decomposition e c).2 ⟨ad D.L ℚ x *ᵥ x', 0, ?_⟩
    rw [Ring.lie_def, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, sub_sub_2, commutator_product_antisymmetry, map_zero, add_zero (continuous_linear_map_pi_proj ℚ c _), (e.commutator_x x).2.2, mulVec_mulVec, mulVec_mulVec,
      (e.commutator_x x).2.1] }
theorem mem_complexification_iff {A} : A ∈ cons_bit (h_lift_zmod e c) ↔ ∃ x w, A = real_to_complex e c ℂ x w := by
  have : cons_bit (h_lift_zmod e c) = Submodule.span ℂ (Set.range fun a => toC (combined_gauge_map e c a)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, h, rfl⟩
      obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun a => v a, Matrix.ext fun p q => ?_⟩
      simp only [toC, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span (s := Set.range (combined_gauge_map e c)) ⟨a, rfl⟩, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans (real_to_complex_eq_smul e c ℂ v)⟩, fun ⟨x, w, h⟩ => ⟨Sum.elim x w, (real_to_complex_eq_smul e c ℂ _).trans h.symm⟩⟩
theorem theta_proportionality (choice_cp_log_q_bound : matrix_quadratic_form_bounds.analytic_coordinate_subalgebra) : ∀ A ∈ h_lift_zmod e c, theta_series_lie_algebra.is_block_upper_triangular A := fun A h => by
  obtain ⟨x, w, rfl⟩ := (mem_span_iff_decomposition e c).1 h
  obtain ⟨a, t, b⟩ := (e.commutator_x x).1
  exact ⟨block_diag_pred_iff.2 ⟨a, closure_is_subalgebra c choice_cp_log_q_bound _ ((rational_algebra_membership_characterization c _).2 ⟨_, _, rfl⟩)⟩, t, (block_diag_low_eigenvalue_split t).2 ⟨b, fun j => j.elim0⟩⟩
theorem weight_function_sieve_bilinear_intersection_axioms (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) {R : ℕ} (s : good_parameters_condition e R) (z : fast_growing_bounds_algebraic.coefficients_bounded_by_fast_growing_bounds_algebraic c R) : theta_series_lie_algebra.spectral_gap_data (h_lift_zmod e c) (E 2 R) := by
  have b : approximation_growth_bounds.growth_param_conditions R := s.2.2.1.1.1
  have p : 65536 ≤ R := b
  have l : R ≤ (R * R + R * R) ^ R := (show R ≤ R * R + R * R by nlinarith).trans (Nat.le_self_pow (by omega) _)
  have h0 : fast_growing_bounds_algebraic.rational_bounded_by ((R * R + R * R) ^ R) 0 := ⟨Nat.zero_le _, le_trans (show 1 ≤ R by omega) l⟩
  have h : ∀ a u, fast_growing_bounds_algebraic.rational_bounded_by ((R * R + R * R) ^ R) (combined_gauge_map e c a (Prod.fst u) u.2) := fun a ⟨u, v⟩ => by
    obtain ⟨u, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g r g' 0).surjective u
    obtain ⟨v, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g r g' 0).surjective v
    rcases a with i | k <;> simp only [combined_gauge_map, Sum.elim_inl, Sum.elim_inr, blockDiag_apply_eq_fromBlocks] <;> rcases u with u | u <;> rcases v with v | v
    exacts [bounded_monotone_monotonicity_growth_bounds (relation_implies_opaque_property bounded_complex_number_property_holds_root_norm_and_integrality (s.2.2.2.2.1 i u v)) l, h0, h0, by
      rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      exact bounded_monotone_monotonicity_growth_bounds (theorem_height_additivity _ fun k => bounded_mul_monotonicity_growth_bounds (relation_implies_opaque_property bounded_complex_number_property_holds_root_norm_and_integrality (s.2.2.2.1 k i)) (z.2.2.1 k u v))
        (Nat.pow_le_pow_right (by nlinarith) (by simpa using s.2.2.1.1.2.1.1)), h0, h0, h0, bounded_monotone_monotonicity_growth_bounds (z.2.2.2 k u v) l]
  have A : ∀ {j}, Le j R R := Le.le_of_le_R le_rfl
  have N := approximation_growth_bounds.up (k := 2) (approximation_growth_bounds.le_one_of_le_enum b (Le.mul (Le.le_factorial (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A))
    (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A)))
  generalize (R * R + R * R) ^ R = b at h N
  refine ⟨1, fun _ => one_mulVec _, Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := span_element_scaling (h a)
  have f : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  rw [← inv_smul_smul₀ f (combined_gauge_map e c a)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h_lift_zmod e c).smul_mem _ (Submodule.subset_span (s := Set.range (combined_gauge_map e c)) ⟨a, rfl⟩),
    of fun u v => k (u, v), fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 N), ?_⟩)
  have o : matrix_quadratic_form_bounds.omega_is_good (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative ((g + g') + (r + 0))).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1
theorem evaluation_formula_gauge_maps_and_lattice_decompositions (x : vec_2 B.D.n ℝ) : real_cast_bound_at_level (c.matrix_update_algebra_hom x) = continuous_linear_map_pi_proj ℂ c ((2 : ℂ) • unit_conjugate x) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℂ c fun k => c.t k := Matrix.ext fun p q => by
  simp [card_eq_double, real_cast_bound_at_level, unit_conjugate, rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
variable {c} (h4 : theta_series_lie_algebra.complex_conjugation_axioms) {τ : vec_2 B.D.n ℝ → triplet_structure (g' + 0)} (p_lifts_to_ring : morphism_data_spectral_diophantine_framework c τ)
include h4 p_lifts_to_ring
theorem encode_triple_forward {μ : vec_2 n ℂ} (h : μ ∈ automorphic_transfer_framework.affine_set D μ₀) : combine_integrals (e.σ μ).1 (τ (e.σ μ).2) ∈ extended_siegel_domain (g + g') (r + 0) ∧
    theta_series_lie_algebra.to_onnf_abbrev (combine_integrals (e.σ μ).1 (τ (e.σ μ).2)) = real_to_complex e c ℂ ((2 * I) • μ) fun k => c.t k := by
  obtain ⟨a1, a2, a3⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := p_lifts_to_ring _ a1.2
  have t : τ (e.σ μ).2 ∈ extended_siegel_domain g' 0 := ⟨bound_iterated.1.1, bound_iterated.1⟩
  have u := (mem_set_block_diag_iff _ _).2 ⟨a1.1, t⟩
  refine ⟨u, ?_⟩
  rw [pairing_additivity h4 _ _ u, T_decomposition h4 t, k_leq_R_bound, evaluation_formula_gauge_maps_and_lattice_decompositions, a2, a3, real_to_complex, mulVec_smul, smul_smul, Finset.smul_sum]
  exact congrArg (map_finset_sum_matrix · _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
theorem decode_triple_to_pair (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (special_mu_set : automorphic_forms_lie_algebra.hodge_locus_property) {Y : triplet_structure ((g + g') + (r + 0))} (h : Y ∈ extended_siegel_domain (g + g') (r + 0)) {μ : vec_2 n ℂ} {w : vec_2 m ℂ}
    (u : theta_series_lie_algebra.to_onnf_abbrev Y = real_to_complex e c ℂ ((2 * I) • μ) w) : μ ∈ automorphic_transfer_framework.affine_set D μ₀ ∧ combine_integrals (e.σ μ).1 (τ (e.σ μ).2) = Y := by
  obtain ⟨s, T, rfl⟩ := fromBlocks_2 h4 h u
  obtain ⟨a1, a2⟩ := (mem_set_block_diag_iff _ _).1 h
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := block_diag_injective_lie_algebra_decomposition ((pairing_additivity h4 _ _ h).symm.trans u)
  have t : T ∈ symm_implies (g' + 0) := a2.2
  rw [T_decomposition h4 a2] at k_leq_R_bound
  generalize hy : e.α.map (Rat.cast : ℚ → ℂ) *ᵥ (2 * I) • μ = y at k_leq_R_bound
  obtain ⟨x, x1, -, c0_prime_bound⟩ := special_mu_set _ _ _ _ _ c B.D.mem T ⟨t, cast_to_complex T, (toR_mem_span_toR c _).2 ⟨fun i => (y i).re, fun i => (w i).re,
    Matrix.ext fun p q => by simpa [real_cast_bound_at_level, rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply] using congrArg re (congrFun₂ k_leq_R_bound p q)⟩,
    (((l1 _).1 T t).2.2.2.2 _).2 rfl⟩
  rw [c0_prime_bound, evaluation_formula_gauge_maps_and_lattice_decompositions] at k_leq_R_bound
  have c1 := injectivity_of_decomposition c B.D.mem (rho_z_commute c _) (rho_z_commute c _) k_leq_R_bound
  rw [← hy, mulVec_smul, ← smul_smul] at c1
  obtain ⟨d1, d2⟩ := (e.pt μ (s, x)).2 ⟨⟨a1, x1⟩, smul_right_injective _ two_ne_zero c1, bound_iterated.trans (by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)⟩
  rw [← d2]
  exact ⟨d1, congrArg (combine_integrals s) ((l1 _).2.1 (p_lifts_to_ring x x1).1.1 t ((p_lifts_to_ring x x1).2.trans c0_prime_bound.symm))⟩
omit h4 p_lifts_to_ring

theorem main_conclusion_under_hypotheses_gauge_maps_and_lattice_decompositions (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_cp_log_q_bound : matrix_quadratic_form_bounds.analytic_coordinate_subalgebra) (h4 : theta_series_lie_algebra.complex_conjugation_axioms) (special_mu_set : automorphic_forms_lie_algebra.hodge_locus_property) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) : theta_submodule := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s z p_lifts_to_ring _ _ _ _
  have f := fun μ => encode_triple_forward (g' := g') (c := c) (μ := μ) e h4 p_lifts_to_ring
  have k := fun μ h => (mem_complexification_iff (g' := g') e c).2 ⟨_, _, (f μ h).2⟩
  have o := mem_connectedComponentIn h₀
  refine ⟨h_lift_zmod (g' := g') e c, ⟨(f _ o).1, theta_proportionality e _ choice_cp_log_q_bound, k _ o⟩, weight_function_sieve_bilinear_intersection_axioms e _ bounded_complex_number_property_holds_root_norm_and_integrality s z, Set.ext fun Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, w, u⟩ := (mem_complexification_iff e _).1 ((Submodule.sub_mem_iff_left _ (k _ o)).1 h.2)
    rw [← smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x] at u
    exact ⟨_, decode_triple_to_pair (g' := g') (c := c) e h4 p_lifts_to_ring l1 special_mu_set h.1 u⟩
  · rintro ⟨μ, h, rfl⟩
    exact ⟨(f μ h).1, sub_mem (k μ h) (k _ o)⟩
end diophantine_approximation_bounds_7.direct_sum_decomposition.bounded_rational_matrix_shadowing_orbit_matrix_bounds
