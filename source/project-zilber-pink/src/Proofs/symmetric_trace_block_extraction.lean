import Proofs.shimura_period_map
import Proofs.graded_eigenspace_norm
import Proofs.polynomial_growth_subalgebra_3
import Proofs.gram_matrix_trace_pairing
import Proofs.torus_integral_analyticity
import Proofs.symmetric_matrix_foundation_2

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic.centralizing_element
open Matrix Complex almost_complex_lattice_automorphic automorphic_transfer_framework.analytic_path_structure
open matrix_quadratic_form_bounds (matrix_over triplet_structure anti_commutes_with_J cast_to_complex rational_theta_series)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (sym restrict_upper)
open theta_series_lie_algebra (extended_siegel_domain submodule_of_sub is_product_function neighborhood_structure g_inverse_lipschitz real_cast_bound_at_level delta_i abs_ev at_5 corner_pair coefficient_sum_type fin_enum_to_poly_ring)
open theta_series_lie_algebra.siegel_parabolic_covering (growth_condition_siegel_parabolic_covering exists_bounded_solution_with_divisibility orthogonal_idempotent_decomposition_spectral_decomposition_core filter_mul_step weighted_trace)
variable {n g r M k : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {D : theta_structure_torus_fourier_theta_series n} {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} {T : triplet_structure (g + r)} {μ₀ μ s : vec_2 n ℂ}
  {m m' : neighborhood_structure r ℚ} {f : triplet_structure (g + r) → ℂ}

def has_rational_scaling (𝔲 : theta_series_lie_algebra.Sub r) (m₀ : neighborhood_structure r ℚ) (d : ℕ) : Set (neighborhood_structure r ℚ) := {m | m.IsSymm ∧ ∀ S ∈ 𝔲, (m * S).trace = d * (m₀ * S).trace}
theorem special_symmetric_set_nonempty : orthogonal_idempotent_decomposition_spectral_decomposition_core (has_rational_scaling 𝔲 m) := ⟨⟨isSymm_zero, fun S _ => by simp⟩, fun i j a h b h' => ⟨h.1.add h'.1, fun S s => by
  rw [Matrix.add_mul, trace_add, h.2 S s, h'.2 S s, Nat.cast_add, add_mul]⟩⟩
def fintype_index (β : coefficient_sum_type g r M →₀ ℕ) : neighborhood_structure r ℚ := ∑ k ∈ β.support, β k • filter_mul_step k.1
theorem trace_of_product_formula (β : coefficient_sum_type g r M →₀ ℕ) (S : neighborhood_structure r ℚ) :
    (fintype_index β * S).trace = (β.sum fun k e => (e : ℚ) * (fin_enum_to_poly_ring k.1 ⬝ᵥ S *ᵥ fin_enum_to_poly_ring k.1)) / 2 := by
  rw [fintype_index, Matrix.sum_mul, trace_sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, nsmul_eq_mul, mul_div_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, filter_mul_step, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem shifted_set (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {c 𝒯} (G : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯) (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (h : f ∈ 𝒟.theta_specialization) : ∃ k m d, f ∈ exists_bounded_solution_with_divisibility g M k (has_rational_scaling 𝔲 m d) := by
  obtain ⟨d, P, hP, -, rfl⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i, theta_series_lie_algebra.equivalent_quadratic_forms 𝔲 (𝒟.α i) β :=
    (isEmpty_or_nonempty (Fin 𝒟.n)).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => 𝒟.hom i j⟩
  refine ⟨_, fintype_index β, _, theta_series_lie_algebra.siegel_parabolic_covering.homogeneous_eval_preserves_growth_class special_symmetric_set_nonempty (d := 1) (k := β.degree) (x := 𝒟.θ) (fun i => growth_condition_siegel_parabolic_covering.shifted_set (μ := fintype_index (𝒟.α i)) ?_
    ⟨Finset.sum_induction _ Matrix.IsSymm (fun _ _ a b => a.add b) isSymm_zero fun k _ =>
      (Matrix.IsSymm.ext fun i j => by simp [filter_mul_step, mul_comm] : (filter_mul_step k.1).IsSymm).smul _,
      fun S s => by rw [trace_of_product_formula, trace_of_product_formula, (hβ i).2 S s, Nat.cast_one, one_mul]⟩) hP⟩
  have := growth_condition_siegel_parabolic_covering.height_prod_le (𝒟.α i).support fun k => (theta_series_lie_algebra.siegel_parabolic_covering.co_is_approximation ⟨a.G.f.gram_det_bounds, a.G.f.diff_order_2, a.l.seminorm_axioms_2, a.l.symplectic_embedding_axioms_2, a.l.orbit_decomposition_axioms_2, a.l.complex_conjugation_axioms_2⟩ a.b.hB1 G
    (a.b.ps_val_galois g r M c 𝒯 G) k).pow (𝒟.α i k)
  simp only [mul_one] at this
  rw [← (hβ i).1, show (fun T => 𝒟.θ T i) = ∏ k ∈ (𝒟.α i).support, (fun T => theta_series_lie_algebra.co M T k) ^ 𝒟.α i k from
    funext fun T => by rw [Finset.prod_apply]; rfl]
  exact this

def block_extract_lower_right {R : Type} (X : matrix_over (g + r) R) : neighborhood_structure r R := X.submatrix (fun i => g_inverse_lipschitz g r (.inr (.inl i))) fun j => g_inverse_lipschitz g r (.inr (.inr j))
theorem block_extract_lower_right_recovers_original {R : Type} [Field R] {c : R} {a : matrix_over g R} {v : is_product_function g r R} {S : neighborhood_structure r R} : block_extract_lower_right (submodule_of_sub c a v S) = S := by
  ext; simp [block_extract_lower_right, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
def prod_pow_units (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ) (m : neighborhood_structure r ℚ) : vec_2 n ℚ := fun i => -(m * block_extract_lower_right (ρ (Pi.single i 1))).trace
theorem dot_product (K : Type) [Field K] [CharZero K] (s : vec_2 n K) :
    bounded_of_le K (prod_pow_units ρ m) ⬝ᵥ s = -(m.map (Rat.cast : ℚ → K) * block_extract_lower_right (rank_in_subset ρ K s)).trace := by
  rw [rank_in_subset, Fintype.linearCombination_apply, show block_extract_lower_right (∑ i, s i • (ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) =
    ∑ i, s i • block_extract_lower_right ((ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) by ext; simp [block_extract_lower_right, Matrix.sum_apply], Matrix.mul_sum, trace_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_neg, mul_comm]
  congr 1
  simp [bounded_of_le, prod_pow_units, Matrix.trace, Matrix.mul_apply, block_extract_lower_right]
theorem dual_map_dot_product_rat (x : vec_2 n ℚ) : prod_pow_units ρ m ⬝ᵥ x = -(m * block_extract_lower_right (ρ x)).trace := by
  rw [show ρ x = rank_in_subset ρ ℚ x from ((congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).trans
    (Fintype.linearCombination_apply _ _ _).symm]
  exact dot_product ℚ x
section
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (quarter_min : theta_functoriality) (pb : rho_structure 𝔲 D ρ)
include quarter_min pb
theorem dual_map_injective_on_symmetric (h : m.IsSymm) (h' : m'.IsSymm) (e : prod_pow_units ρ m = prod_pow_units ρ m') : m = m' :=
  theta_series_lie_algebra.siegel_parabolic_covering.symmetric_character_injective h h' (MonoidHom.ext fun S => by
    obtain ⟨s, u⟩ := ((quarter_min n g r 𝔲 D ρ pb ℂ).2.1 _).2 ⟨0, 0, 0, _, by simp [anti_commutes_with_J], isSymm_add_transpose_self S.toAdd, rfl⟩
    have := (dot_product ℂ s).symm.trans ((congrArg (bounded_of_le ℂ · ⬝ᵥ s) e).trans (dot_product ℂ s))
    rw [u, block_extract_lower_right_recovers_original, neg_inj] at this
    exact congrArg theta_series_lie_algebra.exp_decay_factor this)
include a
theorem symmetry_and_relation_preservation (h : shift_le_x ρ T μ) (u : s ∈ to_onnf_abbrev D.L D.w ℂ 2) :
    (block_extract_lower_right (rank_in_subset ρ ℂ s)).IsSymm ∧ shift_le_x ρ (T + corner_pair g (block_extract_lower_right (rank_in_subset ρ ℂ s))) (nonunit_iff_valuation_lt_one D s *ᵥ μ) := by
  obtain ⟨-, k_leq_R_bound, card_le_two_pow_T, -, -, poly_struct_invariance⟩ := quarter_min n g r 𝔲 D ρ pb ℂ
  have m1 := (a.l.seminorm_axioms_2 g r).1 ℂ
  obtain ⟨S, e⟩ := (poly_struct_invariance s).1 u
  obtain ⟨c, x, v, S', -, witt_trunc_lift, e'⟩ := (k_leq_R_bound _).1 ⟨s, e⟩
  obtain rfl : S = S' := ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e').2.2.2
  have eventually_property_c_at_top := (a.l.complex_conjugation_axioms_2 g r T h.1).2.2.1
  obtain ⟨c', x', v', S'', sp, -, e''⟩ := (k_leq_R_bound _).1 ⟨(2 * I) • μ, (map_smul _ _ _).trans (h.2.symm.trans eventually_property_c_at_top)⟩
  rw [← ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e'').2.1] at sp
  obtain ⟨-, s1, -, s2⟩ := (a.l.orbit_decomposition_axioms_2 g r).1 T h.1
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, -⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.1 (delta_i T) h.1.2 (abs_ev T) _ (s1.add witt_trunc_lift)
  have q : (2 * I) • rank_in_subset ρ ℂ (nonunit_iff_valuation_lt_one D s *ᵥ μ) = theta_series_lie_algebra.to_onnf_abbrev T + (submodule_of_sub 0 0 0 S * theta_series_lie_algebra.to_onnf_abbrev T - theta_series_lie_algebra.to_onnf_abbrev T * submodule_of_sub 0 0 0 S) := by
    rw [nonunit_iff_valuation_lt_one, add_mulVec, one_mulVec, map_add, card_le_two_pow_T, e, h.2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  rw [e, block_extract_lower_right_recovers_original, s2]
  refine ⟨witt_trunc_lift, p1, ?_⟩
  rw [q, (a.l.complex_conjugation_axioms_2 g r _ p1).2.2.1, p2, two_pow_le_ack_three, pow_four_le_two_pow, eventually_property_c_at_top, (m1 _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [anti_commutes_with_J]) sp, ← one_smul ℂ (submodule_of_sub 0 _ _ _),
    (m1 _ _ _ _ _ _ _ _ _).1, show ∀ w : is_product_function g r ℂ, theta_series_lie_algebra.make_tuple 0 w = 0 from fun w => by simp [theta_series_lie_algebra.make_tuple]]
  congr 1
  · simp
  · simp
  · simp
  · module
theorem diagonalization_with_degree_one (coordinate_cell : growth_bound_analytic_matrix_symplectic) {t : period_domain_seminorm_axiom_bundle D μ₀ → Fin (g + r) → Fin (g + r) → ℂ} (witt_trunc_lift : ∀ F, (Matrix.of (t F)).IsSymm)
    (pt : ∀ μ, μ ∈ affine_set D μ₀ ↔ ∃ T, shift_le_x ρ T μ) (ht : ∀ T μ, shift_le_x ρ T μ → ∀ F, matrix_factorization_of_submodule D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F)
    (tr : ∀ a, preserves_structure D μ₀ a → ∀ T μ T', shift_le_x ρ T μ → shift_le_x ρ T' (a.map ofReal *ᵥ μ) → (at_5 T').map im = (at_5 T).map im)
    (property_N : ∀ μ ∈ affine_set D μ₀, ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N)
    (w : growth_condition_siegel_parabolic_covering M k m f) : automorphic_form_data_automorphic_transfer_framework D μ₀ 0 (prod_pow_units ρ m) fun F => f (Matrix.of (t F)) := by
  refine ⟨fun F ⟨μ, h⟩ => ?_, fun μ F h b d => ?_, fun s u μ F h => ?_, fun μ F h => ?_⟩ <;> obtain ⟨T, hT⟩ := (pt μ).1 h.1 <;>
    obtain ⟨e, analytic⟩ := ht T μ hT F h
  · have A : AnalyticAt ℂ (fun v => f (sym v)) (restrict_upper T) := theta_series_lie_algebra.good_uniformization_hypotheses.Q.differentiable_on_implies_analytic_on _ _ (a.max_bound_bounded_arithmetic_instances_3_2 g r).1 (w.jet_implies.comp (f := fun v i j => sym v i j)
      (fun v _ => (AnalyticAt.pi fun i => AnalyticAt.pi fun j => matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_entry_analytic analyticAt_id i j).differentiableAt.differentiableWithinAt)
      fun v h => h) _ (show sym (restrict_upper T) ∈ extended_siegel_domain g r by rw [matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_is_symm_inv hT.1.1]; exact hT.1)
    have := A.comp_of_eq' (f := fun F => restrict_upper (Matrix.of (t F)))
      (AnalyticAt.pi fun p => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 analytic p.1.1) p.1.2) (congrArg restrict_upper e)
    simp only [fun F => matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_is_symm_inv (witt_trunc_lift F)] at this
    exact this.analyticWithinAt
  · rw [pow_zero, mul_one, e]
    exact congrArg f (ht T μ hT _ (eigenvalue_preserved_under_right_mult d h)).1
  · obtain ⟨s1, v⟩ := symmetry_and_relation_preservation a quarter_min pb hT (neg_mem (show s ∈ S.G D ℂ 2 from u))
    refine (congrArg f (ht _ _ v _ (eigenvalue_transfer_under_matrix (cayley_transform_positive_definite u) (cayley_transform_det_ne_zero u) ((pt _).2 ⟨_, v⟩)
      (by rwa [mulVec_mulVec, cayley_transform_neg_mul u, one_mulVec]))).1).trans ?_
    rw [e, w.idx T hT.1 _ s1, weighted_trace, ← neg_neg (Matrix.trace _), ← dot_product, dotProduct_neg, neg_neg]
  choose μ' e1 f1 using fun b : {b // preserves_structure D μ₀ b} => lattice_action_preserves_module b.2 h
  choose T' h' using fun b => (pt _).1 (f1 b).1
  let z := fun b : {b // preserves_structure D μ₀ b} => b.1.map ofReal *ᵥ μ
  have i_two_ge_one : ∀ i j, (fun b => b.1⁻¹ i j) ∈ S.rho_structure z := fun i j => (property_N μ h.1).imp fun _ q => q.imp fun _ q b =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (q b.1 b.2 i j)
  have inv_gamma_mul_eq_one : ∀ i j, (fun b => |cast_to_complex (delta_i (T' b)) i j|) ∈ S.rho_structure z := fun i j => (S.finite_sum_in_growth_subalgebra_special_eigenspace_transform z fun p => S.finite_sum_in_growth_subalgebra_special_eigenspace_transform z fun q => mul_mem (i_two_ge_one p q)
      (S.constant_function_in_growth_subalgebra z (2 * I * μ q * ρ (Pi.single p 1) (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inl j))).re)).imp fun _ q => q.imp fun _ q b => by
    have e2 : μ' b = real_cast_bound_at_level b.1⁻¹ *ᵥ μ := by
      conv_rhs => rw [e1 b, mulVec_mulVec, ← conj_mul_multiplicative, nonsing_inv_mul _ b.2.1.isUnit, analytic_path_structure.one_is_one, one_mulVec]
    have final_cond : (cast_to_complex (delta_i (T' b)) i j : ℂ) = ∑ p, ∑ q, (b.1⁻¹ p q : ℝ) *
        (2 * I * μ q * ρ (Pi.single p 1) (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inl j))) := by
      have := congrFun (congrFun ((a.l.complex_conjugation_axioms_2 g r _ (h' b).1).2.2.1.symm.trans (h' b).2) (g_inverse_lipschitz g r (.inl i))) (g_inverse_lipschitz g r (.inl j))
      rw [e2] at this
      refine Eq.trans (by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, real_cast_bound_at_level]) (this.trans ?_)
      simp only [Matrix.smul_apply, rank_in_subset, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, real_cast_bound_at_level, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    replace final_cond := congrArg re final_cond
    simp only [ofReal_re, re_sum, re_ofReal_mul] at final_cond
    rw [abs_abs, final_cond]
    exact q b
  obtain ⟨C₁, N₁, n1⟩ := coordinate_cell g M
  obtain ⟨C₂, -, shift_two⟩ := w.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨C, N, q⟩ := mul_mem (mul_mem (S.constant_function_in_growth_subalgebra z C₂) (pow_mem (S.dominated_function_in_growth_subalgebra z (f := fun b => ‖rational_theta_series M (delta_i (T' b))‖) (mul_mem (S.constant_function_in_growth_subalgebra z C₁)
    (pow_mem (add_mem (one_mem _) (S.finite_sum_in_growth_subalgebra_special_eigenspace_transform z fun i => S.finite_sum_in_growth_subalgebra_special_eigenspace_transform z (inv_gamma_mul_eq_one i))) N₁)) fun b => (abs_norm _).trans_le (n1 _ (h' b).1.2)) k))
    (S.constant_function_in_growth_subalgebra z ‖weighted_trace m (at_5 T)‖)
  refine ⟨|C| * (1 + ‖μ‖) ^ N, N, fun b hb => ?_⟩
  have := shift_two _ (h' ⟨b, hb⟩).1
  rw [theta_series_lie_algebra.siegel_parabolic_covering.theta_norm_formula_siegel_parabolic_covering, ← tr b hb _ _ T (h' ⟨b, hb⟩) (by have := e1 ⟨b, hb⟩; rw [this] at hT; exact hT), ← theta_series_lie_algebra.siegel_parabolic_covering.theta_norm_formula_siegel_parabolic_covering] at this
  refine (congrArg (‖f ·‖) (ht _ _ (h' ⟨b, hb⟩) _ (f1 _)).1).trans_le (this.trans ((le_abs_self _).trans ((q ⟨b, hb⟩).trans ?_)))
  rw [mul_assoc, ← mul_pow]
  have y0_in_domain_X : 0 ≤ ∑ i, ∑ j, |b i j| := by positivity
  have one_le_y_x : ‖z ⟨b, hb⟩‖ ≤ (∑ i, ∑ j, |b i j|) * ‖μ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_mul _ _).trans_le (mul_le_mul (Complex.norm_real _).le (norm_le_pi_norm μ j)
      (norm_nonneg _) (abs_nonneg (b i j)))).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |b i j|) (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)))
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ]) N) (by positivity) (abs_nonneg C)
end

theorem embed_inr_to_complex (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (quarter_min : theta_functoriality) (special_mu_set : hodge_locus_property) (opaque_triple_implication : real_periodicity_property) (lifted_char_poly_eval : analytic_torsor_property) (coordinate_cell : growth_bound_analytic_matrix_symplectic) (aut : structural_axioms) : main_rank_bound := by
  intro n g r 𝔲 D ρ T₀ μ₀ pb h₀ M c 𝒯 Γ G _ 𝒟 f hf
  classical
  obtain ⟨p0, pt⟩ := special_mu_set n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨-, B, t, -, witt_trunc_lift, ht⟩ := lifted_char_poly_eval n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨k, m, d, w⟩ := shifted_set a G 𝒟 hf
  obtain ⟨u, option_degree_weight, q, rfl⟩ := theta_series_lie_algebra.siegel_parabolic_covering.growth_class_finitely_supported_decomposition w
  have inj : Set.InjOn (prod_pow_units ρ) u.support := fun x b y b' => dual_map_injective_on_symmetric quarter_min pb (q x b).1 (q y b').1
  have li := inj.leftInvOn_invFunOn
  choose! P hP using fun μ => (pt μ).1
  have un : ∀ T μ, shift_le_x ρ T μ → P μ = T := fun T μ h =>
    ((ht _ μ (hP μ ((pt μ).2 ⟨T, h⟩))).2.1 _ (ht T μ h).1).1.symm.trans ((ht T μ h).2.1 _ (ht T μ h).1).1
  refine ⟨fun μ => (∑ x ∈ u.support, u x) (P μ), ⟨0, u.support.image (prod_pow_units ρ),
    fun χ F => u (Function.invFunOn (prod_pow_units ρ) u.support χ) (Matrix.of (t F)), Finset.forall_mem_image.2 fun x b => ⟨?_,
      Finset.forall_mem_image.2 fun y b' v boolean_component_weight => ?_⟩, fun μ F h => ?_⟩, fun T μ h => congrArg _ (un T μ h)⟩
  · beta_reduce
    rw [li b]
    exact diagonalization_with_degree_one a quarter_min pb coordinate_cell witt_trunc_lift pt (fun T μ h => (ht T μ h).2.1) (opaque_triple_implication n g r 𝔲 D ρ T₀ μ₀ pb h₀).2.2
      (fun μ h => ((aut n D μ₀ p0).2.1 μ h).2.2) (option_degree_weight x)
  · obtain ⟨S, hS, e⟩ := ((a.l.seminorm_axioms_2 g r).2.2.1 𝔲 _).1 ((pb.u.2 v).1 boolean_component_weight)
    rw [dual_map_dot_product_rat, dual_map_dot_product_rat, e, block_extract_lower_right_recovers_original, (q x b).2 S hS, (q y b').2 S hS]
  · beta_reduce
    rw [Finset.sum_image inj, Finset.sum_apply, ((ht _ μ (hP μ h.1)).2.1 F h).1]
    exact Eq.congr_left (Finset.sum_congr rfl fun x b => by rw [li b])

end automorphic_transfer_framework.analytic_matrix_symplectic.centralizing_element
