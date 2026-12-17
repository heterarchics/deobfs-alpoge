import Proofs.shimura_motivic_growth_conditions
import Proofs.homogeneous_poly_bounds
import Proofs.analytic_coordinate_subalgebra
import Proofs.complex_lie_induction
import Proofs.linear_combination_lift
import Proofs.rational_bounded_decomposition

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.analytic_coordinate_subalgebra automorphic_transfer_framework.S augmented_filter_structure
open theta_series_lie_algebra (co at_5 real_cast_bound_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲} {W : Set (B.P r)}

theorem coefficient_analytic (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (w : W ⊆ B.X r) (M : ℕ) (k) : matrix_entrywise_analytic_complex_structure_analytic_matrices W fun z => co M z.1 k := fun _ _ Φ v h m =>
  (((a.b.hB1 g r).1 _ (w m.self_of_nhds).1).2.2.1 _).comp (f := fun v i j => (Φ v).1 i j)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inl (i, j)))
theorem function_satisfaction_on_subset (y : full_theorem_hypotheses) (w : W ⊆ B.X r) {f} (hf : B.D.smooth_decay_condition f) : matrix_entrywise_analytic_complex_structure_analytic_matrices W fun z => f z.2 := fun _ _ Φ v h m =>
  let ⟨_, p, q⟩ := ((y.frame_topology_imply_algebra_automorphic_forms_approximation_3 B.D).2.1 f hf).2.1
  ((p _ ⟨_, (w m.self_of_nhds).2, rfl⟩).comp (f := fun v => B.D.co B.D.y₀ (Φ v).2)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 h (.inr i))).congr (m.mono fun _ m => (q _ (w m).2).symm)
def submatrix_2 (T : matrix_quadratic_form_bounds.triplet_structure (g + r)) : ℝ := ∑ p : Fin r × Fin r, |(at_5 T p.1 p.2).im|
theorem existence_bound_and_identity (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (property_N : structural_axioms) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) (h₀ : μ₀ ∈ special_mu_set D) {q σ} (N : motivic_polynomial_invariant e q σ) {b δ k : ℕ} (sr : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e b) {Γ}
    {s : Finset (vec_2 n ℚ)} {f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ} (hf : ∀ χ ∈ s, rational_bounded_by δ χ ∧ modular_form_structure D μ₀ Γ k χ (f χ)) : ∃ C c : ℝ, ∀ μ ∈ affine_set D μ₀, ∃ F,
      matrix_factorization_of_submodule D μ₀ μ F ∧ ‖∑ χ ∈ s, f χ F‖ ≤ C * Real.exp (submatrix_2 (e.σ μ).1) ^ (8 * b * δ * b) ∧
        ‖e2_matrix_product σ (of F)‖ ^ 2 * (imaginary_part_det (e.σ μ).1 * inner_product_of_Z_up B.D (e.σ μ).2 ^ q) = c := by
  have m₀ : μ₀ ∈ affine_set D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨_, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, matrix_factorization_of_submodule D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! C hC using fun χ m => (hf χ m).2.bdd _ _ f1
  refine ⟨(∑ χ ∈ s, C χ) * Real.exp (submatrix_2 (e.σ μ₀).1) ^ (8 * b * δ * b), ‖e2_matrix_product σ (of F)‖ ^ 2 * (imaginary_part_det (e.σ μ₀).1 * inner_product_of_Z_up B.D (e.σ μ₀).2 ^ q),
    fun μ m => ?_⟩
  obtain ⟨A, t, a1, a2, a3, -, ackermann_bound_by_A⟩ := (hi μ m).2
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := ackermann_bound_by_A F f1
  have c := (G D ℂ 2).smul_mem I (scaled_evaluation_set a2)
  have sh := theta_operator_algebra.shift e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 property_N h₀ a_le_t_minus_invR_times_J_with_Q.1 c
  rw [add_mulVec, one_mulVec, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, linear_map_determinant_properties.bound_qa_le_j_negation_vector_bounds_3 e a.l.complex_conjugation_axioms_2 a_le_t_minus_invR_times_J_with_Q.1 a.l.seminorm_axioms_2 a.G.f.complexification_tensor_lift c, neg_neg, ← a3] at sh
  obtain ⟨s1, s2, -, cancellation_mod_three⟩ := sh
  refine ⟨_, ackermann_bound_by_A, ?_, ?_⟩
  swap
  · erw [N.idx _ _ a_le_t_minus_invR_times_J_with_Q _ (neg_mem c), imaginary_part_det, s1, s2]
    exact N.nm _ _ f1 _ (stability_inverse a1) _ a_le_t_minus_invR_times_J_with_Q.1 (by erw [mulVec_mulVec, mul_eq_one_comm.1 (theta_operator_algebra.unitary_inverse_product a1).2, one_mulVec])
  have p : ∀ T : matrix_quadratic_form_bounds.triplet_structure (g + r), 0 ≤ submatrix_2 T := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p' : ∀ (T : matrix_quadratic_form_bounds.triplet_structure (g + r)) i j, |(at_5 T i j).im| ≤ submatrix_2 T := fun T i j =>
    Finset.single_le_sum (f := fun p : Fin r × Fin r => |(at_5 T p.1 p.2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  have tb := sr.2.2.2 t a2 _ (add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)) fun i j => by
    have k : ∀ i j, |theta_operator_algebra.block_extract_lower_right (theta_operator_algebra.first_coord_increases e ℝ t) i j| ≤ submatrix_2 (e.σ μ₀).1 + submatrix_2 (e.σ μ).1 := fun i j => by
      have u := congrArg Complex.im (congrFun₂ cancellation_mod_three i j)
      have v := congrFun₂ (theta_operator_algebra.imaginary_part_invariance e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 a1 m₀) i j
      rw [map_smul, show theta_operator_algebra.first_coord_increases e ℂ (unit_conjugate t) = _ from (theta_operator_algebra.lift_commutes_with_additive_map e ofRealHom.toAddMonoidHom t).symm] at u
      rw [show theta_operator_algebra.block_extract_lower_right (theta_operator_algebra.first_coord_increases e ℝ t) i j = (at_5 (e.σ μ).1 i j).im - (at_5 (e.σ μ₀).1 i j).im by
        rw [u, ← show _ = (at_5 (e.σ μ₀).1 i j).im from v]; simp [theta_operator_algebra.block_extract_lower_right, real_cast_bound_at_level]]
      exact (abs_sub _ _).trans ((add_le_add (p' _ i j) (p' _ i j)).trans_eq (add_comm _ _))
    rw [show ∑ l, _ = theta_operator_algebra.first_coord_increases e ℝ t i j by simp [theta_operator_algebra.first_coord_increases, Fintype.linearCombination_apply, Matrix.sum_apply, map_int_poly_to_rat],
      theta_operator_algebra.digit_weighted_with_piecewise_gamma.1 ((theta_operator_algebra.lift_of_W_action e t).symm.trans ((congrArg _ a2).trans (map_smul _ _ _)))]
    have := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
    obtain ⟨i | i | i, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective j <;>
      simp [theta_series_lie_algebra.submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, k, this]
  rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => ?_)
  erw [(hf χ u).2.index _ (neg_mem c) _ _ a_le_t_minus_invR_times_J_with_Q, norm_mul, mul_comm]
  refine mul_le_mul (hC χ u _ (stability_inverse a1)) ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC χ u _ a1))
  have S0 := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
  generalize submatrix_2 (e.σ μ₀).1 + submatrix_2 (e.σ μ).1 = S at tb S0
  rw [norm_mul, show ((8 * b * δ * b : ℕ) : ℝ) * S = 8 * (b * (δ * (b * S))) by push_cast; ring]
  have z : ∀ i, ‖automorphic_transfer_framework.bounded_of_le ℂ χ i * (-(I • unit_conjugate t)) i‖ ≤ δ * (b * S) := fun i => by
    rw [norm_mul]
    refine mul_le_mul ?_ (by simpa [unit_conjugate] using tb i) (norm_nonneg _) δ.cast_nonneg
    rw [automorphic_transfer_framework.bounded_of_le, norm_ratCast]
    exact_mod_cast fast_growing_bounds_algebraic.B.bounded_implies_abs_le ((hf χ u).1 i)
  refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four]) ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => z i).trans ?_)) (norm_nonneg _) (by norm_num)
  rw [nsmul_eq_mul, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 sr.1) (by positivity)

theorem inverse_shift_cancels (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (property_N : structural_axioms) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) (fiber_norm_scaling : m_def_14) : m_def_13 := by
  intro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 f_preserves_bound l1 choice_q_H_pi_bound m_divisible_by_three sr fs sc lw sp δ F ⟨k, kl, s, f, f_i_nonzero, f2⟩ μ₁ m₁ ackermann_13
  obtain ⟨q, σ, N⟩ := fiber_norm_scaling n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨f, hf, f2⟩ : ∃ f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ, (∀ χ ∈ s, rational_bounded_by δ χ ∧ modular_form_structure D μ₀ Γ k χ (f χ)) ∧
      ∀ μ F', matrix_factorization_of_submodule D μ₀ μ F' → (F μ = 0 ↔ ∑ χ ∈ s, f χ F' = 0) :=
    ⟨f, fun χ m => let ⟨u, v, _⟩ := f_i_nonzero χ m; ⟨u, v.1, v.2, v.3, v.4, v.5⟩, f2⟩
  obtain ⟨l, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨C₀, c₀, fb⟩ := existence_bound_and_identity a property_N fx im h₀ N sr hf
  choose! F₁ f1 l_fixes_vector_c bracket_mul_vec_commute_phi using fb
  have X : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * e2_matrix_product σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (theta_series_lie_algebra.to_onnf_abbrev z.1, unit_conjugate z.2)))) ^ q * e2_matrix_product σ (of (F₁ (l (theta_series_lie_algebra.to_onnf_abbrev z.1, unit_conjugate z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).2.wt μ F h u u0, ← Finset.sum_mul, u1, N.wt, show F₁ μ = (of F * u :) from u1]
    ring
  obtain ⟨k₁, matrix_right_inverse, h, h1, h2, C₁, h3⟩ := fs.grow_function _ (X _ m₁).1
  obtain ⟨⟨C₂, w_of_EE_identity⟩, C₃, w_of_WEx_identity⟩ := And.intro fs.low sc.low
  obtain ⟨a2, ring_int_embedding, left_kernel_of_one_minus_eps, ht⟩ := sc.jet_implies
  have a1 := fs.law.1
  have n0 : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ t z.2 ≠ 0 ∧ 𝒥 z.2 ≠ 0 := fun z m => ⟨fun o => (w_of_EE_identity _ m.1).not_gt (by simp [o]),
    fun o => (w_of_WEx_identity _ m.2).not_gt (by simp [o, a2.ne']), fun o => (w_of_WEx_identity _ m.2).not_gt (by simp [o])⟩
  have n1 : ∀ z ∈ B.X r, slice_by_index (co M) t z ≠ 0 := fun z m => norm_pos_iff.1
    ((mul_pos (norm_pos_iff.2 (n0 z m).1) (norm_pos_iff.2 (n0 z m).2.1)).trans_le (norm_product_le_product_norm _ _))
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (n1 _ (X _ m₁))
  replace c0 := mul_ne_zero_iff.1 c0
  have w : e.σ '' affine_set D μ₀ ⊆ B.X r := Set.image_subset_iff.2 X
  obtain ⟨N₀, triangular_action_conditions⟩ : ∃ N, N = 8 * b * δ * b * (q * (a₁ * j)) := ⟨_, rfl⟩
  obtain ⟨d₁, d1⟩ : ∃ N, N = 2 * (k * a₁ * j) + k₁ * (r * r * N₀) := ⟨_, rfl⟩
  obtain ⟨d₂, d2⟩ : ∃ N, N = a₂ * (q * (k * a₁)) := ⟨_, rfl⟩
  refine ⟨d₁ + d₂ + 1, fun z => ψ z ^ (a₁ * j) / 𝒥 z.2 ^ (q * (k * a₁)) *
    (eval (co M z.1) h ^ (r * r * N₀) * (co M z.1 c.1 ^ (d₂ + 1) * t z.2 c.2 ^ (d₁ + 1))), Nat.succ_pos _, ?_, fun ι _ Φ v u m => ?_,
    ⟨?_, C₀ ^ (q * (a₁ * j)) * C₁ ^ (r * r * N₀) * √((c₀ * C₂) ^ (k * a₁ * j) * C₃ ^ (q * (k * a₁))), ?_⟩, ?_, fun μ m o => ?_⟩
  · have bound_iterated : ∀ {x i}, x ≤ b → approximation_growth_bounds.Le i (δ + b) x := fun h => .le_of_le_R (h.trans le_add_self)
    have k_leq_R_bound : ∀ {x i}, x ≤ δ → approximation_growth_bounds.Le i (δ + b) x := fun h => .le_of_le_R (h.trans le_self_add)
    have card_le_two_pow_T : ∀ {i}, approximation_growth_bounds.Le (i + 1) (δ + b) q := ((bound_iterated sr.2.1).add .rational_num_bound).Le_antitone N.le.2
    rw [d1, d2, triangular_action_conditions]
    exact approximation_growth_bounds.le_one_of_le_enum (f_preserves_bound.mono le_add_self) (.add (.add (.add (.mul .rational_num_bound (.mul (.mul (k_leq_R_bound kl) (bound_iterated l1)) (bound_iterated m_divisible_by_three))) (.mul (bound_iterated matrix_right_inverse) (.mul
      (.mul (bound_iterated sr.2.1) (bound_iterated sr.2.1)) (.mul (.mul (.mul (.mul .rational_num_bound (bound_iterated le_rfl)) (k_leq_R_bound le_rfl)) (bound_iterated le_rfl)) (.mul card_le_two_pow_T (.mul (bound_iterated l1) (bound_iterated m_divisible_by_three)))))))
        (.mul (bound_iterated choice_q_H_pi_bound) (.mul card_le_two_pow_T (.mul (k_leq_R_bound kl) (bound_iterated l1))))) .rational_num_bound)
  · exact (((analytic_composition_on_section fx h₀ (fun χ m => (hf χ m).2) p u m).pow _).div ((function_satisfaction_on_subset y w left_kernel_of_one_minus_eps ι Φ v u m).pow _)
      (pow_ne_zero _ (n0 _ (w m.self_of_nhds)).2.2)).mul (((theta_series_lie_algebra.good_uniformization_hypotheses.P.analyticAt_eval_mvPolynomial (analyticAt_pi_iff.2 fun k => coefficient_analytic a w M k ι Φ v u m) h).pow _).mul
        (((coefficient_analytic a w M _ ι Φ v u m).pow _).mul ((function_satisfaction_on_subset y w (ht _) ι Φ v u m).pow _)))
  · rintro _ ⟨μ, m, rfl⟩ _ ⟨μ', m', rfl⟩ s₀ o
    obtain ⟨γ, u, rfl⟩ := sp μ m μ' m' ⟨s₀, fun z => n1 _ (X _ m') (by rw [o, z, zero_smul]), o⟩
    obtain ⟨u0, β, u1, δ, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := lw γ u
    obtain ⟨v1, v2⟩ := N.law _ _ (f1 _ m') γ β δ (fs.law.2 β u1).1 (sc.law δ double_submodule_via_product).1 triple_product_of_t_minus_one_is_zero u4 μ m rfl
    obtain ⟨s₁, e1, e2⟩ := (fs.law.2 β u1).2 _ (X μ m).1
    obtain ⟨s₂, g_inverse_lipschitz, eventually_property_c_at_top⟩ := (sc.law δ double_submodule_via_product).2 _ (X μ m).2
    have eisenstein_lambert_series := (n0 _ (X _ m')).2.2
    simp only [p _ _ (f1 _ m'), p _ _ ((lattice_action_preserves_module u0 m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).2.inv γ u _ _ (f1 _ m'), ← v2]
    rw [v1] at o eisenstein_lambert_series ⊢
    obtain rfl : s₀ = s₁ * s₂ := smul_left_injective ℂ (n1 _ (X μ m)) (o.symm.trans (funext fun i => by
      simp only [slice_by_index, map_submodule_by_linear, e1, g_inverse_lipschitz, Pi.smul_apply, smul_eq_mul]; ring))
    simp only [map_submodule_by_linear, e1, g_inverse_lipschitz, val_eval_in_subring h1, Pi.smul_apply, smul_eq_mul] at eisenstein_lambert_series ⊢
    rw [← mul_assoc (_ ^ (d₁ + d₂ + 1)), ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ eisenstein_lambert_series) (pow_ne_zero _ (n0 _ (X μ m)).2.2)]
    have : ∀ A S d J x x' H U V : ℂ, s₁ ^ (2 * a₁) = d ^ a₁ → s₂ ^ a₂ * x' = J ^ j * x →
        (A ^ q * (S * d * J ^ q) ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) * x ^ (q * (k * a₁)) =
        (s₁ * s₂) ^ (d₁ + d₂ + 1) * (A ^ q * S ^ k) ^ (a₁ * j) * (H ^ (r * r * N₀) * (U ^ (d₂ + 1) * V ^ (d₁ + 1))) * x' ^ (q * (k * a₁)) :=
      fun A S d J x x' H U V e2 eventually_property_c_at_top => calc
        _ = (A ^ q * S ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) *
          ((d ^ a₁) ^ (k * j) * (J ^ j * x) ^ (q * (k * a₁))) := by ring
        _ = _ := by rw [← e2, ← eventually_property_c_at_top, d1, d2]; ring
    exact this _ _ _ _ _ _ _ _ _ e2 eventually_property_c_at_top
  · rintro _ ⟨μ, m, rfl⟩
    have x := X μ m
    have bound_iterated := rational_num_bound (x := k * a₁) (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 (n0 _ x).2.2) (bracket_mul_vec_commute_phi μ m) (w_of_EE_identity _ x.1) (w_of_WEx_identity _ x.2)
    have k_leq_R_bound := pow_le_pow_left₀ (norm_nonneg _) (l_fixes_vector_c μ m) (q * (a₁ * j))
    have card_le_two_pow_T := Finset.prod_le_prod₀ (s := .univ) (fun (p : Fin r × Fin r) _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun p _ => h3 _ x.1 p.1 p.2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← submatrix_2, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at card_le_two_pow_T
    have block_matrix_assembly := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (co M (e.σ μ).1) c.1) (d₂ + 1))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (t (e.σ μ).2) c.2) (d₁ + 1)) (by positivity) (by positivity)
    have le_two_pow_T := pow_le_pow_left₀ (by positivity) (norm_product_le_product_norm (co M (e.σ μ).1) (t (e.σ μ).2)) (d₁ + d₂ + 1)
    have p0 : 0 ≤ C₀ := le_of_mul_le_mul_right ((zero_mul _).trans_le ((norm_nonneg _).trans (l_fixes_vector_c μ m))) (pow_pos (Real.exp_pos _) _)
    have mem_A_zero_iff := norm_pos_iff.2 (n0 _ x).1
    rw [mul_pow, ← pow_mul (Real.exp _), ← triangular_action_conditions] at k_leq_R_bound
    simp only [p _ _ (f1 μ m), norm_mul, norm_div, norm_pow]
    generalize submatrix_2 (e.σ μ).1 = S, eval (co M (e.σ μ).1) h = H, e2_matrix_product σ (of (F₁ μ)) = V, ∑ χ ∈ s, f χ (F₁ μ) = φ at bound_iterated k_leq_R_bound card_le_two_pow_T ⊢
    replace card_le_two_pow_T := pow_le_pow_left₀ (by positivity) card_le_two_pow_T N₀
    have p1 : 0 ≤ C₁ ^ (r * r * N₀) := le_of_mul_le_mul_right ((zero_mul _).trans_le (le_of_le_of_eq (le_trans (by positivity) card_le_two_pow_T)
      (by rw [← pow_mul, mul_pow]))) (pow_pos (pow_pos mem_A_zero_iff k₁) (r * r * N₀))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left le_two_pow_T (by positivity))
    refine le_of_eq_of_le ?_ ((mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right k_leq_R_bound (pow_nonneg (norm_nonneg H) (r * r * N₀))).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left card_le_two_pow_T (pow_nonneg p0 (q * (a₁ * j)))))) bound_iterated (by positivity) ?_) block_matrix_assembly (by positivity) ?_).trans_eq ?_)
    · ring
    · ring
    · rw [← pow_mul, mul_pow]; positivity
    · rw [← pow_mul, mul_pow C₁]; positivity
    · rw [d1, d2]; ring
  · simp [p _ _ (f1 _ m₁), ← f2 _ _ (f1 _ m₁), ackermann_13, N.ne _ _ (f1 _ m₁), (n0 _ (X _ m₁)).2.2, h2, c0.1, c0.2]
  · simp [p _ _ (f1 _ m), (f2 _ _ (f1 _ m)).1 o, N.le.1.ne', a1.ne', ring_int_embedding.ne']
end diophantine_approximation_bounds_7.direct_sum_decomposition
