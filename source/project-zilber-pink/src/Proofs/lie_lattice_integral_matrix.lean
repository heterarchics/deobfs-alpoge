import Proofs.quadratic_form_bounded_approx
import Proofs.galois_coercion_approximation
import Proofs.adjoint_action_conjugacy

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.approximation_preservation_maps
open Matrix Finset automorphic_forms_lie_algebra automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.adjoint_action_conjugacy
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct indexed_function h_omega_set symm_implies toR omega_is_good good_sequence_properties inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra gram_matrix_determinant axiom_dimension_formula axiom_equivariance compatible_tau_lie approx_mod_integer valuation_divisibility_property_bounded_integer_matrix_constructions primrec_fst_of_tuple hermite_reduction_conditions)
open automorphic_forms (seminorm_structure delta_to_real_matrix)
open automorphic_forms.galois_coercion_approximation (coercion_mul_is_mul ultraproduct_inv conjugation_preserves_pairing congruent_inv_preserved)
open approximation_growth_bounds (growth_param_conditions E Le approximate_function up le_R_implies_le_E)
open almost_complex_lattice_automorphic (structure_alt_jac special_mu_set congruent_mod_n)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}

theorem span_element_scaling {ι : Type} {f : ι → ℚ} (h : ∀ i, rational_bounded_by B (f i)) : ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = B ! * f i ∧ |k i| ≤ (B ! * B : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd B.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)

theorem den (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (lie_algebra_decomp : axiom_dimension_formula) (existence_bound_lie_auxiliary : matrix_quadratic_form_bounds.gaussian_sum_period_domain.lie_algebra_growth_bound_property) : nullstellensatz_closure := fun D g m c R ⟨b, _⟩ ⟨seq_E6_toM, _, h1, h2⟩ => by
  obtain ⟨κ, matrix_right_inverse, matrix_left_inverse⟩ := existence_bound_lie_auxiliary g 1 one_pos R b seq_E6_toM (by rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) b))
  obtain ⟨N, n1, shift_two⟩ := (matrix_left_inverse c.h_lift_zmod c.τ₀ ((lie_algebra_decomp g _).2.1 _ (good_filter choice_cp_log_q_bound (tau_relation_holds c l1))).1).2 (R ! * R : ℕ) (Nat.cast_nonneg _) fun A a => by
    have s : ∀ Y ∈ c.h_lift_zmod, (∀ i j, rational_bounded_by R (Y i j)) → Y ∈ Submodule.span ℚ {x | x ∈ (c.h_lift_zmod : Set (matrix_over g ℚ)) ∧ ∃ z : matrix_over g ℤ, x = bilinear_form_shift_operator.map_int_to_rat z ∧
        ∀ i j, (|z i j| : ℝ) ≤ (R ! * R : ℕ)} := fun Y y h => by
      obtain ⟨k, e⟩ := span_element_scaling (f := fun p : fin_g_coproduct g × fin_g_coproduct g => Y p.1 p.2) fun p => h _ _
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 R.factorial_ne_zero : (R ! : ℚ) ≠ 0)).1 (Submodule.subset_span
        ⟨c.h_lift_zmod.smul_mem _ y, of fun i j => k (i, j), Matrix.ext fun i j => (e (i, j)).1.symm, fun i j => by exact_mod_cast (e (i, j)).2⟩)
    obtain ⟨x, w, rfl⟩ := (rational_algebra_membership_characterization c A).1 a
    rw [SetLike.mem_coe, rho_linear_map_apply, z_linear_map_apply]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.ρ i) (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)) (h1 i)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.z i) (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)) (h2 i)))
  have r := approximation_growth_bounds.E_geq_R_monotone_lower_bound 13 R
  refine ⟨N, (show N ≤ (R ! * R + 2) ^ κ by exact_mod_cast shift_two).trans (up (approximate_function (k := 13) b ?_)), n1⟩
  repeat' first | exact Le.le_of_le_R r | exact Le.le_of_le_R matrix_right_inverse | (apply Le.self_2; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial

def good_pair_structure_good_pair_approximation (𝔨 : Lie g) (N B : ℕ) : Prop := ∃ v : indexed_function g ℤ, (∀ a b, |v a b| ≤ B) ∧ ∀ A, omega_is_good (primrec_fst_of_tuple v A) ∈ 𝔨 ∧ (omega_is_good A ∈ 𝔨 → primrec_fst_of_tuple v A = (N : ℤ) • A)
theorem diagonal_torus_element_root_group_frobenius (s : ℤ) (A : matrix_over g ℤ) : omega_is_good (s • A) = (s : ℚ) • omega_is_good A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem padic_norm_separation {𝔨 h_finite_sub : Lie g} (triangular_action_conditions : 0 < N) (p : good_pair_structure_good_pair_approximation 𝔨 N B) (p' : good_pair_structure_good_pair_approximation h_finite_sub N B) (l : (g + g) * (g + g) * (B * B) + N * B < M) {ε ε' : matrix_over g ℤ}
    (h1 : approx_mod_integer M ε 1) (h2 : approx_mod_integer M ε' 1) (h : ∀ A ∈ h_finite_sub, omega_is_good ε * A * omega_is_good ε' ∈ 𝔨) : h_finite_sub ≤ 𝔨 := fun X hX => by
  obtain ⟨v, b, p⟩ := p
  obtain ⟨v', b', p'⟩ := p'
  obtain ⟨C, rfl⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h1
  obtain ⟨C', rfl⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h2
  have n0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast triangular_action_conditions.ne'
  have k : ∀ A : matrix_over g ℤ, omega_is_good A ∈ h_finite_sub → (∀ i j, |A i j| ≤ B) → omega_is_good A ∈ 𝔨 := fun A a s => by
    obtain ⟨W, e⟩ : ∃ W, (1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C') = A + (M : ℤ) • W := ⟨C * A * (1 + (M : ℤ) • C') + A * C', by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
    have u := (p ((1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C'))).2 (by rw [coercion_mul_is_mul, coercion_mul_is_mul]; exact h _ a)
    rw [e] at u
    refine (𝔨.toSubmodule.smul_mem_iff n0).1 (diagonal_torus_element_root_group_frobenius N A ▸ (?_ : primrec_fst_of_tuple v A = (N : ℤ) • A) ▸ (p A).1)
    ext i j
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨N * W i j - primrec_fst_of_tuple v W i j, ?_⟩ ((abs_sub _ _).trans_lt ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (B * B : ℤ) fun q _ => (abs_mul _ _).trans_le
        (mul_le_mul (b _ _) (s _ _) (abs_nonneg _) (Nat.cast_nonneg _)))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (s i j) (abs_nonneg _)))).trans_lt ?_)))
    · have := congrFun₂ u i j
      simp only [primrec_fst_of_tuple, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm (v _ _),
        ← mul_sum] at this ⊢
      linear_combination this
    simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.abs_cast]
    exact_mod_cast l
  obtain ⟨d, d0, A, e⟩ := automorphic_forms.galois_coercion_approximation.rational_matrix_denominator_bound X
  refine (𝔨.toSubmodule.smul_mem_iff d0).1 (e ▸ (𝔨.toSubmodule.smul_mem_iff n0).1 ?_)
  rw [← diagonal_torus_element_root_group_frobenius, ← (p' A).2 (e ▸ h_finite_sub.smul_mem d hX), show omega_is_good (primrec_fst_of_tuple v' A) = ∑ q : fin_g_coproduct g × fin_g_coproduct g, (A q.1 q.2 : ℚ) • omega_is_good (of fun i j => v' (i, j) q) from
    Matrix.ext fun i j => by simp [omega_is_good, primrec_fst_of_tuple, Matrix.sum_apply, mul_comm]]
  refine sum_mem fun q _ => Submodule.smul_mem _ _ (k _ ?_ fun _ _ => b' _ _)
  rw [show (of fun i j => v' (i, j) q) = primrec_fst_of_tuple v' (of fun i j => if (i, j) = q then 1 else 0) from Matrix.ext fun i j => by simp [primrec_fst_of_tuple]]
  exact (p' _).1
theorem reduction_conjugacy_main (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) {c : ℝ} {C : ℕ} (monomial_inverse_map : approximation_growth_bounds.lie_lattice_approximation_property g c C)
    (red : ∀ σ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 σ)) {𝔥 : Lie g} {τ₀ : triplet_structure g} (a₀ : good_sequence_properties 𝔥 τ₀) (hN : valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N)
    (l : (g + g) * (g + g) * (C * N ^ 2 * (C * N ^ 2)) + N * (C * N ^ 2) < M) {δ : multiplicative_submultiplicative g} (h_card_bound_27 : approx_mod_integer M δ.1 1) {τ : triplet_structure g} (hτ : τ ∈ h_omega_set 𝔥)
    (hτ' : matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 τ ∈ h_omega_set 𝔥) : seminorm_structure 𝔥 (delta_to_real_matrix δ) := fun A hA => by
  obtain ⟨-, -, top_divides_y0, -⟩ := (lie_algebra_decomp g τ₀).2.1 𝔥 a₀
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := choice_q_H_pi_bound g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : multiplicative_submultiplicative g), ∀ σ ∈ h_omega_set 𝔥, hermite_reduction_conditions c (matrix_quadratic_form_bounds.multiplicative_action_instance α.1 σ) → ∃ 𝔨, good_pair_structure_good_pair_approximation 𝔨 N (C * N ^ 2) ∧ ∀ X,
      X ∈ 𝔥 ↔ omega_is_good α.1 * X * omega_is_good α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := action_preserves_subspace_and_rank g _ (a2 α).1
    obtain ⟨𝔨, matrix_conjugate⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ matrix_conjugate
    have o := (f2 σ hσ.1).1 ((top_divides_y0 σ).1 hσ)
    obtain ⟨v, b, p⟩ := monomial_inverse_map 𝔨 _ N r (a1 _ _ ▸ o) (f1 α rfl N hN)
    refine ⟨𝔨, ⟨v, fun i j => by exact_mod_cast b i j, fun Y => ⟨(p Y).1, fun y => Matrix.ext fun i j => Int.cast_injective (α := ℝ) ?_⟩⟩,
      by rw [← Matrix.inv_eq_left_inv (ultraproduct_inv α)]; exact matrix_conjugate⟩
    simpa [primrec_fst_of_tuple, omega_is_good, -zsmul_eq_mul] using congrFun₂ (((le_H_plus_one_times_pi g 𝔨 _ o).2.2.2.2.2 N v ⟨hN.1, p⟩).2.1 _ (Submodule.subset_span ⟨_, y, rfl⟩)) i j
  obtain ⟨𝔨, matrix_right_inverse, matrix_left_inverse⟩ := k γ _ hτ' hγ
  obtain ⟨h_finite_sub, unit_shift_lemma, pair_four_eq_neg_2⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, coercion_mul_is_mul, ((a_le_t_minus_invR_times_J_with_Q _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have mod_p_map : ∀ α β : multiplicative_submultiplicative g, omega_is_good (α * β).1 = omega_is_good α.1 * omega_is_good β.1 := fun α β => coercion_mul_is_mul _ _
  have le := padic_norm_separation hN.1 matrix_right_inverse unit_shift_lemma l (conjugation_preserves_pairing γ (congruent_inv_preserved h_card_bound_27)) (conjugation_preserves_pairing γ h_card_bound_27) fun X hX => by
    have i := ultraproduct_inv (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (matrix_left_inverse _).1 ((pair_four_eq_neg_2 (omega_is_good (γ * δ)⁻¹.1 * X * omega_is_good (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, mod_p_map, mul_assoc] using this
  refine ⟨omega_is_good δ.1 * A * omega_is_good δ⁻¹.1, (matrix_left_inverse _).2 (by
    simpa only [_root_.mul_inv_rev, mod_p_map, mul_assoc] using le ((pair_four_eq_neg_2 A).1 hA)), ?_⟩
  have : delta_to_real_matrix δ = (omega_is_good δ.1).map (Rat.castHom ℝ) := by ext i j; simp [delta_to_real_matrix, omega_is_good]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, ultraproduct_inv, mul_one]

theorem integral_matrix_existence (m_divisible_by_three : pade_approximation_main) (lin : bounded_coefficient_growth) {L : structure_alt_jac n} {J₀ : Fin n → ℝ} {c : group_action_separation_structure L J₀ g m} (h₀ : J₀ ∈ special_mu_set L) {R : ℕ} (b : growth_param_conditions R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, rational_bounded_by R (c.ρ i a b)) (h2 : ∀ i a b, rational_bounded_by R (c.z i a b)) {a : multiplicative_submultiplicative g}
    (z : a ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod) (h : approx_mod_integer (3 * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, congruent_mod_n 3 X 1 ∧ respects_quadratic_scaling c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (fin_g_coproduct g × fin_g_coproduct g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have volume_bound_measure : ∀ u p, (A *ᵥ u) p = (continuous_linear_map_pi_proj ℚ c (u ∘ .inl) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := injectivity_of_decomposition c h₀ (rho_z_commute c _) (rho_z_commute c _) (Matrix.ext fun i j => (volume_bound_measure (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (volume_bound_measure _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (volume_bound_measure (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := span_element_scaling (f := fun p : Fin n × fin_g_coproduct g × fin_g_coproduct g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := span_element_scaling (f := fun p : Fin n × fin_g_coproduct g × fin_g_coproduct g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h
  have r : ∀ j, c.ρ j = continuous_linear_map_pi_proj ℚ c (Pi.single j 1) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, continuous_linear_map_pi_proj, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), matrix_conjugate ℝ a (toR (c.ρ j)) =
      continuous_linear_map_pi_proj ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + 3 * s i : ℤ)) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (rational_algebra_membership_characterization c _).1 ((((m_divisible_by_three g).2.2 c.h_lift_zmod).2.1 (matrix_conjugate ℚ a (c.ρ j))).1 (by
      rw [ad_action_commutes_with_toR]
      exact nz z _ (Submodule.subset_span ⟨_, (rational_algebra_membership_characterization c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : matrix_over g ℤ →+* matrix_over g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, matrix_conjugate ℚ a (c.ρ j) = c.ρ j + (3 * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : matrix_int_cast ℚ a = 1 + (3 * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have g_inverse_lipschitz : matrix_conjugate ℚ a (c.ρ j) = c.ρ j + (matrix_int_cast ℚ a * c.ρ j - c.ρ j * matrix_int_cast ℚ a) * matrix_int_cast ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), cast_mul_cast_inv_eq_one, mul_one, add_sub_cancel, sandwich_linear_map_apply]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [g_inverse_lipschitz, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = matrix_int_cast ℚ a⁻¹ from rfl]
      generalize matrix_int_cast ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← ad_action_commutes_with_toR, e, toR_map_add, embed_rational_commutes_with_toR, embed_weight_rational_commutes_with_toR]
    refine congrArg (continuous_linear_map_pi_proj ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + 3 * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := conjugacy_weight_surjection h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show continuous_linear_map_pi_proj ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem extract_witness_from_existential_bounded_field_degree_framework {T w x y : ℕ} (u1 : y ≤ T) (double_submodule_via_product : x ≤ T) (triple_product_of_t_minus_one_is_zero : w ≤ T) (u4 : g ≤ T) (h_snd_bound : N ≤ T) :
    Le 99 T (((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !))) :=
  have a : Le 3 T (g + g) := (Le.le_of_le_R u4).add (.le_of_le_R u4)
  have b : Le 3 T (w * N ^ 2) := (Le.le_of_le_R triple_product_of_t_minus_one_is_zero).mul (Le.pow (j := 0) (.le_of_le_R h_snd_bound) .rational_num_bound)
  have c : Le 5 T (N * (w * N ^ 2)) := (Le.le_of_le_R h_snd_bound).mul b.mono
  have d : Le 7 T (3 * (x ! * y !)) := Le.mul .rational_num_bound ((Le.le_factorial (j := 3) (.le_of_le_R double_submodule_via_product)).mul (Le.le_factorial (j := 3) (.le_of_le_R u1)))
  (((((a.mul a).mul (b.mul b)).add c).add .rational_num_bound).mul d).mono
theorem inst_mem_setOf (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (p : hodge_locus_property) (o : local_trivialization_exists) : main_implication_chain_monotonicity_growth_bounds := by
  rintro lin bounded_of_succ monomial_inverse_map D g m c R fiber_norm_scaling sz ⟨t, t0, t1, red⟩ τ p_lifts_to_ring
  obtain ⟨N, n1, shift_two⟩ := bounded_of_succ D g m c R fiber_norm_scaling sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := fiber_norm_scaling
  obtain ⟨seq_E6_toM, right_mul_end, h1, h2⟩ := sz
  have monomial_to_poly : ∀ {q}, rational_bounded_by R q → rational_bounded_by (E 1 R) q := fun h => ⟨le_R_implies_le_E 1 h.1, le_R_implies_le_E 1 h.2⟩
  have minimum_exponential_sum_implies_zero_derivative := fun a => integral_matrix_existence m_divisible_by_three lin D.mem (b.E 1) (approximation_growth_bounds.le_one_of_le_enum b ((((Le.le_of_le_R seq_E6_toM).add (.le_of_le_R seq_E6_toM)).mul ((Le.le_of_le_R seq_E6_toM).add (.le_of_le_R seq_E6_toM)) :
    Le 2 R _).mono)) (approximation_growth_bounds.le_one_of_le_enum b (((Le.le_of_le_R nR).add (.le_of_le_R right_mul_end) : Le 1 R _).mono)) (fun _ _ _ => monomial_to_poly (h1 _ _ _))
    (fun _ _ _ => monomial_to_poly (h2 _ _ _)) (a := a)
  have dl := fun δ τ => reduction_conjugacy_main choice_q_H_pi_bound le_H_plus_one_times_pi lie_algebra_decomp action_preserves_subspace_and_rank (monomial_inverse_map g t R b seq_E6_toM t0 t1) red (good_filter choice_cp_log_q_bound (tau_relation_holds c l1)) shift_two (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have double_submodule_via_product : E 1 (E 1 R) ≤ E 16 R := up (approximation_growth_bounds.E_add_cancel 1 1 R).le
  have triple_product_of_t_minus_one_is_zero : E 12 R ≤ E 16 R := up le_rfl
  have u4 := le_R_implies_le_E 16 seq_E6_toM
  generalize E 1 (E 1 R) = x at minimum_exponential_sum_implies_zero_derivative double_submodule_via_product
  generalize E 1 R = y, E 12 R = w at minimum_exponential_sum_implies_zero_derivative dl u1 triple_product_of_t_minus_one_is_zero
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (approximate_function (k := 16) b (extract_witness_from_existential_bounded_field_degree_framework u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero u4 n1)), fun δ h x hx x' hx' e => ?_⟩
  have z : δ ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing c.h_lift_zmod := Subgroup.subset_closure (dl δ (τ x) (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (h i j))
    (p_lifts_to_ring x hx).1 (e ▸ (p_lifts_to_ring x' hx').1))
  replace h : approx_mod_integer _ δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (h i j)
  obtain ⟨X, cg, hX⟩ := minimum_exponential_sum_implies_zero_derivative δ z h
  obtain ⟨X', -, hX'⟩ := minimum_exponential_sum_implies_zero_derivative δ⁻¹ (inv_mem z) (congruent_inv_preserved h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((conjugacy_unique D.mem (conjugacy_mul_product hX hX') (by rw [mul_inv_cancel]; exact identity_matrix_represents_ad_one)).trans gl_int_to_matrix_R_one.symm))
  have property_N := conjugacy_gl_int_implies_property D.mem l1 choice_q_H_pi_bound p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨property_N, cg⟩, fun y hy => ?_⟩
  have v1 := p_lifts_to_ring _ (property_N.2.subset ⟨y, hy, rfl⟩)
  have v2 := conjugacy_preserves_orbit D.mem l1 choice_q_H_pi_bound p hX (p_lifts_to_ring y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end fast_growing_bounds_algebraic.B.approximation_preservation_maps
