import Proofs.eta_omega_vectors
import Proofs.divisibility_property_witness
import Proofs.monotone_divisibility_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.ideal_saturation_main_theorems AddSubgroup
def divisibility_property_def (F : ℕ → ℕ) : Prop := universal_tuple_predicate fun _ D μ₀ g r B 𝔲 e => ∀ R N, good_parameters_condition e R → 0 < N → N ≤ R → ∃ e' : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲, good_parameters_condition e' (F R) ∧
  ∀ M Λ, good_triples_height.OpSubgroupStructure 9 g M → (F R).factorial ∣ M → e'.arithmetic_group_condition_automorphic_transfer_framework M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
namespace conjugation_graded_scaling
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over multiplicative_submultiplicative omega_is_good)
open theta_series_lie_algebra (g_inverse_lipschitz low fixes_low_vectors)
open approximation_growth_bounds (growth_param_conditions E Le)
variable {g r : ℕ}

section
variable {β : multiplicative_submultiplicative (g + r)} (p : fixes_low_vectors β)
include p
theorem beta_inl_diagonal_entry (j : Fin r) (a) : β.1 a (g_inverse_lipschitz g r (.inr (.inl j))) = (1 : matrix_over (g + r) ℤ) a (g_inverse_lipschitz g r (.inr (.inl j))) := by
  have q := p j
  rw [low, mulVec_single_one] at q
  exact (congrFun q a).trans ((Pi.single_apply _ _ _).trans Matrix.one_apply.symm)
theorem beta_inr_diagonal_entry (j : Fin r) (b) : β.1 (g_inverse_lipschitz g r (.inr (.inr j))) b = (1 : matrix_over (g + r) ℤ) (g_inverse_lipschitz g r (.inr (.inr j))) b := by
  have q := congrArg (low ℤ g j ᵥ* ·) (SymplecticGroup.mem_iff'.1 β.2)
  have u : low ℤ g j ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g j)) 1 := by
    rw [low, single_one_vecMul]
    ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [← vecMul_vecMul, vecMul_transpose] at q
  rw [p j, u, neg_vecMul, neg_inj, single_one_vecMul] at q
  exact (congrFun q b).trans ((Pi.single_apply _ _ _).trans ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm))
theorem congr_pred {c : ℕ} (h : (c : ℚ) ≠ 0) {ε : ℤ} (o : Fin r → ε = 1) (u : ∀ i j, (c : ℤ) ∣ (theta_series_lie_algebra.submatrix_top_left_sum_type β.1 - ε • (1 : matrix_over g ℤ)) i j) :
    monotone_predicate_le c (matrix_conjugate (c : ℚ) (omega_is_good β.1) - (ε : ℚ) • (1 : matrix_over (g + r) ℚ)) := fun a b => by
  rw [Matrix.sub_apply, conj_ring_equiv_apply h, Matrix.smul_apply, smul_eq_mul, omega_is_good, map_apply]
  have : (ε = 1 ∧ β.1 a b = (1 : matrix_over (g + r) ℤ) a b) ∨ (∃ k : ℕ, ω g r a - ω g r b = (k + 1 : ℕ)) ∨
      ∃ i j, a = g_inverse_lipschitz g r (.inl i) ∧ b = g_inverse_lipschitz g r (.inl j) := by
    obtain ⟨a | a | a, rfl⟩ := (g_inverse_lipschitz g r).surjective a <;> obtain ⟨b | b | b, rfl⟩ := (g_inverse_lipschitz g r).surjective b
    exacts [.inr (.inr ⟨a, b, rfl, rfl⟩), .inl ⟨o b, beta_inl_diagonal_entry p b _⟩, .inr (.inl ⟨0, by rw [omega_embed_inl_zero, omega_embed_inr_inr_neg_one]; rfl⟩),
      .inr (.inl ⟨0, by rw [omega_embed_inr_inl_one, omega_embed_inl_zero]; rfl⟩), .inl ⟨o b, beta_inl_diagonal_entry p b _⟩, .inr (.inl ⟨1, by rw [omega_embed_inr_inl_one, omega_embed_inr_inr_neg_one]; rfl⟩),
      .inl ⟨o a, beta_inr_diagonal_entry p a _⟩, .inl ⟨o a, beta_inr_diagonal_entry p a _⟩, .inl ⟨o a, beta_inr_diagonal_entry p a _⟩]
  obtain ⟨e, q⟩ | ⟨k, q⟩ | ⟨i, j, rfl, rfl⟩ := this
  · rw [e, q]
    by_cases i : a = b
    · subst i
      rw [sub_self, zpow_zero, one_apply_eq, one_apply_eq, Int.cast_one, sub_self]
      exact zero_mem _
    · rw [one_apply_ne i, one_apply_ne i, Int.cast_zero, mul_zero, mul_zero, sub_self]
      exact zero_mem _
  · rw [q, zpow_natCast, one_apply_ne fun i => by rw [i, sub_self] at q; omega]
    exact ⟨c ^ k * β.1 a b, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨k, q⟩ := u i j
    have f : ∀ i, Sum.map (Fin.castAdd r) (Fin.castAdd r) i = g_inverse_lipschitz g r (.inl i) := by rintro (i | i) <;> rfl
    rw [Matrix.sub_apply, theta_series_lie_algebra.submatrix_top_left_sum_type, submatrix_apply, f, f, Matrix.smul_apply, smul_eq_mul] at q
    refine ⟨k, ?_⟩
    rw [omega_embed_inl_zero, omega_embed_inl_zero, sub_eq_iff_eq_add.1 q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, mul_comm]
end
theorem den {b : ℕ} {q : ℚ} (h : fast_growing_bounds_algebraic.rational_bounded_by b q) : q ∈ zmultiples (b.factorial : ℚ)⁻¹ := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h.2
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ b.factorial_ne_zero))
  refine ⟨q.num * k, ?_⟩
  simp only [zsmul_eq_mul, e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp
theorem integer_bounded_by_99 {b : ℕ} {q : ℚ} (h : fast_growing_bounds_algebraic.rational_bounded_by b q) (a) : fast_growing_bounds_algebraic.rational_bounded_by b (q ^ ω g r a) := by
  obtain ⟨a | a | a, rfl⟩ := (g_inverse_lipschitz g r).surjective a
  · rw [omega_embed_inl_zero, zpow_zero]
    exact fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds (B := 1) ⟨by simp, by simp⟩ (q.den_pos.trans_le h.2)
  · rwa [omega_embed_inr_inl_one, zpow_one]
  · rw [omega_embed_inr_inr_neg_one, _root_.zpow_neg_one]
    exact fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.height_invariance_under_inverse h

variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
def Φ : Matrix (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) ⊕ Fin B.D.n) (Fin n) ℚ := fromRows (of fun p k => e.ρ (Pi.single k 1) p.1 p.2) e.α
theorem real_to_complex (X : sq_matrix n ℚ) (k a b) : (Φ e * X) (.inl (a, b)) k = e.ρ (X *ᵥ Pi.single k 1) a b := by
  rw [mulVec_single_one, pi_eq_sum_univ' (X.col k), map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
theorem low_map_injective {C : Matrix (Fin n) (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) ⊕ Fin B.D.n) ℚ} (h : Φ e * C * Φ e = Φ e) : C * Φ e = 1 := by
  rw [Matrix.mul_assoc] at h
  replace h := h.trans (Matrix.mul_one _).symm
  ext i k
  have := ideal_saturation_main_theorems.inj e (x := (C * Φ e) *ᵥ Pi.single k 1) (y := (1 : sq_matrix n ℚ) *ᵥ Pi.single k 1) (Matrix.ext fun a b => by rw [← real_to_complex, ← real_to_complex, h]) (by
    rw [mulVec_mulVec, mulVec_mulVec, show e.α * (C * Φ e) = e.α * (1 : sq_matrix n ℚ) from Matrix.ext fun a => congrFun (congrFun h (.inr a))])
  rw [mulVec_single_one, mulVec_single_one] at this
  exact congrFun this i
theorem index_type_constructor {c d : ℚ} {G : sq_matrix n ℚ} {β : matrix_over (g + r) ℚ} {δ : sq_matrix B.D.n ℚ} {ε : ℤ} (s : monotone_predicate_le d (Φ e)) (i : monotone_predicate_le 1 G) (u : (ε : ℚ) * ε = 1)
    (y : monotone_predicate_le c (β - (ε : ℚ) • (1 : matrix_over (g + r) ℚ)))
    (z : monotone_predicate_le c (δ - 1)) (h : ideal_saturation_main_theorems.projection_pair_data e β δ G) : monotone_predicate_le (c * d) (Φ e * (G - 1)) := by
  rintro (⟨a, b⟩ | a) k
  · have v : ∀ X : sq_matrix n ℚ, monotone_predicate_le 1 X → monotone_predicate_le d (e.ρ (X *ᵥ Pi.single k 1)) := fun X x a b => by rw [← real_to_complex]; exact s.over_morphism_component_properties x _ _
    have := zsmul_mem ((y.mul (v 1 is_rational_identity)).sub_2 (((v G i).mul y).mono 1 (by rw [Int.cast_one,       one_mul, mul_comm])) a b) ε
    rw [one_mulVec, sub_mul, mul_sub, h.2, sub_sub_sub_cancel_left, mul_smul_comm, smul_mul_assoc,       mul_one, one_mul, ← smul_sub,
      Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, u, one_mul] at this
    rwa [real_to_complex, sub_mulVec, one_mulVec, map_sub]
  · have := z.mul (show monotone_predicate_le d e.α from fun a => s (.inr a)) a k
    rwa [show (δ - 1) * e.α = e.α * (G - 1) by rw [Matrix.sub_mul, Matrix.mul_sub, h.1, Matrix.one_mul, Matrix.mul_one]] at this

theorem theorem_bound_estimates (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (go : theta_series_lie_algebra.existence_of_cover 9) (F : ℕ → ℕ) (f : fast_growing_bounds_algebraic.fast_growing_structure F) : divisibility_property_def F := by
  intro n D μ₀ _ g r B 𝔲 e R N s triangular_action_conditions K_analytic_subring
  obtain ⟨⟨nR, -⟩, seq_E6_toM, ⟨⟨b, ⟨n_prime, -⟩, -⟩, -⟩, sα, h_vanishing_height, -⟩ := id s
  have l : E 4 (E 1 R) ≤ F R := (approximation_growth_bounds.E_add_cancel 4 1 R).trans_le (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) f b le_rfl)
  replace b : growth_param_conditions R := b
  have f_preserves_bound := Fact.mk (b.E 1)
  have : ideal_saturation_main_theorems.N.local_chart_structure_nonvanishing_interpolation (E 1 R) (Fin n) := ⟨(Fintype.card_fin n).trans_le (nR.trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R))⟩
  have : ideal_saturation_main_theorems.N.local_chart_structure_nonvanishing_interpolation (E 1 R) (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) ⊕ Fin B.D.n) := ⟨by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact approximation_growth_bounds.le_one_of_le_enum b (.add (.mul (.add (.le_of_le_R seq_E6_toM) (.le_of_le_R seq_E6_toM)) (.add (.le_of_le_R seq_E6_toM) (.le_of_le_R seq_E6_toM))) (.le_of_le_R n_prime))⟩
  have sig_preservation_result : ∀ ν, ideal_saturation_main_theorems.N.spectral_gap_data ν (E 1 R) (Φ e) := fun ν => .row_at_label (fun p k => covering_conjecture_and_divisibility_results.matrix_rational_bound bounded_complex_number_property_holds_root_norm_and_integrality (h_vanishing_height k) ν p.1 p.2) (covering_conjecture_and_divisibility_results.matrix_rational_bound bounded_complex_number_property_holds_root_norm_and_integrality sα ν)
  obtain ⟨C, hC, gaussian_sum⟩ := (sig_preservation_result 0).rapid_growth_sequence
  have hd : (E 1 (E 1 R)).factorial ≤ E 2 (E 1 R) := approximation_growth_bounds.approximate_function f_preserves_bound.1 (Le.le_factorial (.le_of_le_R le_rfl))
  have d0 := (E 1 (E 1 R)).factorial_pos
  have matrix_intertwining : monotone_predicate_le ((E 1 (E 1 R)).factorial : ℚ)⁻¹ (Φ e) := fun p k => den (sig_preservation_result 1 p k)
  have iC : monotone_predicate_le ((E 1 (E 1 R)).factorial : ℚ)⁻¹ C := fun p k => den (gaussian_sum p k)
  generalize (E 1 (E 1 R)).factorial = d at hd d0 matrix_intertwining iC
  have hc : N * d * d ≤ E 3 (E 1 R) := approximation_growth_bounds.approximate_function f_preserves_bound.1 (.mul (.mul (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 (K_analytic_subring.trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)))) (.le_of_le_R hd)) (.le_of_le_R hd))
  have c0 : 0 < N * d * d := by positivity
  have ce : (d : ℚ)⁻¹ * ((N * d * d : ℕ) * (d : ℚ)⁻¹) = N := by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
    push_cast
    field_simp
  generalize N * d * d = c at hc c0 ce
  have h : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
  have h' := inv_ne_zero h
  have t : fast_growing_bounds_algebraic.rational_bounded_by c (c : ℚ)⁻¹ := fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.height_invariance_under_inverse ⟨by simp, (Rat.den_natCast c).trans_le c0⟩
  obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param, -, e6_weight_finset⟩ := diophantine_approximation_bounds_7.E.event_relation_monotone_in_second_arg s (F_strictly_exceeds_identity f R).le
  refine ⟨val_eval_in_subring e h' (by rw [inv_inv]; exact Rat.den_natCast c), ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param, fun k p q => ?_, e6_weight_finset⟩, fun M Λ lv dvd_map G γ m i j => ?_⟩
  · have := fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds (fast_growing_bounds_algebraic.B.bounded_mul_monotonicity_growth_bounds (fast_growing_bounds_algebraic.B.bounded_mul_monotonicity_growth_bounds (integer_bounded_by_99 t p) (covering_conjecture_and_divisibility_results.matrix_rational_bound bounded_complex_number_property_holds_root_norm_and_integrality (h_vanishing_height k) 3 p q)) (integer_bounded_by_99 (fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.height_invariance_under_inverse t) q))
      ((approximation_growth_bounds.approximate_function f_preserves_bound.1 (.mul (.mul (.le_of_le_R hc) (.le_of_le_R le_rfl)) (.le_of_le_R hc))).trans l)
    change fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry _ (matrix_conjugate (c : ℚ)⁻¹ (e.ρ (Pi.single k 1)) p q)
    rw [conjugation_map_apply, h_lift_zmod, h_lift_zmod, mul_diagonal, diagonal_mul]
    exact diophantine_approximation_bounds_7.E.prop_implies_succ this.1 this.2
  · obtain ⟨β, atom_beta_pair, δ, mδ, r1, r2⟩ := G.2.1 γ m
    obtain ⟨κ, 𝒯, decomposition_bounded_approximation_arrays⟩ := go g M lv
    have graded_alg_hom_iterated := a.b.ps_val_galois g r M κ 𝒯 decomposition_bounded_approximation_arrays
    have countable_mv_polynomial : (c : ℤ) ∣ M := Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial c0 ((hc.trans (approximation_growth_bounds.E_mono_left (by omega) _)).trans l)).trans dvd_map)
    have c2 : (c : ℤ) ∣ (2 * M : ℕ) := countable_mv_polynomial.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 2))
    obtain ⟨ε, u, o, w⟩ : ∃ ε : ℤ, (ε : ℚ) * ε = 1 ∧ (Fin r → ε = 1) ∧ ∀ i j, (c : ℤ) ∣ (theta_series_lie_algebra.submatrix_top_left_sum_type β.1 - ε • (1 : matrix_over g ℤ)) i j := by
      obtain w | ⟨height_zero_real, w⟩ := (graded_alg_hom_iterated.gamma_component_divisibility β atom_beta_pair).1
      · exact ⟨1, by simp, fun _ => rfl, fun i j => by rw [one_smul]; exact c2.trans (w i j)⟩
      · exact ⟨-1, by simp, fun j => absurd j.2 (by omega), fun i j => by rw [neg_one_smul]; exact c2.trans (w i j)⟩
    obtain ⟨k, q⟩ := iC.mul (index_type_constructor e matrix_intertwining (is_rational_int_matrix_cast γ.1) u (congr_pred ((graded_alg_hom_iterated.mem β).1 atom_beta_pair).1 h o w)
      (is_rational_divisible_int_matrix_minus_one fun i j => countable_mv_polynomial.trans ((((x.lv B.D M).1 δ).1 mδ).2 i j)) ⟨r1, fun y => by
        have : matrix_conjugate (c : ℚ)⁻¹⁻¹ (matrix_conjugate (c : ℚ)⁻¹ (e.ρ (γ.1.map Int.cast *ᵥ y)) * omega_is_good β.1) =
            matrix_conjugate (c : ℚ)⁻¹⁻¹ (omega_is_good β.1 * matrix_conjugate (c : ℚ)⁻¹ (e.ρ y)) := congrArg _ (r2 y)
        rwa [conj_map_sylvester (inv_ne_zero h'), conj_map_sylvester (inv_ne_zero h'), ad_action_mul h', ad_action_mul h', inv_inv] at this⟩) i j
    rw [← Matrix.mul_assoc, low_map_injective e hC, Matrix.one_mul, ce] at q
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [zsmul_eq_mul, Matrix.sub_apply, map_apply, Matrix.one_apply] at q ⊢
    push_cast
    rw [← q, mul_comm]
end conjugation_graded_scaling
end diophantine_approximation_bounds_7.Q
