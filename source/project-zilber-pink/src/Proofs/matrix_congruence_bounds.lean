import Proofs.schwarz_lemma_monotonicity
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure Asymptotics
open frobenius_lift_framework (rule_entry is_clearable_by_scaling Eqv matrix_reduction_relation map_int_to_rat)
open W (integrality_conditions_main theta_functoriality structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar refined_local_solution_data)
open E (vector_field_and_frame_conditions rep_pair_admissibility)
open lie_adjugation_intertwining (compatible_embedding_structure)
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {p p' E N M q : ℕ} {g g' : sq_matrix D₀.n ℚ} {α : compatible_embedding_structure D₀ D}

theorem property_monotone_in_cover (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    obtain ⟨⟨e, a⟩, e', b⟩ := And.intro a b
    refine ⟨e + e' + 1, fun X h => ?_⟩
    have l := one_le_two.trans h
    rw [map_add, pow_succ]
    linarith [(a X h).trans (pow_le_pow_right₀ l (e.le_add_right e')), (b X h).trans (pow_le_pow_right₀ l (e'.le_add_left e)),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X ^ (e + e'))]
  | monomial n a => exact ⟨a + n, fun X h => by
      rw [Polynomial.aeval_monomial, pow_add, eq_natCast]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (nat_plus_one_le_pow_of_two_le h a)) (by positivity)⟩
theorem matrix_product_composition_filtered_ring_approximation {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : vec_2 c ℝ) :
    integrality_conditions_main (α * β) y = integrality_conditions_main α (integrality_conditions_main β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem mapped_eval_equals_eigenvalue (γ : gl_int D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main (map_int_to_rat γ.1) y = multiplicative_action_instance γ y := of_scalar_gamma γ y
theorem mul_integral_extension_automorphism_2 {n : ℕ} (γ δ : gl_int n) : map_int_to_rat (γ * δ).1 = map_int_to_rat γ.1 * map_int_to_rat δ.1 := map_mul (matrix_int_cast n) _ _
theorem inverse_property {n : ℕ} (γ : gl_int n) : map_int_to_rat γ⁻¹.1 * map_int_to_rat γ.1 = 1 := mul_eq_one_comm.1 (gamma_map_mul_inverse γ)
theorem integer_matrix_iff_scalar_multiple {x : ℚ} (h : 0 < q) : x.den ∣ q ↔ (q : ℚ) * x ∈ (Int.castRingHom ℚ).range := ⟨fun ⟨c, e⟩ => ⟨c * x.num, by
    rw [e, eq_intCast]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩, fun ⟨z, e⟩ => by
  have : x = Rat.divInt z q := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity), mul_comm]; exact e.symm
  exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)⟩
theorem matrix_product_denominator_bound {Y : ℕ} (h : theta_functoriality D₀ D α M Y) (M0 : 0 < M) (d : ∀ i j, (α i j).den ∣ M) (i : D₀.matroid_isomorphism D₀ g) (e : is_clearable_by_scaling q g) :
    theta_functoriality D₀ D (α * g) (M * q) Y ∧ ∀ i j, ((α * g) i j).den ∣ M * q := by
  have p := mul_pos M0 e.1
  have k : ∀ i j, ((α * g) i j).den ∣ M * q := fun i j => (integer_matrix_iff_scalar_multiple p).2 (by
    rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
    exact sum_mem fun l _ => mul_mul_mul_comm (M : ℚ) _ _ _ ▸ mul_mem ((integer_matrix_iff_scalar_multiple M0).1 (d i l))
      ((integer_matrix_iff_scalar_multiple e.1).1 (rat_matrix_smul_denominator_divides e.1 (membership_char_q_scaled.1 e).2.2.1 l j)))
  exact ⟨⟨⟨_, p, le_rfl, k⟩, (rank_mul_eq_left_of_isUnit_det g α (det_unit_of i)).trans h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => matrix_product_composition_filtered_ring_approximation α g y ▸ h.2.2.2.1 _ (i.2.2.2 y m), h.2.2.2.2.1, h.2.2.2.2.2.trans (Submodule.span_mono
      fun v ⟨ω, x, a, b⟩ => ⟨ω, g⁻¹ *ᵥ x, a, by
        rw [b, mulVec_mulVec x (α * g), Matrix.mul_nonsing_inv_cancel_right _ _ (det_unit_of i)]⟩)⟩, k⟩
theorem zero_set_in_family (h : 0 < E) : (1 : sq_matrix D.n ℚ) ∈ compatible_subring_structure D p E N := ⟨identity_satisfies_predicate.2.2, ⟨0, (pow_zero p).trans_le h, membership_char_q_scaled.2 ⟨by simp, by simp,
  nsmul_mem (one_mem _) _, by rw [inv_one]; exact nsmul_mem (one_mem _) _⟩⟩, equiv_power_char.2 ⟨0, 0, zero_mem _, by simp⟩⟩
theorem pushforward_witness_existence (h : g ∈ compatible_subring_structure D₀ p E N) (h' : g' ∈ compatible_subring_structure D₀ p' E N) : ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧ D₀.Hom D₀ (g * g') ∧
    is_clearable_by_scaling (p ^ a * p' ^ b) (g * g') ∧ Eqv (p * p') N (g * g') 1 := by
  have i := unit_mul_closed (fractional_ideal_det_implies h) (fractional_ideal_det_implies h')
  obtain ⟨-, ⟨a, l, d⟩, e⟩ := h
  obtain ⟨-, ⟨b, l', d'⟩, e'⟩ := h'
  obtain ⟨p0, -, d1, d2⟩ := membership_char_q_scaled.1 d
  obtain ⟨p1, -, d3, D4_vec_mul_injective⟩ := membership_char_q_scaled.1 d'
  obtain ⟨m, S, s, e⟩ := equiv_power_char.1 e
  obtain ⟨m', S', s', e'⟩ := equiv_power_char.1 e'
  refine ⟨a, b, l, l', i.2.2, membership_char_q_scaled.2 ⟨mul_pos p0 p1, (det_unit_of i).ne_zero, smul_mul_smul_comm (p ^ a) g _ g' ▸ mul_mem d1 d3, by
    rw [Matrix.mul_inv_rev, mul_comm, ← smul_mul_smul_comm]; exact mul_mem D4_vec_mul_injective d2⟩, equiv_power_char.2 ⟨m + b + m', _, add_mem
      (nsmul_mem (mul_mem s d3) (p ^ (b + m') * p' ^ (m + m'))) (nsmul_mem s' (p ^ (m + b + m') * p' ^ (m + b))), ?_⟩⟩
  rw [smul_add, smul_comm N, smul_comm N _ S', ← smul_mul_assoc N, ← e, ← e', smul_mul_smul_comm, smul_smul, smul_smul,
    show p ^ (b + m') * p' ^ (m + m') * (p ^ m * p' ^ b) = (p * p') ^ (m + b + m') by ring,
    show p ^ (m + b + m') * p' ^ (m + b) * p' ^ m' = (p * p') ^ (m + b + m') by ring, ← smul_add, sub_mul, one_mul,
    sub_add_sub_cancel]
theorem weighted_sum_implies_E_positive {C : D.galois_descent_data_approximation_admissibility} {v : rule_entry p} {x y} (h : matrix_reduction_relation C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem aeval_monomial_in_V {n : ℕ} (p : 0 < N) (𝒢 : Submonoid (sq_matrix n (ZMod N))) {u u' u₀ γ : sq_matrix n ℤ} (i : congruent_mod_n N (u' * u) 1) (e : congruent_mod_n N (u * γ) u₀)
    (a : u.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) (b : u₀.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) : γ.map (Int.cast : ℤ → ZMod N) ∈ 𝒢 := by
  haveI : NeZero N := ⟨p.ne'⟩
  let f := (Int.castRingHom (ZMod N)).mapMatrix (m := Fin n)
  obtain ⟨m, m0, z⟩ := (isOfFinOrder_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    ((map_mul f _ _).symm.trans ((transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 i).trans (map_one f)))))).exists_pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 m0
  have := mul_mem (pow_mem (show f u ∈ 𝒢 from a) m) (show f u₀ ∈ 𝒢 from b)
  rwa [← show f u * f γ = f u₀ from (map_mul f _ _).symm.trans (transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 e), ← mul_assoc, ← pow_succ, z, one_mul] at this
theorem bounded_growth_implies_nonvanishing {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y η} (m : y ∈ D.X) (h : C.bounded_growth_embeddings k y η) : nonvanishing_up_to_scalar η (C.θ 3 y) :=
  ⟨(card_le_two_pow_T C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem vector_bound_propagation {r : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : refined_local_solution_data D z Ξ B s 𝔇) : (∀ i, structure_ambient_group_axioms D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, nonvanishing_up_to_scalar η (z y) → nonvanishing_up_to_scalar (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, structure_ambient_group_axioms D.X (B + 2 * r) 1 (s · i) z := fun i => W.scaled_power_adjoin_integral.bounded_root_growth_condition _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.scaled_power_adjoin_integral.constant_integral_coeff (isIntegral_intCast _)) (W.scaled_power_adjoin_integral.approx_mul_X j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using le_implies_bound_relation (le_pointwise_from_family (k i) m) q⟩⟩
  have := (le_pointwise_from_family (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (good_dim D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0
theorem log_n_upper_bound {X : ℝ} {A E a n₁ n₂ n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hE : (E : ℝ) ≤ X) (h₁ : n₁ ≤ E ^ a) (h₂ : n₂ ≤ E ^ a)
    (l : n ≤ A + A * (1 * n₁) + A * (n₁ * n₂)) : Real.log (1 + n) ≤ (2 * a + 3 : ℕ) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have k : ∀ {m : ℕ}, m ≤ E ^ a → (m : ℝ) ≤ Real.exp X ^ a := fun q => (Nat.cast_le.2 q).trans ((Nat.cast_pow _ _).trans_le
    (pow_le_pow_left₀ E.cast_nonneg (by linarith) a))
  have a2 := k h₁
  have a3 := k h₂
  have a_le_t_minus_invR_times_J_with_Q := one_le_pow₀ (n := a) (show 1 ≤ Real.exp X by linarith)
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_nat_mul]
  have l' : (n : ℝ) ≤ A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂) := by exact_mod_cast l.trans_eq (by ring)
  generalize Real.exp X = T at e a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ⊢
  have T1 : 1 ≤ T := by linarith
  calc (1 : ℝ) + n ≤ 1 * (1 * 1) + (A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂)) := by linarith
    _ ≤ T * (T ^ a * T ^ a) + (T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a)) := by gcongr
    _ = T ^ (2 * a + 1) * 4 := by ring
    _ ≤ T ^ (2 * a + 1) * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
