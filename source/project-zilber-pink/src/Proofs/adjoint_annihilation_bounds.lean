import Proofs.adjoin_semiconjugacy
import Proofs.fixing_subgroup_galois

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound B Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N discriminant_log_bound_frobenius_height_conjectures hypotheses_implies_contradiction)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open lie_adjugation_intertwining.R (condition_k_monotone_in_k abs_le_mul_height_one triangle_inequality_gsm span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open almost_complex_lattice_automorphic.LT (rational_to_complex_matrix_embedding ad_rational_lift ad_product_commutes_with_embedding)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open scoped IntermediateField
section
variable {n m : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime]
theorem matrix_power_fixpoint {R : Type} [CommRing R] {g : sq_matrix n R} {b} (e : g *ᵥ b = b) (j : ℕ) : g ^ j *ᵥ b = b := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]
  | succ j h => rw [pow_succ, ← mulVec_mulVec, e, h]
theorem ad_annihilates_fixpoint {g : sq_matrix n ℚ_[l]} {a b} (h : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) (e : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := h.elim fun _ t =>
  tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp t.2) (tendsto_const_nhds.congr fun j => by
    simp [smul_mulVec, sub_mulVec, matrix_power_fixpoint e])
theorem ring_hom_commutes_with_embedding (κ : ℚ_[l] →+* ℂ) (a : vec_2 n ℚ) : κ ∘ option_elim_nat a = rational_to_complex_matrix_embedding n a := funext fun _ => map_ratCast κ _
theorem ad_vanishing_preserved_by_ring_hom (κ : ℚ_[l] →+* ℂ) {a b : vec_2 n ℚ_[l]} : ad L ℂ (κ ∘ a) *ᵥ (κ ∘ b) = 0 ↔ ad L ℚ_[l] a *ᵥ b = 0 := by
  rw [← map_ad_map, ← weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes]
  exact ⟨fun h => funext fun i => (map_eq_zero κ).1 (congrFun h i), fun h => h ▸ funext fun _ => map_zero κ⟩
theorem ad_annihilator_kernel_membership {t : vec_2 n ℚ} {b} (h : ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ b = 0) : b ∈ cons_bit (LinearMap.ker (ad L ℚ t).mulVecLin) :=
  lie_algebra_galois_descent.2 fun φ => funext fun i => by
    simpa [ad_rational_lift, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem ad_vanishing_extends_to_complexification {V W : nat_le_mul_class n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b = 0) : ∀ a ∈ cons_bit V, ∀ b ∈ cons_bit W, ad L ℂ a *ᵥ b = 0 := fun a u b v =>
  (span_le_iff (S := ⊥)).2 (fun _ u => (congrArg _ u).trans (map_zero _)) (bracket_span_closure (W' := ⊥) h a u b v)
end
theorem limit_commutator_implies_centralization {X : ℝ} {a b e f : ℕ} (x : 2 ≤ X) (a0 : 0 < a) (index_three : 0 < b) (p : Real.log a ≤ X ^ e) (q : Real.log b ≤ X ^ f) :
    Real.log (a * b : ℕ) ≤ X ^ (e + f + 1) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact big_O_add x p q
theorem log_le_power {X : ℝ} (x : 2 ≤ X) (c : ℕ) : Real.log c ≤ X ^ c := (Real.log_le_self c.cast_nonneg).trans (nat_cast_le_X_pow x c)
theorem poly_q_is {a X : ℝ} (h : a ≤ X) : a ≤ X ^ 1 := h.trans_eq (pow_one X).symm
variable {D : data_bundle_almost_complex_lattice_automorphic} {S : zeta_measure_structure}
theorem at_4 (z_in_valuation_subring : kernel_decomposition_property) (bounded_search_existence : refinement_existence) {y U t B} (g : height_growth_structure D y U t B) (m : transfer_relation_at_N D (closure_transfer_across_spans D U)) {A a b : vec_2 D.n ℂ} (r : PerfectoidData D (closure_transfer_across_spans D U) A)
    (p : ad D.L ℂ A *ᵥ a = 0) (q : ad D.L ℂ A *ᵥ b = 0) (p' : ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat t)) *ᵥ a = 0)
    (q' : ad D.L ℂ (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat t)) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  obtain ⟨s1, s2, -⟩ := bounded_search_existence D U y g.energy_minus_max_def.1.1
  obtain ⟨integer_matrix_one, total_scale⟩ := z_in_valuation_subring D U y A s1 m r
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (total_scale a (integer_matrix_one a p))
  rw [mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie, ad_vanishing_extends_to_complexification (fun a u b v => mem_iff_ad_zero.1 v a u) s hs.1 _ (set_Q_membership (s2.ge g.linear_form_in_ideal.1.1)), neg_zero, zero_add] at p'
  rw [ad_additive_adjoint_structure_constants, add_mulVec, integer_matrix_one b q s hs, zero_add]
  exact ad_vanishing_extends_to_complexification g.linear_form_in_ideal.2.2 c (complex_span_inf.ge ⟨s2 ▸ hc, ad_annihilator_kernel_membership p'⟩) b (ad_annihilator_kernel_membership q')
theorem bounded_integer_bound {U : nat_le_mul_class D.n} {N N' : ℕ} (o : 0 < N') (q : ℚ) (e : q * N = N') (h : ∀ a, ∃ b b', cast_vec_int_to_rat b' = q • cast_vec_int_to_rat b ∧ cast_vec_int_to_rat b ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat b) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N' := ⟨o, fun a => by
  obtain ⟨b, b', f, u, k⟩ := h a
  exact ⟨b', f ▸ U.smul_mem q u, fun x v => by rw [f, ← e, mul_smul, ← smul_sub, smul_dotProduct, k x v, smul_zero]⟩⟩
theorem fixed_point_transfer (gen : adjoin_closure_property) (z_in_valuation_subring : kernel_decomposition_property) (t_is_divisible_by_p : adic_convergence_implies_property) (log : p_adic_log_spectrum_bound) (galois_discriminant_cond : galois_discriminant_condition) (bounded_search_existence : refinement_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) : prop_d_via_conjunction_transfer S := fun x ty D U₀ s cr => by
  obtain ⟨r₀, _, r2, tower_one_lower_bound⟩ := x.span_of_algebra_map_image.1 D U₀ s
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', -, span_of_algebra_map_image⟩ := x.span_of_algebra_map_image.2.2.1 x.ar.1 D (square_root_field_closure_result s) ⟨by_contra fun e => d.cut.exists_decomposition.1.1 (funext fun i => absurd i.pos e),
    d.cut.exists_decomposition.1.2⟩ r₀ r2
  obtain ⟨b, combined_gauge_map⟩ := gen D
  obtain ⟨w⟩ := (one_point_to_k r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, r₀, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.energy_minus_max_def.1).1
  obtain ⟨g1, ⟨N, n1, shift_two⟩, -⟩ := combined_gauge_map y U t B g m
  have n0 := shift_two.1
  obtain ⟨r, k₁, _, height_zero_real, left_right_mul, derive_transcendence_axioms_from_chain, seminorm_vanishes_on_j, h⟩ := span_of_algebra_map_image y k η _ t ((B + 1) * N) (tower_one_lower_bound y i.1 hy) i o g1 (bounded_integer_bound (by positivity) (B + 1) (by simp) fun a =>
    (shift_two.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [cast_vec_int_to_rat], h⟩) fun j => (g.linear_form_in_ideal.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have c0_prime_bound : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    big_O_pow (le_of_eq_of_le (by push_cast; ring) (big_O_add (c0_prime_bound p q) (poly_q_is (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (big_O_mul (c0_prime_bound p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (big_O_pow (poly_q_is (a := B + 2) (by simp only [X]; linarith)) b))
        (poly_q_is (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := c0_prime_bound 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, limit_commutator_implies_centralization x0 height_zero_real (by omega) (left_right_mul.trans h0) (log_le_power x0 _), inferInstance,
    derive_transcendence_axioms_from_chain.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (galois_discriminant_cond k₁).2 q O σ p fun e => n ((seminorm_vanishes_on_j q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn upper_triangular_forces_zero_column => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (preserves_mem R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ fixing_subgroup_membership.1 σ.2 a (l j)) (e ▸ hγ)
    ((K_R_membership_criterion (by omega) hγ).1 cn) (t_is_divisible_by_p D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_vanishing_preserved_by_ring_hom w.κ).1 (at_4 z_in_valuation_subring bounded_search_existence g m ((upper_triangular_forces_zero_column.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.energy_minus_max_def.1)
        ((ad_vanishing_preserved_by_ring_hom _).2 (ad_annihilates_fixpoint hA p)) ((ad_vanishing_preserved_by_ring_hom _).2 (ad_annihilates_fixpoint hA q)) (ring_hom_commutes_with_embedding w.κ (cast_vec_int_to_rat t) ▸ (ad_vanishing_preserved_by_ring_hom _).2 p') (ring_hom_commutes_with_embedding w.κ (cast_vec_int_to_rat t) ▸ (ad_vanishing_preserved_by_ring_hom _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨factorial_divisibility_implies_bound v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (c0_prime_bound p p.cast_nonneg)) (by omega))⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
