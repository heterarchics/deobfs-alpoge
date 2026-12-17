import Proofs.derivation_flatness
import Proofs.polynomial_growth_valuation_injectivity
import Proofs.projection_intertwining
import Proofs.rational_span_characterization
import Proofs.polynomial_growth_closure_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.coeff_map_ideal_image
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (eval_ring_hom_transcendence_valuation_bounds_3)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 (rho_structure)
variable {n l : ℕ} {O : ValuationSubring ℂ} {A B : sq_matrix n ℂ} {D : data_bundle_almost_complex_lattice_automorphic}

theorem eval2_scaling_by_power {κ : Type} {j : ℕ} {p : Polynomial (MvPolynomial κ ℤ)} (h : homogeneous_scaling_property j p) {t t' : κ → ℂ} {s : ℂ} (e : ∀ i, t' i = s * t i)
    (y : ℂ) : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 t') (s ^ j * y) = s ^ (j * p.natDegree) * p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 t) y := by
  obtain rfl : t' = s • t := _root_.funext e
  have ev : ∀ (t : κ → ℂ) f, eval_ring_hom_transcendence_valuation_bounds_3 t f = eval t (MvPolynomial.map (Int.castRingHom ℂ) f) := fun t f => (eval_map _ _ _).symm
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [ev, ev, matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.homogeneous_poly_scaling_analytic_independent_extension ((h i).map _), l, Nat.add_sub_cancel_left]
  ring
theorem weight_div_mul_left (a : ∀ i j, A i j ∈ O) (b : ∀ i j, O.valuation (B i j) < 1) :
    (∀ i j, O.valuation ((A * B) i j) < 1) ∧ ∀ i j, O.valuation ((B * A) i j) < 1 := by
  have k := fun i j i' j' => (map_mul O.valuation _ _).trans_lt (almost_complex_lattice_automorphic.N.value_group_mul_lt_one ((O.valuation_le_one_iff _).2 (a i j)) (b i' j'))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine O.valuation.map_sum_lt one_ne_zero fun r _ => ?_
  exacts [k i r r j, mul_comm (A r j) _ ▸ k r j i r]
theorem normed_field_ideal_divisibility (lp : l.Prime) (h : O.valuation (l : ℂ) < 1) (a : ℤ) : O.valuation (a : ℂ) < 1 ↔ (l : ℤ) ∣ a := by
  refine ⟨fun e => by_contra fun d => e.ne ?_, fun ⟨b, e⟩ => ?_⟩
  · have := matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_nat_eq_one_when_coprime O h lp (mt Int.natCast_dvd.2 d)
    obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using this
  · rw [e, Int.cast_mul, mul_comm, map_mul, Int.cast_natCast]
    exact almost_complex_lattice_automorphic.N.value_group_mul_lt_one ((O.valuation_le_one_iff _).2 (intCast_mem O b)) h
theorem conjugation_formula_for (cn : image_density_property) {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) (y : vec_2 D.n ℝ) : D.filter_add_step (multiplicative_action_instance γ y) = integer_cast_bound_at_level D γ * D.filter_add_step y * integer_cast_bound_at_level D γ⁻¹ := by
  have e : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = integer_cast_bound_at_level D γ := Matrix.ext fun _ _ => ofReal_intCast _
  have a : integer_cast_bound_at_level D γ * D.embed_right_real y = D.embed_right_real (multiplicative_action_instance γ y) * integer_cast_bound_at_level D γ := by
    have := (transfer_structure_congruence.Ab.map_ofReal_preserves_property ((cn D).2.2.1 γ h).1).2 (unit_conjugate y)
    rw [← e, data_bundle_almost_complex_lattice_automorphic.embed_right_real, this]
    exact congrArg (fun x => ad D.L ℂ x * _) (_root_.funext fun i => (RingHom.map_mulVec ofRealHom _ y i).symm)
  have b : integer_cast_bound_at_level D γ * D.filter_add_step y = D.filter_add_step (multiplicative_action_instance γ y) * integer_cast_bound_at_level D γ := by
    simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, ← mul_assoc, a]
    rw [mul_assoc _ (integer_cast_bound_at_level D γ), a, mul_assoc]
  rw [b, mul_assoc, show integer_cast_bound_at_level D γ * integer_cast_bound_at_level D γ⁻¹ = 1 from (L.gl_int_to_matrix_R_inv γ).1, mul_one]
theorem sigma_w_bound {γ : gl_int D.n} {g : sq_matrix D.n ℚ} {w s : sq_matrix D.n ℤ} {P : sq_matrix D.n ℂ} (u : IsUnit g.det) (e : g * int_vec_to_rat γ⁻¹ * box_theta_transform w = box_theta_transform s * (g * int_vec_to_rat γ⁻¹))
    (h : ∀ i j, O.valuation ((le_pow_base_bound g * P : sq_matrix D.n ℂ) i j) < 1 ∧ ((1 - P) * le_pow_base_bound g⁻¹ : sq_matrix D.n ℂ) i j ∈ O) (i j) :
    O.valuation (((1 - integer_cast_bound_at_level D γ * P * integer_cast_bound_at_level D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (integer_cast_bound_at_level D γ * P * integer_cast_bound_at_level D γ⁻¹) : sq_matrix D.n ℂ) i j) < 1 := by
  have z : ∀ a : sq_matrix D.n ℤ, (Rat.castHom ℂ).mapMatrix (box_theta_transform a) = a.map Int.cast := fun a => Matrix.ext fun _ _ => Rat.cast_intCast _
  have e' : le_pow_base_bound g * integer_cast_bound_at_level D γ⁻¹ * w.map Int.cast = s.map Int.cast * (le_pow_base_bound g * integer_cast_bound_at_level D γ⁻¹) := by
    have := congrArg (Rat.castHom ℂ).mapMatrix e
    rwa [map_mul, map_mul, map_mul, map_mul, z, z, show int_vec_to_rat γ⁻¹ = box_theta_transform (γ⁻¹).1 from rfl, z] at this
  have g1 : le_pow_base_bound g⁻¹ * le_pow_base_bound g = 1 := (map_mul (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [nonsing_inv_mul g u, map_one])
  have g2 : integer_cast_bound_at_level D γ * integer_cast_bound_at_level D γ⁻¹ = 1 := (L.gl_int_to_matrix_R_inv γ).1
  have eta2_over_eta3_cubed : integer_cast_bound_at_level D γ⁻¹ * integer_cast_bound_at_level D γ = 1 := (L.gl_int_to_matrix_R_inv γ).2
  have : (1 - integer_cast_bound_at_level D γ * P * integer_cast_bound_at_level D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (integer_cast_bound_at_level D γ * P * integer_cast_bound_at_level D γ⁻¹) =
      integer_cast_bound_at_level D γ * ((1 - P) * le_pow_base_bound g⁻¹ * (s.map Int.cast * (le_pow_base_bound g * P * integer_cast_bound_at_level D γ⁻¹))) := by
    have k : integer_cast_bound_at_level D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * integer_cast_bound_at_level D γ = le_pow_base_bound g⁻¹ * s.map Int.cast * le_pow_base_bound g := by
      rw [← one_mul (integer_cast_bound_at_level D γ⁻¹), ← g1, mul_assoc (le_pow_base_bound g⁻¹), mul_assoc (le_pow_base_bound g⁻¹), e', mul_assoc, mul_assoc, mul_assoc, eta2_over_eta3_cubed, mul_one, mul_assoc]
    calc _ = integer_cast_bound_at_level D γ * (1 - P) * (integer_cast_bound_at_level D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * integer_cast_bound_at_level D γ) * (P * integer_cast_bound_at_level D γ⁻¹) := by
          nth_rewrite 1 [← g2]; noncomm_ring
      _ = _ := by rw [k]; simp only [mul_assoc]
  rw [this]
  exact (weight_div_mul_left (fun _ _ => intCast_mem O _) (weight_div_mul_left (fun i j => (h i j).2) (weight_div_mul_left (fun _ _ => intCast_mem O _)
    (weight_div_mul_left (fun _ _ => intCast_mem O _) fun i j => (h i j).1).2).1).1).1 i j

theorem finSuccEquiv_degree_bounded : group_generation_from_axioms := by
  intro lv field_special_element_in_closure chart_data_nonempty cn m0 pc hk core trace_divisibility_bound cos fixed_point_transfer scaled_ker_projection eqv_scaling main_result_diagonalization_polynomial_relations sep property_R_monotone S D
  generalize S.C D = C
  obtain ⟨c, -⟩ := chart_data_nonempty D
  obtain ⟨k, w⟩ := (base_three_property_automorphism_valuation_transfer C).full
  obtain ⟨ζ, z, G⟩ := eqv_scaling D C c k w
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (field_special_element_in_closure D).2.2 ⊤ D.y₀ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, L.mem_real_span_top⟩⟩
  obtain ⟨al, trace_divisibility_bound⟩ := trace_divisibility_bound D y cm
  obtain ⟨N₀, Δ, triangular_action_conditions, core⟩ := core D y cm.1 al
  obtain ⟨c1, trace_divisibility_bound⟩ := trace_divisibility_bound N₀ triangular_action_conditions
  obtain ⟨c0, property_R_monotone⟩ := property_R_monotone D C c k w ζ z y G cm
  have x1 := polynomial_growth_power c1 matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth
  obtain ⟨c2, h2⟩ := (x1.add (polynomial_growth_power (D.n ^ 2) ((matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2.rho_structure.const 3).mul (polynomial_growth_power 3 x1)))).add (polynomial_growth_power c0 (x1.add (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2.rho_structure.const 2)))
  refine ⟨ζ, Fintype.card (separating_model_data C c), G.1, c2, fun Z N flattening_exists n0 h_norm_eq_3 => ?_⟩
  obtain ⟨l, q, O, lp, representable_by_polynomial, lam_eq, lq, q0, h_poly_bound_5, smul_linear_map, infinite_place_nat_eq_id, fl⟩ := trace_divisibility_bound Z N flattening_exists n0 h_norm_eq_3
  obtain ⟨r, p, height_zero_real, p1, p2, two_pow_le_ack_three⟩ := property_R_monotone q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  replace h2 := h2 Z flattening_exists
  dsimp only at h2
  have bound_iterated : (3 * q ^ 3) ^ D.n ^ 2 ≤ (3 * (Z ^ c1) ^ 3) ^ D.n ^ 2 := by gcongr
  have k_leq_R_bound : (q + 2) ^ c0 ≤ (Z ^ c1 + 2) ^ c0 := by gcongr
  have card_le_two_pow_T := Nat.le_of_dvd q0 lq
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have list_to_fin_function : ∀ γ ∈ D.tag_of 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (multiplicative_action_instance γ x) i = D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have local_transfer : ∀ α, D.matroid_isomorphism D α → ∀ γ ∈ D.tag_of 3, ∀ a, ∀ x ∈ D.X, r * (z * sign_form C c k α a (multiplicative_action_instance γ x)) =
      (D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k) ^ j * (r * (z * sign_form C c k (α * int_vec_to_rat γ) a x)) := fun α i γ g a x b => by
    have := (vector_x cn (aut γ g) b).1
    rw [((main_result_diagonalization_polynomial_relations D C c k w α i a).2 γ g x b).2, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (sq_matrix D.n ℚ), ∀ α, α ∈ 𝒜 ↔ diophantine_approx_class D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (r * (z * sign_form C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_closed_mul : ∀ α ∈ 𝒜, ∀ γ ∈ D.tag_of 3, α * int_vec_to_rat γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (group_action_preserves_subset (aut γ g) b)
    rw [local_transfer α ((h𝒜 α).1 h).1.1.1 γ g a x b, eval2_scaling_by_power p2 (list_to_fin_function γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (vector_x cn (aut γ g) b).1))⟩
  refine ⟨l, lp, representable_by_polynomial, by omega, lam_eq, scaled_ker_projection D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * sign_form C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, by omega⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (symplectic_family_condition D).smul_mem ((symplectic_family_condition D).smul_mem
      (main_result_diagonalization_polynomial_relations D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_closed_mul α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, countability_and_automorphisms.bound_monotonicity_diophantine_approximation_valuation_3 p1 (by omega), fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((main_result_diagonalization_polynomial_relations D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [local_transfer α ((h𝒜 α).1 h).1.1.1 γ g _ x b, list_to_fin_function γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (ring_equiv_fixes_zeta3 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, span_of_algebra_map_image, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, refl_conjugation_membership, inv_apply_2⟩, -, -, bounded_of_succ⟩ := m0 D (transfer_structure_congruence.transfer_from_class C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨fixed_point_transfer D C σ _ _ u _ _ v α β q mk mk' span_of_algebra_map_image i d, fun a t b => ?_⟩, ⟨_, _, v, mk', span_of_algebra_map_image⟩, fun i a => ?_⟩
    · have block_matrix_type := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (transfer_structure_congruence.transfer_from_class C).tot (3 * M) _ _ _ u' block_matrix_type (dvd_mul_right _ _) refl_conjugation_membership t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((bounded_of_succ _ _ _ block_matrix_type (dvd_mul_right _ _) ((inv_apply_2 _ block_matrix_type _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 t')) = eval_ring_hom_transcendence_valuation_bounds_3 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (ring_hom_commutes_aeval_valuation_injectivity_ring_hom σ.toRingHom _)] at this
      rw [s2, mul_left_comm, eval2_scaling_by_power p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, eval2_scaling_by_power p2 (t := C.θ 3 x) (t' := matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [height_zero_real.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := normed_field_ideal_divisibility lp smul_linear_map
  have scalar_mul_preserves_valuation := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v infinite_place_nat_eq_id (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) scalar_mul_preserves_valuation)) (fun a i j => (lt _).2 (scalar_mul_preserves_valuation.trans (b a i j)))
    (fun a h i => (lt _).2 (scalar_mul_preserves_valuation.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_closed_mul g ((h𝒜 g).2 ⟨g1, two_pow_le_ack_three g g1 g2⟩) _ (inv_mem δ.2))
  have twist_unit : ∀ γ, (integer_cast_bound_at_level D γ).map σ = integer_cast_bound_at_level D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [conjugation_formula_for cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, twist_unit, twist_unit]
  exact sigma_w_bound ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs eta2_over_eta3_cubed i j

end almost_complex_lattice_automorphic.transcendence_flatness_framework.coeff_map_ideal_image
