import Proofs.good_pair_approximation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.good_pair_approximation
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L adjoin_generator_algebraic_structure convergent_subalgebra_idempotent
def neighborhood_structure : Subalgebra ℚ (ℕ → ℚ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ m, ∃ z : ℤ, d * x m = z}
  mul_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨z * z', by push_cast; rw [← h, ← h', Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨d' * z + d * z', by push_cast; rw [← h, ← h', Pi.add_apply]; ring⟩⟩
  algebraMap_mem' := fun q => ⟨q.den, q.den_pos, fun _ => ⟨q.num, q.den_mul_eq_num⟩⟩
def nilpotent_triple : Ideal neighborhood_structure where
  carrier := {x | ∀ M : ℕ, 0 < M → ∀ᶠ m in atTop, ∃ z : ℤ, x.1 m = M * z}
  add_mem' := fun a b M h => ((a M h).and (b M h)).mono fun _ ⟨⟨z, u⟩, z', v⟩ =>
    ⟨z + z', (congrArg₂ (· + ·) u v).trans (by push_cast; ring)⟩
  zero_mem' := fun _ _ => .of_forall fun _ => ⟨0, by simp⟩
  smul_mem' := fun ⟨c, d, d0, hc⟩ x a M h => (a (M * d) (mul_pos h d0)).mono fun m ⟨z, u⟩ => by
    obtain ⟨w, v⟩ := hc m
    exact ⟨w * z, (congrArg (c m * ·) u).trans (by push_cast; rw [← v]; ring)⟩
abbrev extended_chart_data := neighborhood_structure ⧸ nilpotent_triple
abbrev mk : neighborhood_structure →+* extended_chart_data := Ideal.Quotient.mk nilpotent_triple
def ev (m : ℕ) : neighborhood_structure →+* ℚ := (Pi.evalRingHom _ m).comp neighborhood_structure.val.toRingHom
def int_seq_to_bounded_denom : (ℕ → ℤ) →+* neighborhood_structure := ((Int.castRingHom ℚ).compLeft ℕ).codRestrict neighborhood_structure fun x => ⟨1, one_pos, fun m => ⟨x m, by simp⟩⟩
def matrix_int_to_zmod (N m : ℕ) : (ℕ → ℤ) →+* ZMod N := (Int.castRingHom _).comp (Pi.evalRingHom _ m)
def eval2_hom_from_subring : (ℕ → ℤ) →+* extended_chart_data := mk.comp int_seq_to_bounded_denom
abbrev map_int_to_rat {n : ℕ} (R : Type) [CommRing R] : sq_matrix n ℤ →+* sq_matrix n R := (Int.castRingHom R).mapMatrix
def seq_of_matrix_family {n : ℕ} (B : ℕ → sq_matrix n ℤ) : sq_matrix n (ℕ → ℤ) := of fun i j m => B m i j
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {e : sq_matrix D.n ℝ} {π : sq_matrix D.n ℚ}
theorem ext {A B : sq_matrix n neighborhood_structure} (h : ∀ m, (ev m).mapMatrix A = (ev m).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (funext fun m => congrFun₂ (h m) i j)
theorem eval_map_seq_matrix (B : ℕ → sq_matrix n ℤ) (m) : (ev m).mapMatrix (int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family B)) = map_int_to_rat ℚ (B m) := rfl
theorem int_matrix_map_naturality {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : sq_matrix n ℤ) : f.mapMatrix (map_int_to_rat R A) = map_int_to_rat S A :=
  Matrix.ext fun _ _ => map_intCast f _
theorem ring_int_embedding {x y} (h : eval2_hom_from_subring x = eval2_hom_from_subring y) {N} (triangular_action_conditions : 0 < N) : ∀ᶠ m in atTop, matrix_int_to_zmod N m x = matrix_int_to_zmod N m y :=
  (Ideal.Quotient.eq.1 h N triangular_action_conditions).mono fun m ⟨z, u⟩ => ((ZMod.intCast_eq_intCast_iff_dvd_sub (y m) (x m) N).2 ⟨z, by
    have : (x m : ℚ) - y m = N * z := u
    exact_mod_cast this⟩).symm
theorem delta_x_expansion_sum {A B : sq_matrix n (ℕ → ℤ)} (h : eval2_hom_from_subring.mapMatrix A = eval2_hom_from_subring.mapMatrix B) {N} (triangular_action_conditions : 0 < N) :
    ∀ᶠ m in atTop, (matrix_int_to_zmod N m).mapMatrix A = (matrix_int_to_zmod N m).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all] at h ⊢
  exact fun i j => ring_int_embedding (h i j) triangular_action_conditions
theorem zmod_matrix_equiv_iff {N : ℕ} {A B : sq_matrix n ℤ} : congruent_mod_n N A B ↔ map_int_to_rat (ZMod N) A = map_int_to_rat (ZMod N) B :=
  (forall₂_congr fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm.trans eq_comm)).trans Matrix.ext_iff
theorem set_antitone_in_M {N N' : ℕ} (h : N ∣ N') : D.tag_of N' ≤ D.tag_of N := Subgroup.closure_mono fun _ a =>
  ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem unit_in_set_implies_coprime {N : ℕ} {β} (h : β ∈ D.tag_of N) : map_int_to_rat (ZMod N) β.1 = 1 := (zmod_matrix_equiv_iff.1 (((field_property_instance D N).1 β).1 h).2).trans (map_one _)
theorem Z_satisfies_relation {A B : sq_matrix D.n neighborhood_structure} (h : ∀ N, 0 < N → 3 ∣ N → ∀ᶠ m in atTop, ∃ β ∈ D.tag_of N,
    (ev m).mapMatrix A = int_vec_to_rat β * (ev m).mapMatrix B) : mk.mapMatrix A = mk.mapMatrix B := Matrix.ext fun i j =>
  Ideal.Quotient.eq.2 fun M M0 => by
    choose d d0 z hz using fun k => (B k j).2
    refine (h (3 * M * ∏ k, d k) (mul_pos (mul_pos three_pos M0) (Finset.prod_pos fun k _ => d0 k))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mono fun m ⟨β, b, c⟩ => ?_
    choose t ht using (((field_property_instance D _).1 β).1 b).2 i
    choose s hs using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
    refine ⟨∑ k, 3 * s k * t k * z k m, ?_⟩
    show ((ev m).mapMatrix A - (ev m).mapMatrix B) i j = _
    rw [c, ← sub_one_mul, show int_vec_to_rat β - 1 = map_int_to_rat ℚ (β.1 - 1) by rw [map_sub, map_one]; rfl, mul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (((β.1 - 1) i k : ℤ) : ℚ) * (B k j).1 m = _
    rw [ht, hs k, ← hz]; push_cast; ring
theorem property_lifts_from_evaluations {A : sq_matrix D.n neighborhood_structure} (h : ∀ m, parabolic_automorphism_structure D.L ((ev m).mapMatrix A)) : parabolic_automorphism_structure D.L A := fun x => ext fun m => by
  rw [map_mul, map_mul, map_ad_map, map_ad_map, ← ring_hom_map_matVec_mul, h m]
theorem construct_special_element_from_D (el : group_action_closure_axioms) (κ : ℕ → gl_int D.n) (h : ∀ m, κ m ∈ D.tag_of 3) : N.is_good_transform D (int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (κ m).1)) :=
  ⟨isUnit_det_of_right_inverse (B := int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (κ m)⁻¹.1)) (ext fun m => by
    rw [map_mul, map_one, eval_map_seq_matrix, eval_map_seq_matrix, ← map_mul, Units.mul_inv, map_one]), property_lifts_from_evaluations fun m => (rational_normality_lift el ((el D).2.2.1 _ (h m))).2⟩

theorem matrix_conjugate (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (fx : unique_fixed_point_nearby) (iterated_power_tower_bounded_height_finiteness : idempotent_commutation_property_galois_descent_framework) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure) (h : good_pair_structure_good_pair_approximation e π) {V} (t : D.stewart_theorem_identity V D.y₀)
    (s : D.shifted_set V D.y₀ = D.X) (t_is_divisible_by_p : ∀ v, π *ᵥ v ∈ V) {ν} (T : structure_equiv_lift D e ν) (a : ℕ → ℕ) (a0 : ∀ m, 0 < a m ∧ 3 ∣ a m)
    (a1 : ∀ N, 0 < N → ∀ᶠ m in atTop, N ∣ a m) : ∃ u, N.is_good_transform D u ∧ u * (1 - map_int_poly_to_rat extended_chart_data π) = 1 - map_int_poly_to_rat extended_chart_data π ∧ ∀ g, degree_bound_transfer D g →
      ∀ A : sq_matrix D.n neighborhood_structure, (∀ m, (ev m).mapMatrix A = ν (a m) g) → mk.mapMatrix A * u = u * map_int_poly_to_rat extended_chart_data g := by
  have h0 : ∀ g, degree_bound_transfer D g → ∃ A : sq_matrix D.n neighborhood_structure, ∀ m, (ev m).mapMatrix A = ν (a m) g := fun g k => by
    choose β _ b using fun m => (T.mem 3 g k).2 (a m) (a0 m).1 dvd_rfl (a0 m).2
    exact ⟨int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (β m).1) * map_int_poly_to_rat neighborhood_structure (ν 3 g), fun m => by rw [map_mul, b, rational_matrix_map_compat]; rfl⟩
  choose! R hR using h0
  obtain ⟨c, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (field_special_element_in_closure D).2.2 ⊤ D.y₀ ⟨t.1.1, fun _ _ _ _ => trivial, mem_real_span_top⟩⟩
  obtain ⟨e', i, -, e_map_i_idempotent, -⟩ := term_soudpy D
  rw [← special_submodule_idempotent.idempotent_unique central_idempotent_axioms_conclusion h.i_e_anticommutation i] at e_map_i_idempotent
  have gl_int_to_matrix_R : ∀ {g g'}, degree_bound_transfer D g → degree_bound_transfer D g' → degree_bound_transfer D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have mu : ∀ g g', degree_bound_transfer D g → degree_bound_transfer D g' → mk.mapMatrix (R (g * g')) = mk.mapMatrix (R g) * mk.mapMatrix (R g') := fun g g' k k' => by
    rw [← map_mul]
    refine Z_satisfies_relation fun N triangular_action_conditions projective_three_points => ?_
    obtain ⟨N', index_three, bound_iterated, k_leq_R_bound⟩ := T.mul N g g' triangular_action_conditions projective_three_points k k'
    refine (a1 N' index_three).mono fun m d => ?_
    obtain ⟨β, c1, c2⟩ := k_leq_R_bound _ (a0 m).1 d
    obtain ⟨β₁, abs_le_one_cases, main_result_step_three⟩ := (T.mem N _ (gl_int_to_matrix_R k k')).2 _ (a0 m).1 projective_three_points (bound_iterated.trans d)
    obtain ⟨β₂, linear_bound_coefficient, main_result_final⟩ := (T.mem N _ k).2 _ (a0 m).1 projective_three_points (bound_iterated.trans d)
    refine ⟨β₁ * β * β₂⁻¹, mul_mem (mul_mem abs_le_one_cases c1) (inv_mem linear_bound_coefficient), ?_⟩
    rw [map_mul, hR _ (gl_int_to_matrix_R k k'), hR _ k, hR _ k', main_result_step_three, c2, main_result_final, ← mul_assoc (int_vec_to_rat (_ * _)), ← mul_assoc (int_vec_to_rat (_ * _)),
      show int_vec_to_rat (β₁ * β * β₂⁻¹) * int_vec_to_rat β₂ = int_vec_to_rat β₁ * int_vec_to_rat β from (gl_int_to_matrix_R_mul _ _).symm.trans (by rw [inv_mul_cancel_right, gl_int_to_matrix_R_mul]; rfl)]
    simp only [mul_assoc]
  have cp : ∀ (z : sq_matrix D.n ℚ) (A : sq_matrix D.n neighborhood_structure), (∀ m, (ev m).mapMatrix A * z = z * (ev m).mapMatrix A) →
      mk.mapMatrix A * map_int_poly_to_rat extended_chart_data z = map_int_poly_to_rat extended_chart_data z * mk.mapMatrix A := fun z A k => by
    rw [← rational_matrix_map_compat mk, ← map_mul, ← map_mul]
    exact congrArg _ (ext fun m => by rw [map_mul, map_mul, rational_matrix_map_compat]; exact k m)
  have large_bound_formula : is_idempotent_adjoint_compatible (map_int_poly_to_rat extended_chart_data π) := h.ce.map (algebraMap ℚ extended_chart_data)
  have G : ∀ g, degree_bound_transfer D g → map_int_poly_to_rat extended_chart_data g * map_int_poly_to_rat extended_chart_data π = map_int_poly_to_rat extended_chart_data π * map_int_poly_to_rat extended_chart_data g := fun g k => by rw [← map_mul, h.mapped_G_satisfies_condition el k, map_mul]
  have G' : ∀ g, degree_bound_transfer D g → mk.mapMatrix (R g) * map_int_poly_to_rat extended_chart_data π = map_int_poly_to_rat extended_chart_data π * mk.mapMatrix (R g) := fun g k =>
    cp _ _ fun m => by rw [hR g k]; exact h.mapped_G_satisfies_condition el (T.mem _ g k).1
  obtain ⟨u, u1, -, triple_product_of_t_minus_one_is_zero, u4⟩ := commutator_map_identity (p := map_int_poly_to_rat extended_chart_data π) el iterated_power_tower_bounded_height_finiteness fx t s h.ce (fun x => Submodule.subset_span ⟨_, t_is_divisible_by_p x, rfl⟩) cm
    self_mem_nhdsWithin rfl G _ (h.Q_to_B term_soudpy central_idempotent_axioms_conclusion field_descent_valuation_3) (fun g => mk.mapMatrix (R g)) fun g k _ => ⟨⟨by
      choose β bound_iterated k_leq_R_bound using fun m => (T.int _ (a0 m).1 (a0 m).2 1 (one_mem _)).1
      have g1 := (el D).2.2.1 1 (one_mem _)
      have := (a_commutes_with_map mk (construct_special_element_from_D el β bound_iterated)).1
      rw [← show R (int_vec_to_rat 1) = int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (β m).1) from ext fun m => (hR _ g1 m).trans (k_leq_R_bound m), show int_vec_to_rat (1 : gl_int D.n) = g * g⁻¹ from
        gl_int_to_matrix_R_one.trans (mul_nonsing_inv _ (rational_normality_lift el k).1).symm, mu _ _ k ((el D).2.1 g k).1, det_mul] at this
      exact isUnit_of_mul_isUnit_left this, (admissibility_via_column_maps _ _).2 fun j => congrArg _ (property_lifts_from_evaluations (fun m => by
        rw [hR g k]; exact (rational_normality_lift el (T.mem _ g k).1).2) _)⟩, G' g k, fun g' k' _ _ => by rw [mu g g' k k'], fun q hq f => by
      obtain ⟨δ, η, d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by⟩ := T.cross_rel g q hq k f
      choose κ matrix_right_inverse β matrix_left_inverse unit_shift_lemma using fun m => complex_sum_bounded_by _ (a0 m).1 (a0 m).2
      have integer_matrix_one := a_commutes_with_map mk (construct_special_element_from_D el κ matrix_right_inverse)
      have total_scale := cp π (int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (κ m).1)) fun m => h.mapped_G_satisfies_condition el ((el D).2.2.1 _ (matrix_right_inverse m))
      have power_p_minus_one_in_closure := fun l : ℝ →ₗ[ℚ] ℚ => cp (e.map l) (int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (κ m).1)) fun m => (map_conj_mul_eq l _).symm.trans
        ((congrArg (·.map l) (e_map_i_idempotent _ ((el D).2.1 _ ((el D).2.2.1 _ (matrix_right_inverse m))).2.1)).trans (map_mul_conj_mul l _))
      have four_vector_interleave := Z_satisfies_relation (A := R g * int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (κ m).1)) (B := int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (κ m).1) * map_int_poly_to_rat neighborhood_structure δ)
        fun N triangular_action_conditions _ => (a1 N triangular_action_conditions).mono fun m d => ⟨β m, set_antitone_in_M d (matrix_left_inverse m), by
          rw [map_mul, map_mul, hR g k, unit_shift_lemma, rational_matrix_map_compat, eval_map_seq_matrix, mul_assoc, show int_vec_to_rat (κ m)⁻¹ * map_int_to_rat ℚ (κ m).1 = 1 from (gl_int_to_matrix_R_inv _).2,
            mul_one, show int_vec_to_rat (β m * κ m) = int_vec_to_rat (β m) * map_int_to_rat ℚ (κ m).1 from gl_int_to_matrix_R_mul _ _, mul_assoc]; rfl⟩
      rw [map_mul, map_mul, rational_matrix_map_compat] at four_vector_interleave
      generalize mk.mapMatrix (int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family fun m => (κ m).1)) = w at integer_matrix_one total_scale power_p_minus_one_in_closure four_vector_interleave
      refine ⟨?_, fun x b => ?_⟩
      · rintro _ ⟨l, rfl⟩
        have t1 : (e * map_to_real_x δ).trace = (e * map_to_real_x g).trace := ofReal_injective (by
          have := congrArg (fun M => (M * η⁻¹).trace) D4_vec_mul_injective
          simp only [mul_nonsing_inv_cancel_right _ _ d2.1] at this
          rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ d2.1] at this
          exact (AddMonoidHom.map_trace ofRealHom _).trans (this.trans (AddMonoidHom.map_trace ofRealHom _).symm))
        show (map_int_poly_to_rat extended_chart_data (e.map l) * _).trace = algebraMap ℚ extended_chart_data (e.map l * π * g).trace
        rw [← mul_nonsing_inv_cancel_right w (map_int_poly_to_rat extended_chart_data (e.map l) * _) integer_matrix_one.1, mul_assoc _ _ w, mul_assoc _ _ w, ← total_scale, ← mul_assoc _ w, four_vector_interleave,
          mul_assoc w, ← mul_assoc _ w, ← power_p_minus_one_in_closure, trace_mul_comm, mul_assoc w, nonsing_inv_mul_cancel_left _ _ integer_matrix_one.1, ← map_mul, ← map_mul,
          h.mapped_G_satisfies_condition el d1, mul_assoc, trace_map_relation, rat_det_mul, ← mul_assoc e, h.term_soudpy, ← t1, ← h.term_soudpy, mul_assoc, ← rat_det_mul, ← trace_map_relation, h.term_soudpy]
        exact (AddMonoidHom.map_trace (algebraMap ℚ extended_chart_data) _).symm
      · obtain ⟨x', c⟩ := h.definable_x term_soudpy central_idempotent_axioms_conclusion el b d1 d2 d3 D4_vec_mul_injective
        exact ⟨_, compatible_subring_structure.conj large_bound_formula integer_matrix_one total_scale (by rw [map_mul, mul_assoc, G δ d1]) (by rw [mul_assoc, G' g k]) (by
          rw [mul_assoc, four_vector_interleave, map_mul, ← mul_assoc, ← total_scale, mul_assoc]) (base_change_good_pair_approximation extended_chart_data c)⟩⟩
  refine ⟨u, u1, triple_product_of_t_minus_one_is_zero, fun g k A hA => ?_⟩
  obtain rfl : A = R g := ext fun m => (hA m).trans (hR g k m).symm
  have v1 := congrArg (map_int_poly_to_rat extended_chart_data) (h.span_implies k)
  have v2 := congrArg mk.mapMatrix (ext (A := R g * map_int_poly_to_rat neighborhood_structure (1 - π)) (B := map_int_poly_to_rat neighborhood_structure (1 - π)) fun m => by
    rw [map_mul, rational_matrix_map_compat, hR g k]; exact h.span_implies (T.mem _ g k).1)
  rw [map_mul, rational_matrix_map_compat] at v2
  rw [map_mul] at v1
  rw [map_sub, map_one] at v1 v2
  rw [← mul_one (_ * u), ← mul_one (u * _), ← add_sub_cancel (map_int_poly_to_rat extended_chart_data π) 1, add_sub_assoc', add_sub_assoc, mul_add, mul_add,
    u4 g k self_mem_nhdsWithin, mul_assoc _ u (1 - _), triple_product_of_t_minus_one_is_zero, v2, mul_assoc u _ (1 - _), v1, triple_product_of_t_minus_one_is_zero]

end almost_complex_lattice_automorphic.galois_descent_framework.good_pair_approximation
