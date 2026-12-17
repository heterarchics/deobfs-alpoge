import Proofs.trace_form_integral_basis
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.good_pair_approximation.approximation_property
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L adjoin_generator_algebraic_structure convergent_subalgebra_idempotent
def approximation_property_approximation_property_3 (D : data_bundle_almost_complex_lattice_automorphic) (e : sq_matrix D.n ℝ) (N₀ : ℕ) : Prop := ∀ M ν, 0 < M → 3 ∣ M → structure_equiv_lift D e ν →
  (∀ γ ∈ D.tag_of 3, ∃ β ∈ D.tag_of (N₀ * M), ν (N₀ * M) (int_vec_to_rat γ) = int_vec_to_rat (β * γ)) → ∃ u : ℕ → sq_matrix D.n ℤ, congruent_mod_n M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, congruent_mod_n N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : sq_matrix D.n ℤ, congruent_mod_n N (v * u N) 1) ∧
      ∀ γ ∈ D.tag_of 3, ∀ β : gl_int D.n, 3 ∣ N → ν N (int_vec_to_rat γ) = int_vec_to_rat β → congruent_mod_n N (u N * γ.1) (β.1 * u N)
theorem approximation_property_holds_approximation_property_3 (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (fx : unique_fixed_point_nearby) (iterated_power_tower_bounded_height_finiteness : idempotent_commutation_property_galois_descent_framework) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure) {D : data_bundle_almost_complex_lattice_automorphic} {e : sq_matrix D.n ℝ} {π : sq_matrix D.n ℚ}
    {V} (t : D.stewart_theorem_identity V D.y₀) (s : D.shifted_set V D.y₀ = D.X) (h : good_pair_structure_good_pair_approximation e π) (t_is_divisible_by_p : ∀ v, π *ᵥ v ∈ V) {n : Fin D.n → ℕ} {c : ∀ i, Fin (n i) → ℚ}
    {g : ∀ i, Fin (n i) → sq_matrix D.n ℚ} {γ : ∀ i, Fin (n i) → gl_int D.n} (hg : ∀ i, ∑ j, c i j • g i j = ad D.L ℚ (π *ᵥ Pi.single i 1))
    (h_gamma_lt : ∀ i j, γ i j ∈ D.tag_of 3) (h_intro_104 : ∀ i j, int_vec_to_rat (γ i j) - 1 = g i j) {N₀ : ℕ} (triangular_action_conditions : 0 < N₀) {C : ∀ i, Fin (n i) → sq_matrix D.n ℤ}
    (hC : ∀ i j, map_int_to_rat ℚ (C i j) = (N₀ * c i j) • (transpose_relation D.L ℚ)⁻¹) : approximation_property_approximation_property_3 D e N₀ := by
  intro M ν M0 block_matrix_type T H
  have spec_condition_a := mul_pos triangular_action_conditions M0
  have irreducible_triple_structure : 3 ∣ N₀ * M := dvd_mul_of_dvd_right block_matrix_type _
  have gi : ∀ {A B : sq_matrix D.n ℤ}, map_int_to_rat ℚ A = map_int_to_rat ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N triangular_action_conditions projective_three_points γ m => (T.int N triangular_action_conditions projective_three_points γ m).1
  have germ_valuation_axioms : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.tag_of 3, ∀ β : gl_int D.n, ν N (int_vec_to_rat γ) = int_vec_to_rat β → congruent_mod_n N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [zmod_matrix_equiv_iff, gi (d2.trans (map_mul (map_int_to_rat ℚ) _ _).symm), map_mul, unit_in_set_implies_coprime d1, one_mul]
  have etale_lifting : ∀ N, 0 < N → ∀ γ ∈ D.tag_of 3, ∃ t : sq_matrix D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := H γ m
    have := zmod_matrix_equiv_iff.1 (germ_valuation_axioms _ _ (mul_pos spec_condition_a a) irreducible_triple_structure (dvd_mul_right _ N) γ m _ k_leq_R_bound)
    rw [Units.val_mul, map_mul, unit_in_set_implies_coprime bound_iterated, one_mul, ← zmod_matrix_equiv_iff] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using etale_lifting
  obtain ⟨u, hu⟩ : ∃ u : ℕ → sq_matrix D.n ℤ, ∀ N, u N = 1 + M • int_lattice_subgroup C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [zmod_matrix_equiv_iff, hu, hu, map_add, map_add, map_nsmul, map_nsmul, trace_form_commutes_with_ring_map, trace_form_commutes_with_ring_map]
    congr 3
    funext i j
    refine (zmod_matrix_equiv_iff.1 fun k l => ?_).symm
    have := germ_valuation_axioms _ _ (mul_pos spec_condition_a a) (irreducible_triple_structure.mul_right N) (mul_dvd_mul_left _ d) _ (h_gamma_lt i j) _
      (hB _ (mul_pos spec_condition_a a') (irreducible_triple_structure.mul_right N) _ (h_gamma_lt i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (h_gamma_lt i j), hτ N' a _ (h_gamma_lt i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 spec_condition_a.ne') this
  have f_i_nonzero : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := matrix_conjugate term_soudpy central_idempotent_axioms_conclusion el fx iterated_power_tower_bounded_height_finiteness field_descent_valuation_3 field_special_element_in_closure h t s t_is_divisible_by_p T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos spec_condition_a m.factorial_pos, irreducible_triple_structure.mul_right _⟩) fun N a => (f_i_nonzero N a).mono fun m d => d.mul_left _
  have W_Ex_zero_if_EE_eigen : ∀ γ ∈ D.tag_of 3, eval2_hom_from_subring.mapMatrix (seq_of_matrix_family fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * map_int_to_rat extended_chart_data γ.1 := fun γ m =>
    (W_cubed_zero _ ((el D).2.2.1 γ m) (int_seq_to_bounded_denom.mapMatrix (seq_of_matrix_family _)) fun k => (hB _ (mul_pos spec_condition_a k.factorial_pos) (irreducible_triple_structure.mul_right _) γ m).symm).trans
      (congrArg _ (int_matrix_map_naturality (algebraMap ℚ extended_chart_data) _))
  have sq : ∀ {A A' : sq_matrix D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : eval2_hom_from_subring.mapMatrix (seq_of_matrix_family fun m => u m.factorial) = w := by
    rw [show (seq_of_matrix_family fun m => u m.factorial) = 1 + M • int_lattice_subgroup C fun i j => seq_of_matrix_family fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, trace_form_commutes_with_ring_map]; exact hu _, map_add, map_one, map_nsmul, trace_form_commutes_with_ring_map,
      scaled_trace_form_equals_vector C triangular_action_conditions hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (map_int_poly_to_rat extended_chart_data) (hg i)
    rw [matrix_map_commutes_with_ad, ← ring_hom_map_matVec_mul, pi_single_map_eq_comp, map_sum] at e1
    have e2 : (w - 1) * map_int_poly_to_rat extended_chart_data π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at w_of_WEx_identity
      rw [sub_mul, one_mul, w_of_WEx_identity]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie]
    refine (norm_is_unit w_of_EE_identity).mul_right_cancel ?_
    rw [sub_mul, ← w_of_EE_identity.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (seq_of_matrix_family fun m => τ m.factorial (γ i j)) = (seq_of_matrix_family fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      map_int_to_rat _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, int_matrix_map_naturality]; exact (hτ _ m.factorial_pos _ (h_gamma_lt i j)).symm,
      map_sub, int_matrix_map_naturality, map_smul, ← h_intro_104, map_sub, map_one, show map_int_poly_to_rat extended_chart_data (int_vec_to_rat (γ i j)) = _ from int_matrix_map_naturality (algebraMap ℚ extended_chart_data) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, W_Ex_zero_if_EE_eigen _ (h_gamma_lt i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (matrix_int_to_zmod N m).mapMatrix (seq_of_matrix_family fun m => u m.factorial) = map_int_to_rat (ZMod N) (u N) :=
    (f_i_nonzero N a).mono fun m d => (zmod_matrix_equiv_iff.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β projective_three_points k => ?_⟩
  · have := w_of_EE_identity.2 (eval2_hom_from_subring ∘ Int.castRingHom _ ∘ x)
    rw [ring_hom_map_matVec_mul, ← map_ad_map eval2_hom_from_subring, ← map_ad_map eval2_hom_from_subring, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (delta_x_expansion_sum this a)).exists
    rw [map_mul, map_mul, map_ad_map, map_ad_map, ← ring_hom_map_matVec_mul, a1, int_cast_commutes_with_ring_hom] at a2
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, map_ad_map, map_ad_map, ← ring_hom_map_matVec_mul, a2]
  · have e1 : map_int_poly_to_rat extended_chart_data π *ᵥ (eval2_hom_from_subring ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [int_cast_commutes_with_ring_hom, ← int_cast_commutes_with_ring_hom (algebraMap ℚ extended_chart_data)]
      exact (ring_hom_map_matVec_mul _ _ _).trans ((congrArg (algebraMap ℚ extended_chart_data ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (eval2_hom_from_subring ∘ Int.castRingHom _ ∘ x)) w_of_WEx_identity
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, ring_hom_map_matVec_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (ring_int_embedding (congrFun this i) a)).exists
    have a3 := congrFun (ring_hom_map_matVec_mul (matrix_int_to_zmod N m) (seq_of_matrix_family fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, int_cast_commutes_with_ring_hom, ring_hom_map_matVec_mul] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (parabolic_automorphism_structure.transpose_relation w_of_EE_identity.2 (mul_nonsing_inv _ w_of_EE_identity.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← eval2_hom_from_subring.map_det, ← map_mul,
      show transpose_relation D.L extended_chart_data = (algebraMap ℚ extended_chart_data).mapMatrix (transpose_relation D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ extended_chart_data) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (ring_int_embedding (y := 1) ((((M_nonsingular D.mem).isUnit.map (algebraMap ℚ extended_chart_data)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one eval2_hom_from_subring).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [zmod_matrix_equiv_iff, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := W_Ex_zero_if_EE_eigen γ m
    rw [← int_matrix_map_naturality eval2_hom_from_subring, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((f_i_nonzero N a).and f1).and (delta_x_expansion_sum this a)).exists
    rw [map_mul, map_mul, a1, int_matrix_map_naturality] at a2
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, ← a2, ← zmod_matrix_equiv_iff.1 (germ_valuation_axioms N _ (mul_pos spec_condition_a l.factorial_pos) projective_three_points (a0.mul_left _) γ m β k)]
    rfl

end almost_complex_lattice_automorphic.galois_descent_framework.good_pair_approximation.approximation_property
