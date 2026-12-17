import Proofs.p_adic_matrix_ring_hom

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties almost_complex_lattice_automorphic.p_adic_galois_framework.M
open matrix_quadratic_form_bounds (matrix_over omega_is_good fin_g_coproduct)
open E (vector_field_and_frame_conditions)
variable {g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {y : vec_2 D.n ℝ} {U V : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : matrix_quadratic_form_bounds.triplet_structure g} {k k' : vector_field_and_frame_conditions}
  {O : ValuationSubring ℂ}

lemma bilinear_deriv_lift {M : Type} [AddCommGroup M] [Module ℂ M] (f : vec_2 D.n ℂ →ₗ[ℂ] vec_2 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ u ∈ U, ∀ v ∈ V, f (unit_conjugate (int_to_rat_coe u)) (unit_conjugate (int_to_rat_coe v)) = 0) : ∀ a ∈ cons_bit U, ∀ b ∈ cons_bit V, f a b = 0 := fun _ p b q =>
  span_le_iff (W := LinearMap.ker (f.flip b)) (fun u m => span_le_iff (W := LinearMap.ker (f (unit_conjugate (int_to_rat_coe u)))) (h u m) q) p
lemma bracket_scalar_compat (u v : vec_2 D.n ℚ) : ad D.L ℂ (unit_conjugate (int_to_rat_coe u)) *ᵥ unit_conjugate (int_to_rat_coe v) = unit_conjugate (int_to_rat_coe (ad D.L ℚ u *ᵥ v)) := (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie _ _).trans (congrArg unit_conjugate (ad_real_mulVec_coe u v))
lemma span_orthogonality_from_subspace (h : U ≤ D.exists_commute V) : ∀ a ∈ cons_bit U, commutes_with_all_tovs D.L a (cons_bit V) := bilinear_deriv_lift (mulVecBilin ℂ ℂ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) fun u p v q =>
  (bracket_scalar_compat u v).trans (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 (h p) v q]; exact funext fun i => by simp [unit_conjugate, int_to_rat_coe])
lemma lie_bracket_span_complex (r : Real D U ρ y τ) : ∀ a ∈ cons_bit U, ∀ b ∈ cons_bit U, block_embed ρ ℂ (ad D.L ℂ a *ᵥ b) = block_embed ρ ℂ a * block_embed ρ ℂ b - block_embed ρ ℂ b * block_embed ρ ℂ a :=
  fun a p b q => sub_eq_zero.1 (bilinear_deriv_lift ((mulVecBilin ℂ ℂ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).compr₂ (block_embed ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (block_embed ρ ℂ) (block_embed ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (block_embed ρ ℂ) (block_embed ρ ℂ)).flip)) (fun u p v q => sub_eq_zero.2 (by
      change block_embed ρ ℂ (ad D.L ℂ _ *ᵥ _) = block_embed ρ ℂ _ * block_embed ρ ℂ _ - block_embed ρ ℂ _ * block_embed ρ ℂ _
      rw [bracket_scalar_compat, cast_hom_composition, cast_hom_composition, cast_hom_composition, representation_to_matrix_rational, representation_to_matrix_rational, representation_to_matrix_rational, (r.2.2.2.1 u p).2 v q]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) a p b q)
lemma val_D_L (R : Type) [CommRing R] : transpose_relation D.L R = (Int.castRingHom R).mapMatrix (transpose_relation D.L ℤ) := Matrix.ext fun _ _ => rfl
lemma multidim_character_sum {u : vec_2 D.n ℚ} (h : ∀ x ∈ V, u ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) : ∀ z ∈ cons_bit V, unit_conjugate (int_to_rat_coe u) ⬝ᵥ transpose_relation D.L ℂ *ᵥ z = 0 := fun _ m =>
  (toBilin'_apply' _ _ _).symm.trans (span_le_iff (W := LinearMap.ker (toBilin' (transpose_relation D.L ℂ) (unit_conjugate (int_to_rat_coe u)))) (fun x p =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [val_D_L ℚ, val_D_L ℂ, mulVec, dotProduct, unit_conjugate, int_to_rat_coe] using congrArg (Rat.cast : ℚ → ℂ) (h x p))) m)
lemma inverse_det_in_subring (x : vec_2 D.n ℂ) : ((transpose_relation D.L ℤ).det : ℂ) • x = (Int.castRingHom ℂ).mapMatrix (transpose_relation D.L ℤ).adjugate *ᵥ transpose_relation D.L ℂ *ᵥ x := by
  rw [mulVec_mulVec, val_D_L ℂ, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
lemma integral_if_all_p_adic_norms_bounded (q : ℚ) (h : ∀ (l : ℕ) (_ : Fact l.Prime), ‖(q : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p c => by
    have := Fact.mk p
    exact (PadicInt.norm_int_lt_one_iff_dvd (q.den : ℤ)).not.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h l this))).not_lt
      (Int.natCast_dvd_natCast.2 c))).symm⟩
lemma dvd_map {t β : ℕ} {z : ℂ} (h : t ∣ β) (m : t * z ∈ O) : β * z ∈ O := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_mem m (natCast_mem O c)
lemma det_natAbs_N_scales_module {N : ℕ} (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions V N) : good_action_structure D.L O ((transpose_relation D.L ℤ).det.natAbs * N : ℕ) (cons_bit V) := fun x m o i => by
  have k : ∀ j, N * (transpose_relation D.L ℂ *ᵥ x) j ∈ O := fun j => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := h.2 (Pi.single j 1)
    have := multidim_character_sum k_leq_R_bound x m
    rw [show unit_conjugate (int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat (Pi.single j 1) - cast_vec_int_to_rat b)) = Pi.single j (N : ℂ) - bounded_integrality_implies_subring ℂ b from funext fun i => by
      by_cases e : i = j <;> simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, bounded_integrality_implies_subring, e], sub_dotProduct, single_dotProduct, sub_eq_zero, dot_product_symmetry] at this
    exact this ▸ o _ (submodule_leq_iff_on_integer_tuples.1 le_rfl b bound_iterated) fun i => intCast_mem O _
  have e : N * ((transpose_relation D.L ℤ).det * x i) ∈ O := by
    rw [show (transpose_relation D.L ℤ).det * x i = _ from congrFun (inverse_det_in_subring x) i, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem O _) (k j)
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm, Nat.cast_natAbs]
  rcases abs_choice (transpose_relation D.L ℤ).det with c | c <;> rw [c]
  exacts [e, by rw [Int.cast_neg, neg_mul, mul_neg]; exact neg_mem e]
lemma dual_rep {t : ℕ} (h : matrix_quadratic_form_bounds.valuation_divisibility_property_bounded_integer_matrix_constructions (ρ '' U) t) {x} (m : x ∈ cons_bit U) (o : ∀ a ∈ cons_bit U, entries_in_ring O (block_embed ρ ℂ a) → (block_embed ρ ℂ x * block_embed ρ ℂ a).trace ∈ O)
    (i j : fin_g_coproduct g) : t * block_embed ρ ℂ x i j ∈ O := by
  obtain ⟨B, ⟨u, p, e⟩, q⟩ := h.2 (single j i 1)
  have z : (((t : ℚ) • omega_is_good (single j i 1) - omega_is_good B).map (Rat.castHom ℂ) * block_embed ρ ℂ x).trace = 0 :=
    span_le_iff (W := LinearMap.ker (traceLinearMap (fin_g_coproduct g) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ
      (((t : ℚ) • omega_is_good (single j i 1) - omega_is_good B).map (Rat.castHom ℂ)) ∘ₗ block_embed ρ ℂ)) (fun v s => by
      change trace (_ * block_embed ρ ℂ _) = 0
      rw [cast_hom_composition, representation_to_matrix_rational]
      exact (congrArg trace (Matrix.map_mul (f := Rat.castHom ℂ)).symm).trans ((AddMonoidHom.map_trace (Rat.castHom ℂ) _).symm.trans
        (by rw [q _ ⟨v, s, rfl⟩, map_zero]))) m
  have e' : block_embed ρ ℂ (unit_conjugate (int_to_rat_coe u)) = B.map (Int.cast : ℤ → ℂ) := by rw [cast_hom_composition, representation_to_matrix_rational, e, transfer_structure_congruence.def_family_of_subgroups.rat_cast_map_compat]
  rw [show ((t : ℚ) • omega_is_good (single j i 1) - omega_is_good B).map (Rat.castHom ℂ) = single j i (t : ℂ) - B.map (Int.cast : ℤ → ℂ) from
    Matrix.ext fun a b => by by_cases c : j = a ∧ i = b <;> simp [omega_is_good, single_apply, c], sub_mul, trace_sub, trace_single_mul,
    sub_eq_zero, trace_mul_comm, ← e'] at z
  exact (show t * block_embed ρ ℂ x i j = _ from z) ▸ o _ (Submodule.subset_span ⟨u, p, rfl⟩) fun a b => e' ▸ intCast_mem O _
lemma unit_avoidance_subset (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (t1 : ring_homomorphism_properties) {l : ℕ} [Fact l.Prime] (P : transcendental_witness l) (i : C.monotone_predicate_le k y) (le : k ≤ k')
    (d : structure_block_decomposition y U V) (r : Real D U ρ y τ) {m c₀ c t N : ℕ} (m0 : m ≠ 0) (hm : ∀ a, cast_vec_int_to_rat a ∈ U → ∃ A, omega_is_good A = (m : ℚ) • ρ (cast_vec_int_to_rat a))
    (volume_bound_measure : ∀ σ ∈ bounded_chart_structure k', ∃ u v, C.is_Galois_equivariant_pair σ y y u ∧ matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ approx_agreement_structure U ρ u v)
    (op : ∀ N, 0 < N → ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ ∀ σ ∈ bounded_chart_structure k', ∃ v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ matrix_quadratic_form_bounds.approx_mod_integer N (v N) 1)
    (lc : ∀ β U (d : Loc D.L (fin_g_coproduct g) c₀ P.O β U), d.bounded_rational_submodule → good_action_structure D.L P.O ((c.factorial * β) ^ c) U)
    (col_dot_symm : decomposition_structure D.L c₀ (cons_bit (twist_unit y)) (cons_bit V) (cons_bit U) (at_5 C k y P)) {e} (tor : toroidal_decomposition_data D.L P.O t (cons_bit (twist_unit y)) (at_5 C k y P) e) (bounded_of_succ : D.valuation_divisibility_property_bounded_integer_matrix_constructions V N)
    (B : ℕ) : ∃ (H : Subgroup (bounded_chart_structure k')) (k₁ : vector_field_and_frame_conditions), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ involutive_structure H k₁ ∧ ∀ k₂ b (β : ℕ), k' ≤ k₂ → involutive_structure H k₂ →
      b ≤ B → multiplicative_submultiplicative U ρ τ k₂ b → t ∣ β → b ∣ β → m ∣ β → (transpose_relation D.L ℤ).det.natAbs * N ∣ β → good_action_structure D.L P.O ((c.factorial * β) ^ c) (cons_bit U) := by
  classical
  obtain ⟨a, b, h⟩ := hom (l := l) l1 choice_q_H_pi_bound i le fun σ s => (volume_bound_measure σ s).elim fun _ h => h.imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : bounded_chart_structure k' →* GL (Fin D.n) ℂ × GL (fin_g_coproduct g) ℂ, (∀ σ, (Φ σ).1.1 = (a σ).map (eval2_hom_from_subring P)) ∧ ∀ σ, (Φ σ).2.1 = (b σ).map (eval2_hom_from_subring P) :=
    ⟨((eval2_hom_from_subring P).mapMatrix.toMonoidHom.comp a).toHomUnits.prod ((eval2_hom_from_subring P).mapMatrix.toMonoidHom.comp b).toHomUnits, fun _ => rfl, fun _ => rfl⟩
  let W := fun (Γ : Subgroup (GL (Fin D.n) ℂ × GL (fin_g_coproduct g) ℂ)) (z : ℂ) => ∀ x ∈ cons_bit U, entries_in_ring P.O (block_embed ρ ℂ x) →
    z • block_embed ρ ℂ x ∈ Submodule.span P.O ((·.2.1) '' (Γ : Set (GL (Fin D.n) ℂ × GL (fin_g_coproduct g) ℂ)))
  have equiv_gamma_in_lie_algebra : ∀ Γ z (c : P.O), W Γ z → W Γ (z * c) := fun Γ z c w x p q => by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ c (w x p q)
  obtain ⟨Γ, ⟨g1, g2, π, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩, basis_product⟩ := (InvImage.wf (fun Γ => (Finset.range (B + 1)).filter fun t : ℕ => W Γ t) wellFounded_lt).has_min
    {Γ | Γ.relIndex Φ.range ≠ 0 ∧ Γ.relIndex Φ.range ≤ g + g + 1 ∧ ∃ π : ℂ, π ≠ 0 ∧ ∀ γ ∈ Φ.range, entries_in_ring P.O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ}
    ⟨⊤, by simp, by simp, 1, one_ne_zero, fun _ _ _ => trivial⟩
  obtain ⟨j, hj⟩ := bilinear_rank P π⁻¹
  obtain ⟨k₁, f, o⟩ := op _ (linear_map_lift (p := l) (j := j))
  refine ⟨Γ.comap Φ, k₁, (Γ.index_comap Φ).symm ▸ g1, (Γ.index_comap Φ).symm ▸ g2, ⟨f, fun σ s => analytic_zeta_polynomial_dependence_result _ ⟨σ, rfl⟩ fun p q => ?_⟩,
    fun k₂ s β le' matrix_entry_bound_conjTranspose filter_bilinear_form_step sp d1 d2 d3 D4_vec_mul_injective => lc β _ ⟨_, _, _, e, block_embed ρ ℂ, Φ.range, col_dot_symm, ⟨tor.1, fun χ p q => dvd_map d1 (tor.2.1 χ p q), tor.2.2⟩,
      ⟨natCast_mem _ _, fun x p q j => dvd_map D4_vec_mul_injective (det_natAbs_N_scales_module bounded_of_succ x p q j)⟩, ⟨rho_inj_on_preserved r.2.2.1, fun x p => ⟨lie_bracket_span_complex r x p, fun o p' q => dvd_map d3 ?_,
        fun o p' q => dvd_map d2 (dual_rep sp.1 p o p' q)⟩⟩, ?_⟩ fun Γ' _ i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose => ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := o σ s
    obtain ⟨w, e⟩ := diff_divisible_by_l_pow_j ((int_matrix_diff_converges l1 choice_q_H_pi_bound (h σ).2 v1 v2 j).trans ((matrix_quadratic_form_bounds.gaussian_sum_period_domain.equiv_iff_mod_n_matrix_eq.1 v3).trans ((map_one _).trans (map_one (t_is_divisible_by_p j)).symm)))
    rw [p2, eq_add_of_sub_eq e, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_right]
    convert mul_mem hj (p_adic_to_complex_in_O P (w p q)) using 1
    simp [mul_left_comm, mul_assoc]
  · obtain ⟨B, -, e⟩ := energy_vector hm
    rw [show m * block_embed ρ ℂ x p' q = _ from congrFun (congrFun (e x p).symm p') q, transfer_structure_congruence.def_family_of_subgroups.rank_equals_kR, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (o i) (intCast_mem _ _)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, v, u1, v1, v2, component_x⟩ := volume_bound_measure σ σ.2
    rw [p1, p2]
    exact ⟨fun _ _ => p_adic_to_complex_in_O P _, fun _ _ => p_adic_to_complex_in_O P _, fun x p => ⟨valuation_comap_le P unit_l_adic_element r.1 (h σ).1 p, fun q => transitive_via P unit_l_adic_element t1 d
      (fun z m => σ.2 z (le m)) (h σ).1 q, commutation_relation_mapped P unit_l_adic_element r.1 m0 hm (h σ).1 u1 (int_matrix_diff_converges l1 choice_q_H_pi_bound (h σ).2 v1 v2) component_x x p⟩⟩
  have w : W Γ s := scaled_sum_in_span P l1 choice_q_H_pi_bound sp fun σ m _ _ => ⟨_, (h ⟨σ, fun z p => m z (le' p)⟩).2, Submodule.subset_span ⟨_, matrix_entry_bound_conjTranspose.2 _ m, p2 _⟩⟩
  change W Γ' β
  obtain ⟨q, hq⟩ := id d2
  rw [hq, Nat.cast_mul]
  refine equiv_gamma_in_lie_algebra Γ' s ⟨q, natCast_mem _ _⟩ (by_contra fun n => basis_product Γ' ⟨i_two_ge_one, inv_gamma_mul_eq_one.trans (by simp), iterate_three_eq_compose⟩ (lt_of_le_not_ge (fun t p => ?_) fun p =>
    n (Finset.mem_filter.1 (p (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 filter_bilinear_form_step, w⟩))).2))
  rw [Finset.mem_filter] at p ⊢
  obtain ⟨z, e | e⟩ := ValuationRing.cond (⟨s, natCast_mem _ _⟩ : P.O) ⟨t, natCast_mem _ _⟩
  exacts [⟨p.1, (show (s : ℂ) * z = t from congrArg Subtype.val e) ▸ equiv_gamma_in_lie_algebra _ _ z w⟩,
    (n ((show (t : ℂ) * z = s from congrArg Subtype.val e) ▸ equiv_gamma_in_lie_algebra _ _ z p.2)).elim]
lemma eq_on_X_from_aeq {N M : ℕ} (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (M0 : 0 < M) (u : ∀ l ∈ N.primeFactors, ∃ (_ : Fact l.Prime) (P : transcendental_witness l), good_action_structure D.L P.O M (cons_bit U)) :
    D.valuation_divisibility_property_bounded_integer_matrix_constructions U M := ⟨M0, fun a => by
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := h.2 a
  have triangular_action_conditions : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have m := U.smul_mem (N : ℚ)⁻¹ bound_iterated
  have o : ∀ x ∈ U, (cast_vec_int_to_rat a - (N : ℚ)⁻¹ • cast_vec_int_to_rat b) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0 := fun x p => by
    rw [← inv_smul_smul₀ triangular_action_conditions (cast_vec_int_to_rat a), ← smul_sub, smul_dotProduct, k_leq_R_bound x p, smul_zero]
  choose z hz using fun i => integral_if_all_p_adic_norms_bounded (((M : ℚ) • (N : ℚ)⁻¹ • cast_vec_int_to_rat b) i) fun l hl => by
    by_cases c : l ∣ N
    · obtain ⟨_, P, u⟩ := u l (hl.out.mem_primeFactors c h.1.ne')
      have := u _ (Submodule.subset_span ⟨_, m, rfl⟩) (fun x p q => by
        have := multidim_character_sum o x p
        rw [show unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a - (N : ℚ)⁻¹ • cast_vec_int_to_rat b)) = bounded_integrality_implies_subring ℂ a - unit_conjugate (int_to_rat_coe ((N : ℚ)⁻¹ • cast_vec_int_to_rat b)) from funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, bounded_integrality_implies_subring],
          sub_dotProduct, sub_eq_zero] at this
        rw [← this]
        simp only [dotProduct, mulVec]
        exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (q j))) i
      rw [← P.int, map_ratCast]
      simpa [unit_conjugate, int_to_rat_coe] using this
    rw [show ((M : ℚ) • (N : ℚ)⁻¹ • cast_vec_int_to_rat b) i = (M * b i : ℤ) / N by simp [cast_vec_int_to_rat]; ring, Padic.eq_padicNorm, padicNorm.div,
      (padicNorm.nat_eq_one_iff N).2 c, div_one]
    exact_mod_cast padicNorm.of_int (p := l) (M * b i)
  rw [← funext_iff] at hz
  exact ⟨z, (show _ = cast_vec_int_to_rat z from hz) ▸ U.smul_mem _ m, fun x p => by
    rw [← show _ = cast_vec_int_to_rat z from hz, ← smul_sub, smul_dotProduct, o x p, smul_zero]⟩⟩
lemma alternating_bilinear_form_siegel_parabolic_covering (A : ℕ) {N : ℕ} (triangular_action_conditions : 0 < N) : (A + 1) ^ N.primeFactors.card ≤ (A + 1) ^ (A + 1) * N := by
  rw [← Finset.card_filter_add_card_filter_not (fun p => p < A + 1), pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right A.succ_pos ((Finset.card_le_card fun p h => Finset.mem_range.2
    (Finset.mem_filter.1 h).2).trans_eq (Finset.card_range _))) ((Finset.pow_card_le_prod _ id _ fun p h => not_lt.1
      (Finset.mem_filter.1 h).2).trans (Nat.le_of_dvd triangular_action_conditions ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        N.prod_primeFactors_dvd)))
def shift_le_out (Y : ℝ) (x e : ℕ) : Prop := (x : ℝ) ≤ Y ^ e
section
variable {Y : ℝ} {x x' e e' : ℕ} (homogeneous_valuation_norm_bounds : 2 ≤ Y)
lemma shift_le_out.mul (h : shift_le_out Y x e) (h' : shift_le_out Y x' e') : shift_le_out Y (x * x') (e + e') := by
  rw [shift_le_out, Nat.cast_mul, pow_add]; exact mul_le_mul h h' x'.cast_nonneg (x.cast_nonneg.trans h)
lemma shift_le_out.pow (h : shift_le_out Y x e) (c : ℕ) : shift_le_out Y (x ^ c) (e * c) := by rw [shift_le_out, Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ x.cast_nonneg h c
lemma shift_le_out.of_exists_and_bound (h : shift_le_out Y x e) (l : x' ≤ x) : shift_le_out Y x' e := (Nat.cast_le.2 l).trans h
include homogeneous_valuation_norm_bounds
lemma shift_le_out.ring_hom_agreement_on_vanishing_elements (x : ℕ) : shift_le_out Y x x := (show (x : ℝ) ≤ 2 ^ x by exact_mod_cast x.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two homogeneous_valuation_norm_bounds x)
lemma shift_le_out.iterate_R_ge_two (h : shift_le_out Y x e) : shift_le_out Y (x + 2) (e + 2) := by
  have := one_le_pow₀ (n := e) (one_le_two.trans homogeneous_valuation_norm_bounds)
  rw [shift_le_out] at h ⊢
  rw [pow_add, Nat.cast_add, Nat.cast_two]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two homogeneous_valuation_norm_bounds 2) (zero_le_one.trans this)]
lemma shift_le_out.fin (x0 : 0 < x) (h : shift_le_out (Y * 2 ^ x.primeFactors.card) x e) : shift_le_out Y x (e * 2 + (4 ^ e + 1) ^ (4 ^ e + 1)) := by
  have k : ((4 : ℝ) ^ e) ^ x.primeFactors.card ≤ Y ^ (4 ^ e + 1) ^ (4 ^ e + 1) * x := le_trans (by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (alternating_bilinear_form_siegel_parabolic_covering (4 ^ e) x0)) (mul_le_mul_of_nonneg_right (shift_le_out.ring_hom_agreement_on_vanishing_elements homogeneous_valuation_norm_bounds _) x.cast_nonneg)
  have := h.pow 2
  rw [shift_le_out, mul_pow, ← pow_mul, mul_comm _ (e * 2), pow_mul 2, mul_comm e, pow_mul 2, mul_comm 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Nat.cast_pow, sq] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (Nat.cast_pos.2 x0)
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end

theorem main_existence_from_ten_hypotheses (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (base : matrix_quadratic_form_bounds.divisibility_base_property) (a1 : matrix_quadratic_form_bounds.self_referential_minimal_divisor) (fourier_transform_sum_b_identity : matrix_quadratic_form_bounds.gaussian_sum_period_domain.standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
    (field_descent_valuation_3 : F.field_descent_valuation) (t1 : ring_homomorphism_properties) (S : zeta_measure_structure) : condition_set_d S := fun pl trace_zero_sl2_subalgebra re sp lc unit_l_adic_element twisted_eval_hom volume_bound_measure ge tor fl D U₀ s => by
  classical
  obtain ⟨c₀, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra D
  obtain ⟨nat_matrix_to_real, re⟩ := re D
  obtain ⟨c_i_in_E, twisted_eval_hom⟩ := twisted_eval_hom D
  obtain ⟨c_k_in_T, tor⟩ := tor D U₀ s
  obtain ⟨cF, fl⟩ := fl D U₀ s
  choose combined_param volume_bound_measure using volume_bound_measure D
  choose cS sp using sp
  choose supported_by_K_only lc using fun g => lc D.n D.L (fin_g_coproduct g) c₀ ⟨_, D.mem⟩
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : Σ g : Fin (nat_matrix_to_real + 1), Fin (combined_param g + 1) => ((supported_by_K_only p.2).factorial + (c_k_in_T + c_k_in_T + (1 + combined_param p.1 +
    (cF + 2) * combined_param p.1 + (p.2 + p.2 + 1) + 2) * cS p.2 + (combined_param p.1).factorial + ((transpose_relation D.L ℤ).det.natAbs + c_i_in_E))) * supported_by_K_only p.2
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), fun y hy k η i h U V d => ?_⟩
  have ex := (le_H_plus_one_times_pi D U y d.2.1.1).1
  have bounded_of_succ := Nat.find_spec ex
  have basis_product := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at bounded_of_succ basis_product
  have span_of_pair : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, bounded_of_succ, shift_le_out.fin span_of_pair bounded_of_succ.1 ?_⟩
  obtain ⟨g₀, g_at_base, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, volume_bound_measure⟩ := volume_bound_measure g₀ y k U N ρ₀ τ₀ i₀ r i u₀ r1 bounded_of_succ
  obtain ⟨N', n1, shift_two⟩ := twisted_eval_hom y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, sum_bounded_by_next_growth⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_t_nonneg, h_t_prop_2, -, h_bound_92⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace volume_bound_measure : ∀ σ ∈ bounded_chart_structure k', ∃ u v, (S.C D).is_Galois_equivariant_pair σ y y u ∧ matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ approx_agreement_structure U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := subfield_fixed_twist_existence (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (volume_bound_measure σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have matrix_compatibility_under_map : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (volume_bound_measure σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, cancellation_mod_three⟩ := trace_zero_sl2_subalgebra y i.1
  have lm : V ⊔ U ≤ D.minimal_sub_object y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (bounded_chart_structure k')) (k₁ : vector_field_and_frame_conditions), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ involutive_structure H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : transcendental_witness l), ∀ k₂ b, k' ≤ k₂ → involutive_structure H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        multiplicative_submultiplicative U ρ τ k₂ b → good_action_structure D.L P.O (((supported_by_K_only g).factorial * (t * t' * b * (combined_param g₀).factorial * ((transpose_relation D.L ℤ).det.natAbs * N') : ℕ)) ^ supported_by_K_only g)
          (cons_bit U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨bound_iterated, -, k_leq_R_bound, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ toroidal_decomposition_data D.L P.O t₁ (cons_bit (twist_unit y)) (at_5 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_bound_92 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (sum_bounded_by_next_growth l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := unit_avoidance_subset l1 choice_q_H_pi_bound unit_l_adic_element t1 P i le d u.re (Nat.factorial_ne_zero _) hm volume_bound_measure
      (fun N => exists_extension_with_coprime_evaluation l1 choice_q_H_pi_bound base a1 fourier_transform_sum_b_identity c2 f1 (matrix_compatibility_under_map _ le_rfl f)) (lc g P.O) ⟨⟨(cancellation_mod_three V U d).1, (cancellation_mod_three V U d).2.1, bound_iterated,
        inf_le_left.trans (by rw [← d.2.2.1, span_sup_distributive])⟩, ⟨fun a m b q => span_orthogonality_from_subspace inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, span_sup_distributive, span_sup_distributive, ← sup_assoc]), span_orthogonality_from_subspace d.2.2.2.1⟩, s2, k_leq_R_bound⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product => h4 k₂ b _ q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', matrix_entry_bound_conjTranspose, height_bound_transfer_abstract⟩ := exists_bounded_degree_compatible_extension f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace height_bound_transfer_abstract := height_bound_transfer_abstract.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at height_bound_transfer_abstract
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := sp g k₂ τ _ (matrix_compatibility_under_map _ le' matrix_entry_bound_conjTranspose.1) (real_data_implies_property l1 u.re) (subalgebra_bound_by_tau le_H_plus_one_times_pi u ((field_descent_valuation_3 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace bound_iterated := bound_iterated.trans (Nat.pow_le_pow_left (Nat.add_le_add_right height_bound_transfer_abstract 2) _)
  have index_three := k_leq_R_bound.1.1
  have d0 := (Int.natAbs_pos (a := (transpose_relation D.L ℤ).det)).2 fun z => M_nonsingular (R := ℚ) D.mem (by rw [val_D_L ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have image_of_X_in_quotient := le_mul_of_one_le_right (zero_le_two.trans span_of_pair) o
  have homogeneous_valuation_norm_bounds := span_of_pair.trans image_of_X_in_quotient
  have place_log_bound : shift_le_out _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans span_of_pair)).trans_eq (pow_one _).symm)
  have bp : ∀ a, shift_le_out _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ place_log_bound.pow a :).of_exists_and_bound (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → shift_le_out _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans span_of_pair) image_of_X_in_quotient _)
  refine le_trans (shift_le_out.of_exists_and_bound (((shift_le_out.ring_hom_agreement_on_vanishing_elements homogeneous_valuation_norm_bounds _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).of_exists_and_bound (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_t_prop_2)).of_exists_and_bound (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).iterate_R_ge_two homogeneous_valuation_norm_bounds).pow _)).of_exists_and_bound dg).mul (bp _)).iterate_R_ge_two homogeneous_valuation_norm_bounds).pow _ |>.of_exists_and_bound bound_iterated)).mul
        (shift_le_out.ring_hom_agreement_on_vanishing_elements homogeneous_valuation_norm_bounds _) |>.mul ((shift_le_out.ring_hom_agreement_on_vanishing_elements homogeneous_valuation_norm_bounds _).mul (up shift_two)))).pow _) (basis_product _ (eq_on_X_from_aeq bounded_of_succ (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans homogeneous_valuation_norm_bounds) (hE ⟨⟨g₀, Nat.lt_succ_of_le g_at_base⟩, g, Nat.lt_succ_of_le g1⟩))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨matrix_entry_bound_conjTranspose.1, fun σ s => Subgroup.mem_iInf.1 (matrix_entry_bound_conjTranspose.2 σ s) _⟩ bound_iterated k_leq_R_bound⟩

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.Ab
