import Proofs.lattice_weight_support

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.linear_embedding_extension
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q Filter Topology
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open Lie (is_good_transform)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {q c : sq_matrix s.s.N ℂ} {x y : vec_2 D.n ℝ} {Z a z : vec_2 s.s.N ℂ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l}
  {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ} {N M : ℕ} {θ : sq_matrix D.n ℚ} {K : IntermediateField ℚ ℂ} {g : matrix_degree_bounded.tale_data_structure C s.s K N} {ξ : g.R →+* ℂ}

theorem span_covers_top {n : ℕ} {A B : sq_matrix n ℚ} (h : B ∈ Algebra.adjoin ℚ {A}) {l r : ℚ} (k : ∀ a, A *ᵥ a = l • a → B *ᵥ a = r • a)
    (o : Fin n → ∃ a ≠ 0, A *ᵥ a = l • a) {F : Type} [Field F] [CharZero F] {m : ℕ} {E : Matrix (Fin m) (Fin n) F} {A' : sq_matrix m F}
    (c : ∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) {a} (e : A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a) : E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
  obtain ⟨r', h⟩ : ∃ r : ℚ, ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (E : Matrix (Fin m) (Fin n) F) (A' : sq_matrix m F),
      (∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) → ∀ a, A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a → E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
    clear k
    induction h using Algebra.adjoin_induction with
    | mem x e => exact ⟨l, fun F _ _ m E A' c a h => by rw [show x = A from e, c, h]⟩
    | algebraMap r => exact ⟨r, fun F _ _ m E A' c a h => by
        rw [← mulVec_smul, algebraMap_eq_diagonal, diagonal_map Rat.cast_zero]
        exact congrArg _ (funext fun i => mulVec_diagonal _ _ i)⟩
    | add x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r + r', fun F _ _ m E A' c a h => by
        rw [Matrix.map_add _ Rat.cast_add, add_mulVec, mulVec_add, u F m E A' c a h, v F m E A' c a h, Rat.cast_add, add_smul]⟩
    | mul x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r * r', fun F _ _ m E A' c a h => by
        have v := v F m E A' c a h
        rw [show (x * y).map Rat.cast = x.map Rat.cast * y.map Rat.cast from Matrix.map_mul (f := Rat.castHom F), ← mulVec_mulVec,
          u F m E A' c _ (by rw [v, mulVec_smul, h, smul_comm]), v, smul_smul, Rat.cast_mul]⟩
  obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · rw [← mulVec_smul]; exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨b, index_three, u⟩ := o i
  have := h ℚ n 1 A (fun a => by rw [one_mulVec, one_mulVec]; rfl) b (by rwa [one_mulVec])
  rw [one_mulVec, one_mulVec] at this
  exact smul_left_injective ℚ index_three (this.symm.trans (k b u)) ▸ h F m E A' c a e
theorem good_filter (F : Type) [Field F] [CharZero F] (t : vec_2 D.n ℤ) : (ad D.L ℚ (cast_vec_int_to_rat t)).map Rat.cast = ad D.L F fun i => t i := by
  ext; simp [ad, Matrix.sum_apply, cast_vec_int_to_rat]
theorem computable_snd_snd_triple (G : field_data D U t y) : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, show int_to_rat_coe (cast_vec_int_to_rat t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← good_filter]
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ G.1.2.2
  rintro _ ⟨b, m, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec _ b i).symm.trans (by rw [G.2.2.1 b m]; simp)
theorem lift_factorization_existence (p : analytic_path_structure s E 0 y) (h : q * E = c * E) : q = c := by
  obtain ⟨S, u⟩ := (frame_at_zero_iff.1 p).2.1
  exact Matrix.ext_of_mulVec_single fun i => by rw [← u.twisted_eval_hom (Pi.single i 1), mulVec_mulVec, h, ← mulVec_mulVec]
theorem coefficient_true_branch (T : section_retraction_structure D t θ M) (p : analytic_path_structure s E 0 y) (h : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0) : transpose_2 θ y = y ∧ ∃ c, is_good_transform s.H.L c ∧ strict_weight_vanishing s.H s.μ c ∧
    E * le_pow_base_bound θ = c * E ∧ ∀ z, ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ↔ (c - 1) *ᵥ z = 0 := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := T.2.2 1 one_pos
  rw [pow_one] at matrix_right_inverse matrix_left_inverse
  have o : Fin D.n → ∃ a ≠ 0, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0 := fun i => (eq_or_ne (cast_vec_int_to_rat t) 0).elim
    (fun e => ⟨Pi.single i 1, by simp, by rw [e, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]⟩) fun e => ⟨_, e, ad_self_zero _⟩
  have e1 := @span_covers_top _ _ _ T.2.1 0 1 (fun a => by simpa using (matrix_left_inverse a).2) (by simpa using o)
  have e2 := @span_covers_top _ _ _ matrix_right_inverse 1 0 (fun a => by simpa using (matrix_left_inverse a).1) (by simpa [matrix_left_inverse] using o)
  have f : transpose_2 θ y = y := by
    simpa [transpose_2] using e1 (E := 1) (a := y) (fun a => (one_mulVec _).trans (congrArg _ (one_mulVec a).symm)) (by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, show int_to_rat_coe (cast_vec_int_to_rat t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← good_filter] at h
      simpa using h)
  have f' : transpose_2 θ⁻¹ y = y := by rw [← f, ← hom_composition_action, left_inv_2 T.1, hom_identity_action, f]
  obtain ⟨c, c1, c2, abs_le_one_cases⟩ := uniqueness_up_to_Lie p (f' ▸ transfer_q_submodule_and_formal_series (E' := E * le_pow_base_bound θ) p (inv_integral_extension_automorphism T.1) (by
    rw [Matrix.mul_assoc, ← almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K.mul_integral_extension_automorphism_4, right_inv_2 T.1, almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K.one_integral_extension_automorphism, Matrix.mul_one]))
  obtain ⟨S, u⟩ := (frame_at_zero_iff.1 p).2.1
  refine ⟨f, c, c1, c2, abs_le_one_cases, fun z => ?_⟩
  rw [← u.twisted_eval_hom z, sub_mulVec, sub_eq_zero, one_mulVec]
  have main_result_step_three : ∀ a, E *ᵥ le_pow_base_bound θ *ᵥ a = c *ᵥ E *ᵥ a := fun a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) abs_le_one_cases).trans (mulVec_mulVec _ _ _).symm)
  exact ⟨fun b => (main_result_step_three _).symm.trans ((e1 (fun a => good_filter ℂ t ▸ u.idempotent_commutes_with_a _ a) (b.trans (by simp))).trans (by simp)), fun b =>
    (u.idempotent_commutes_with_a _ _).symm.trans (good_filter ℂ t ▸ (e2 main_result_step_three (b.trans (by simp))).trans (by simp))⟩
theorem image_membership_equiv (A : cone_image_property s U t y Λ (q * E)) (u : is_good_transform s.H.L q) : z ∈ E.mulVec '' product_at_index_definition D U t y ↔ q *ᵥ z ∈ weight_support_set s Λ := by
  rw [← A.2.2]
  exact exists_congr fun b => and_congr_right fun _ => by rw [← mulVec_mulVec, (mulVec_injective_of_isUnit u.1).eq_iff]
theorem image_membership_annihilator_equiv (gt : membership_characterization_field_extension_approximation) (A : cone_image_property s U t y Λ (q * E)) (u : is_good_transform s.H.L q) : z ∈ E.mulVec '' product_at_index_definition D U t y ↔
    ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ∧ topologically_nilpotent_approx s Λ (q *ᵥ z) := by
  rw [image_membership_equiv A u, gt D s U t y Λ _ A, ← mulVec_mulVec, ← parabolic_automorphism_structure.commutator_x u.2, (mulVec_injective_of_isUnit u.1).eq_iff' (mulVec_zero q)]
theorem implies_frame_at_zero (h : g.is_pull_family ξ y E) : analytic_path_structure s E 0 y := ⟨(g.fr _ _ _ h).1, by rw [neg_zero, le_exp_sub_one, Matrix.one_mul]; exact (g.fr _ _ _ h).2.1⟩
theorem card_le_two_pow_T (C : D.galois_descent_data_approximation_admissibility) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem theta_nonvanishing_and_ratio (h : g.is_pull_family ξ y E) : C.θ 3 y g.i ≠ 0 ∧ ∀ j, ξ (g.f j) = C.θ 3 y j / C.θ 3 y g.i :=
  have k := g.fr _ _ _ h
  have n : C.θ 3 y g.i ≠ 0 := fun e => (card_le_two_pow_T C).model.ne y k.1 (funext fun j => by rw [← k.2.2.1 j, e, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n (k.2.2.1 j)⟩
theorem property_z_monotone_in_R (h : is_good_transform s.H.L q) : weight_condition_and_lattice_diff s.H ⊤ q := ⟨h, fun _ _ _ => trivial⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.linear_embedding_extension
