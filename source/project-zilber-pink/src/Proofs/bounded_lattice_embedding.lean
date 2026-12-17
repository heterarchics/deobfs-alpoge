import Proofs.antisymmetric_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR approx_mod_integer inverse_sq_list symplectic_action_axiom analytic_coordinate_subalgebra)
variable {g n : ℕ} {b : Fin n → matrix_over g ℤ}
theorem exists_lattice_from_injective_map (inj : Function.Injective (threshold_count ℤ b)) (sp : ∀ i, anti_commutes_with_J (b i)) (surjectivity_alpha : ∀ A, anti_commutes_with_J A → ∃ a, threshold_count ℤ b a = A) : ∃ L, lie_algebra_basis_structure L b := by
  choose c hc using fun i j => surjectivity_alpha (b i * b j - b j * b i) (commutator_of_antisymmetric (sp i) (sp j))
  have z : ∀ x, threshold_count ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, threshold_count ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * threshold_count ℤ b x - threshold_count ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => fin4_to_finsupp fun x => inj ?_⟩, inj, sp, surjectivity_alpha, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring
theorem exists_rational_lattice_embedding (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (pt : automorphic_forms_lie_algebra.hodge_locus_property) (on : automorphic_forms_lie_algebra.local_trivialization_exists) {L : structure_alt_jac n} (h : lie_algebra_basis_structure L b) : ∃ y m π, is_valid_representation_pair ⟨n, L, y, m⟩ (threshold_count ℚ b) π := by
  have p0 : ∀ τ, ∃ x, τ ∈ symm_implies g → cast_to_complex τ = (2 : ℝ) • threshold_count ℝ b x := fun τ => by
    by_cases t : τ ∈ symm_implies g
    · obtain ⟨x, hx⟩ := h.coord_surjective_onto_special ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : automorphic_forms_lie_algebra.group_action_separation_structure L (π τ₀) g 0 := ⟨fun i => omega_is_good (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.coord_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => antisymmetric_map (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, rank_equals_kR]; simp only [rat_cast_map_compat])⟩
  have io : ∀ x, c.matrix_update_algebra_hom x = (2 : ℝ) • threshold_count ℝ b x := fun x => by
    rw [card_eq_double, z_linear_map_apply, Fin.sum_univ_zero, add_zero, rho_linear_map_apply, rank_equals_kR]; simp only [c, rat_cast_map_compat]
  have matrix_compatibility_under_map : ∀ τ ∈ symm_implies g, c.morphism_compatibility_structure τ (π τ) := fun τ t => tau_relation_implies c l1 t ((hπ τ t).trans (io _).symm)
  have o := matrix_compatibility_under_map _ t₀
  have m : π τ₀ ∈ special_mu_set L := open automorphic_forms_lie_algebra.trace_pairing_positivity in
    ⟨uniform_ball c (norm_x_equals_neg_one l1 o), .of_dotProduct_mulVec_pos (is_K ad_trace_form_symmetric (ad_antisymmetry_simultaneous_diagonalization_lie _)) fun y y0_in_domain_X => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ad_trace_bilinear_form, ← trace_neg, ← mul_neg]
      refine zero_from_trace_condition (negative_c_times_J_posdef l1 choice_cp_log_q_bound o) ?_ fun e => y0_in_domain_X (h.coord_injective ((centralizer_zero (h.coord_is_special y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := ad_L_antisymmetry c y
        have b := ad_L_commute_with_J c (norm_x_equals_neg_one l1 o) y
        change _ = _ * -ad L ℝ (coefficient_true_branch L _ *ᵥ y)
        generalize ad L ℝ (coefficient_true_branch L _ *ᵥ y) = E at *
        generalize coefficient_true_branch L _ = θ at *
        linear_combination (norm := noncomm_ring) list_to_fin_function c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.coord_surjective_onto_special (antisym_outer_product_is_antisymmetric u u)
        rw [← hx, ← h.commutator_x, e, zero_mulVec, map_zero]⟩
  refine ⟨_, m, π, h.coord_injective, fun A => ⟨h.coord_surjective_onto_special, fun ⟨x, e⟩ => e ▸ h.coord_is_special x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (coord_int_to_rat c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.commutator_x,
    ⟨fun τ t => automorphic_forms_lie_algebra.trace_pairing_positivity.x_in pt m (matrix_compatibility_under_map τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [eval_single_eq_coeff, toR, rat_cast_map_compat]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.surjectivity_alpha B (good_theta_instance (e ▸ h.coord_is_special a))
    exact ⟨c, h.coord_injective (e.trans (coord_int_to_rat c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, embed_injective_lie_algebra_adjoint_properties c ((matrix_compatibility_under_map τ o.1.1).2.symm.trans o.2)⟩
theorem matrix_product_natabs_bound {A B : matrix_over g ℤ} {a c : ℕ} (h : ∀ p q, (A p q).natAbs ≤ a) (k : ∀ p q, (B p q).natAbs ≤ c) (p q) :
    ((A * B) p q).natAbs ≤ (g + g) * (a * c) := by
  rw [mul_apply]
  exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (h p r) (k r q))).trans_eq (by simp))
theorem exists_bounded_lattice_with_entries (g : ℕ) : ∃ n ≤ (g + g) * (g + g), ∃ (L : structure_alt_jac n) (b : Fin n → matrix_over g ℤ), lie_algebra_basis_structure L b ∧ (∀ i p q, (b i p q).natAbs ≤ g + g) ∧
    ∀ i k j, (L.c i k j).natAbs ≤ 2 * (g + g) ^ 4 := by
  classical
  have j := J_squared (Fin g) ℤ
  let e := Fintype.equivFin (Sym2 (fin_g_coproduct g))
  let S := fun x : Fin _ → ℤ => (of fun p q => x (e s(p, q)) : matrix_over g ℤ)
  let b := fun i => -(S (Pi.single i 1) * J (Fin g) ℤ)
  have r : ∀ x, threshold_count ℤ b x = -(S x * J (Fin g) ℤ) := fun x => by
    rw [show S x = ∑ i, x i • S (Pi.single i 1) from Matrix.ext fun p q => by simp [S, Matrix.sum_apply, Pi.single_apply],
      Finset.sum_mul, ← Finset.sum_neg_distrib, show threshold_count ℤ b x = ∑ i, x i • b i from rfl]
    simp only [b, smul_mul_assoc, smul_neg]
  have k : ∀ i, ∃ p q, ∀ x, x i = (threshold_count ℤ b x * J (Fin g) ℤ) p q := e.surjective.forall.2 (Sym2.ind fun p q => ⟨p, q, fun x => by
    rw [r, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one]; rfl⟩)
  obtain ⟨L, h⟩ := exists_lattice_from_injective_map (b := b) (fun x y u => funext fun i => let ⟨_, _, k⟩ := k i; by rw [k x, k y, u]) (fun i => by
    have s : (S (Pi.single i 1))ᵀ = S (Pi.single i 1) := Matrix.ext fun p q => congrArg (fun k => (Pi.single i 1 : _ → ℤ) (e k)) Sym2.eq_swap
    simp [b, anti_commutes_with_J, s, J_transpose, mul_assoc]) fun A a => by
      have s : (A * J (Fin g) ℤ)ᵀ = A * J (Fin g) ℤ := by
        rw [transpose_mul, J_transpose]
        rw [anti_commutes_with_J] at a
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * a * J (Fin g) ℤ - J (Fin g) ℤ * Aᵀ * j - j * (A * J (Fin g) ℤ)
      obtain ⟨x, u⟩ : ∃ x, S x = A * J (Fin g) ℤ := ⟨fun i => Sym2.lift ⟨A * J (Fin g) ℤ, fun p q => congrFun₂ s q p⟩ (e.symm i),
        Matrix.ext fun p q => congrArg (Sym2.lift _) (e.symm_apply_apply s(p, q))⟩
      exact ⟨x, by rw [r, u, mul_assoc, j, mul_neg, neg_neg, mul_one]⟩
  have u : ∀ p q, (J (Fin g) ℤ p q).natAbs ≤ 1 := by rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have v : ∀ i p q, (b i p q).natAbs ≤ g + g := fun i p q => (Int.natAbs_neg _).trans_le ((matrix_product_natabs_bound (a := 1) (fun p q => by
    simp only [S, of_apply, Pi.single_apply]; split_ifs <;> simp) u p q).trans_eq (mul_one _))
  refine ⟨_, (Fintype.card_le_of_surjective (fun p : fin_g_coproduct g × fin_g_coproduct g => s(p.1, p.2)) (Sym2.ind fun p q => ⟨(p, q), rfl⟩)).trans_eq (by simp),
    L, b, h, v, fun i l j => ?_⟩
  obtain ⟨p, q, k⟩ := k l
  rw [k fun l => L.c i l j, show threshold_count ℤ b _ = _ from (h.lie i j).symm]
  exact (matrix_product_natabs_bound (fun p q => (Int.natAbs_sub_le _ _).trans (add_le_add (matrix_product_natabs_bound (v i) (v j) p q) (matrix_product_natabs_bound (v j) (v i) p q))) u p q).trans_eq (by ring)
end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
