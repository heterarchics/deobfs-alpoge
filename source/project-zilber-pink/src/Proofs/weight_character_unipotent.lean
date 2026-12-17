import Proofs.weighted_root_decomposition
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation)
variable {n l : ℕ} {H : graded_structure n l} {Λ Λ' : lie_algebra_basis_structure l} {ν μ μ' η : Fin l → ℤ} {w : integer_vector_equiv l}
theorem affine_transform {α : Type} {N : ℕ} (φ : Fin N → α) {f : α → α} (i : Function.Injective f) (m : ∀ a, f (φ a) ∈ Set.range φ) (a) :
    f^[N.factorial] (φ a) = φ a := by
  classical
  have h : Set.MapsTo f (Set.range φ) (Set.range φ) := Set.forall_mem_range.2 m
  exact (h.coe_iterate_restrict ⟨_, a, rfl⟩ _).symm.trans (congrArg Subtype.val
    ((Function.isPeriodicPt_factorial_card_of_mem_periodicPts ((h.restrict_inj.2 i.injOn).mem_periodicPts ⟨_, a, rfl⟩)).trans_dvd
      (Nat.factorial_dvd_factorial ((Fintype.card_range_le φ).trans_eq (Fintype.card_fin N)))))
theorem weight_one_implies_trivial_character (σ : Std H) {ω : commutant_of_J l} (h : ∀ a, ω (H.wt a) = H.wt a) : ω = 1 := LinearMap.pi_ext' fun k => LinearMap.ext_ring (by
  obtain ⟨a, e⟩ := σ.base.1 k
  exact (e ▸ h a : ω (Pi.single k 1) = Pi.single k 1))
theorem Z_F_family {ω : commutant_of_J l} {e : ℕ} (e0 : 0 < e) (h : ω ^ e = 1) : ∃ χ, (∀ v, ω v ⬝ᵥ χ = v ⬝ᵥ χ) ∧
    ∀ μ, (∀ v, ω v ⬝ᵥ μ = v ⬝ᵥ μ) → ∀ a, H.wt a ⬝ᵥ χ = 0 → H.wt a ⬝ᵥ μ = 0 := by
  obtain ⟨Ω, sym_implies⟩ : ∃ Ω, Ω = ∑ i ∈ Finset.range e, ω ^ i := ⟨_, rfl⟩
  obtain ⟨χ, a⟩ := gen (fun a : {a // Ω (H.wt a) ≠ 0} => Ω (H.wt a)) fun a => a.2
  have b : ∀ v, v ⬝ᵥ (fun k => Ω (Pi.single k 1) ⬝ᵥ χ) = Ω v ⬝ᵥ χ := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  refine ⟨fun k => Ω (Pi.single k 1) ⬝ᵥ χ, fun v => ?_, fun μ c i d => ?_⟩
  · rw [b, b, ← Module.End.mul_apply, sym_implies, Finset.sum_mul]
    simp only [← pow_succ, periodic_rewrite (ω ^ ·) (h.trans (pow_zero ω).symm)]
  have f : ∀ j v, (ω ^ j) v ⬝ᵥ μ = v ⬝ᵥ μ := fun j v => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, c, ih]
  have := congrArg (· ⬝ᵥ μ) (show Ω (H.wt i) = 0 from by_contra fun z => a ⟨i, z⟩ (b _ ▸ d))
  simpa [sym_implies, LinearMap.sum_apply, sum_dotProduct, f, e0.ne'] using this
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' u u' M : sq_matrix n R}
theorem inverse_in_group_G (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ G H Λ A) : g⁻¹ ∈ G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  let ⟨_, a, e⟩ := G_has_inverses γ h; (inv_eq_right_inv e).symm ▸ ⟨a, e, mul_eq_one_comm.1 e⟩
theorem map_one_eq_one_congruence_adic_lifting {R' : Type} [CommRing R'] {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ) (e : g * g' = 1) :
    g.map φ * g'.map φ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero φ) (map_one φ)]
theorem lift_factorization_existence (e : g * g' = 1) (M : sq_matrix n R) : g * (g' * M) = M := by rw [← mul_assoc, e, one_mul]
theorem A_triple_iterated_Ackermann (τ : R ≃+* R) (e : g * g' = 1) (h : spanning_communicator_condition H w (g' * g.map τ)) (j : ℕ) :
    ∀ a b, H.wt a ≠ (eval_grid_pair w ^ j) (H.wt b) → (g' * g.map (τ ^ j : R ≃+* R)) a b = 0 := by
  induction j with
  | zero => exact fun a b f => (matrix_eq_entrywise (mul_eq_one_comm.1 e) a b).trans (one_apply_ne fun z => f (by rw [z]; rfl))
  | succ j ih =>
    intro a b f
    rw [show g' * g.map (τ ^ (j + 1) : R ≃+* R) = g' * g.map τ * (g' * g.map (τ ^ j : R ≃+* R)).map τ by
      rw [Matrix.map_mul, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting τ e), pow_succ']; rfl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases k : H.wt c = (eval_grid_pair w ^ j) (H.wt b)
    · rw [h a c (by rw [k]; rwa [pow_succ'] at f), zero_mul]
    · rw [map_apply, ih c b k, map_zero, mul_zero]
theorem eliminate_unipotent_factors (γ : hypothesis_structure_nonzero_weights H R) {a b c : sq_matrix n R} (h : u ∈ p_adic_field_data H Λ ⊤ η) (h' : u' ∈ p_adic_field_data H Λ ⊤ η) (p : a ∈ G H (weight_ker_subgroup Λ η) ⊤)
    (q : b ∈ G H (weight_ker_subgroup Λ η) ⊤) (r : c ∈ G H (weight_ker_subgroup Λ η) ⊤) (t : R) (k : t • (a * u * b * u' * c) ∈ matrix_subring_image A) : t • (a * b * c) ∈ matrix_subring_image A := by
  obtain ⟨a1, a2, a3⟩ := inverse_in_group_G γ p
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := inverse_in_group_G γ (mul_mem p q)
  have s := G_subset (mul_mem (mul_mem p q) r)
  have := weight_support_mul (S'' := {v | v ⬝ᵥ η ≠ 0}) ((graded_piece_characterization γ).1 (mul_mem (conjugate_stability γ p a1 a2 h) (conjugate_stability γ (mul_mem p q) bound_iterated k_leq_R_bound h'))).2 s
    fun v f w f' => by simpa [add_dotProduct, (membership_characterization_root_group_frobenius.1 f').2] using f.2.ne'
  rw [sub_mul, one_mul, mul_assoc (a * u * _), mul_assoc (a * b * u'), lift_factorization_existence card_le_two_pow_T, mul_assoc (a * u), mul_assoc a b u',
    mul_assoc a _ c, lift_factorization_existence a3, ← mul_assoc, ← mul_assoc] at this
  refine mem_matrix_iff_entrywise.2 fun i j => (eq_or_ne ((H.wt i - H.wt j) ⬝ᵥ η) 0).elim (fun z => ?_) fun z => ?_
  · rw [Matrix.smul_apply, ← sub_eq_zero.1 (this i j (not_not.2 z))]
    exact mem_matrix_iff_entrywise.1 k i j
  · rw [Matrix.smul_apply, s i j fun f => z f.2, smul_zero]
    exact zero_mem _
theorem galois_equiv_iff (h : spanning_communicator_condition H w g) (e : g * g' = 1) (k : M ∈ approx_condition_A H R (differential_matrix_data μ')) (d : ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ) : filtration_structure_module_map_teichmuller_2.strict_weight_vanishing H μ (g' * M * g) :=
  fun i j f => Matrix.mul_apply.trans (Finset.sum_eq_zero fun b _ => by
    by_cases p : H.wt b = w (H.wt j)
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)) _
      by_cases q : H.wt i = w.symm (H.wt a)
      · refine mul_eq_zero_of_right _ (k a b fun z => f.not_ge ?_)
        rw [← d, ← d (H.wt i), q, w.apply_symm_apply, ← p, ← sub_nonneg, ← sub_dotProduct]
        exact z
      · rw [h.action_preserves_membership e i a q, zero_mul]
    · rw [h b j p, mul_zero])
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring K} {ϖ : Kˣ} {g g' b t : sq_matrix n K} (γ : conjunction_prop_special_vectors_and_weights H O.toSubring)
include γ
theorem decomposition_of_group_element (η) (h : g ∈ G H Λ ⊤) : ∃ u ∈ p_adic_field_data H Λ ⊤ η, ∃ m ∈ G H (weight_ker_subgroup Λ η) ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * m * k := by
  obtain ⟨ρ, a, b, -⟩ := γ.d.constant_direction_field.refine η
  obtain ⟨u, u1, t, t1, k, matrix_right_inverse, rfl⟩ := γ.d.Iwasawa_decomposition (fun i c _ => a i c) h
  obtain ⟨u, double_submodule_via_product, m, m1, rfl⟩ := (γ.map O.toSubring.subtype).d.tohypothesis_structure_nonzero_weights.weight_bound_under_orthogonality (Λ' := weight_ker_subgroup Λ η) (fun _ => membership_characterization_root_group_frobenius.1)
    (fun _ p q => membership_characterization_root_group_frobenius.2 ⟨p, q⟩) b u1
  exact ⟨u, double_submodule_via_product, _, mul_mem m1 (differential_order.torus_in_group_G t1), k, matrix_right_inverse, by rw [mul_assoc u]⟩
theorem normalizer_has_weight (h : g ∈ N H Λ O.toSubring) : ∃ w, spanning_communicator_condition H w g :=
  ((γ.map O.toSubring.subtype).d.normal_subgroup_in_torus ⟨G_monotone_in_A le_top h.1, h.2⟩).2.imp fun _ => And.left
variable (φ : discrete_valuation_structure_root_group_frobenius O ϖ)
include φ
theorem filter_mul_step (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hb : diophantine_valuation_approximation.parameter_conditions H Λ O.toSubring ϖ μ b) (h : g ∈ G H Λ ⊤)
    (k : g⁻¹ * b * g ∈ G H (weight_ker_subgroup Λ η) ⊤) : ∃ μ', hensel_lift_structure H (weight_ker_subgroup Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' ∧ (∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1) ∧
      ∃ s ∈ G H Λ O.toSubring, ∃ w, spanning_communicator_condition H w s ∧ ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ := by
  have δ := (γ.map O.toSubring.subtype).d.tohypothesis_structure_nonzero_weights
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := inverse_in_group_G δ h
  obtain ⟨u, u1, m, m1, y, one_le_y_x, e⟩ := decomposition_of_group_element γ η g1
  obtain ⟨u', double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := U_has_inverses δ u1
  obtain ⟨double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := inverse_in_group_G δ m1
  obtain ⟨y2, h_zero_set_cover, -⟩ := inverse_in_group_G δ one_le_y_x
  obtain ⟨μ', -, matrix_right_inverse, a1, matrix_left_inverse, a2, f⟩ := γ.d.exists_weight_diagonal_element φ (mul_mem (mul_mem double_poly_map k) m1)
  have le : ∀ {k}, k ∈ G H (weight_ker_subgroup Λ η) O.toSubring → k ∈ matrix_subring_image O.toSubring := mem_G_implies_smem γ
  have t1 : hensel_lift_structure H (weight_ker_subgroup Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' := by
    have := hensel_lift_structure.matrix_conjugate φ δ double_poly_map galois_division_valuation (((hensel_lift_structure.G (inverse_in_group_G δ a1).1).class_mul_same_e (.nat_poly_bound_growth_bound_predicates μ')).congruence_mul_left (.G (inverse_in_group_G δ a2).1))
    rwa [f, mul_assoc matrix_right_inverse⁻¹, mul_assoc _ matrix_left_inverse, (inverse_in_group_G δ a2).2.1, mul_one, lift_factorization_existence (inverse_in_group_G δ a1).2.2, mul_assoc m⁻¹, lift_factorization_existence ad_J_is_idempotent_cubed, mul_assoc _ m,
      ad_J_is_idempotent_cubed, mul_one] at this
  obtain ⟨c1, bound_iterated, c2, k_leq_R_bound, rfl⟩ := hb
  have t2 : ∀ i, -1 ≤ H.wt i ⬝ᵥ μ' := fun i => by
    have := mem_matrix_iff_entrywise.1 (eliminate_unipotent_factors (A := O.toSubring) δ double_submodule_via_product u1 (mul_mem (G_monotone_in_A le_top a1) double_poly_map) k (mul_mem m1 (G_monotone_in_A le_top a2)) ϖ.1 (by
      convert mul_mem (mul_mem (mul_mem (le a1) (mem_G_implies_smem γ (mul_mem one_le_y_x bound_iterated))) (show ϖ.1 • H.nat_poly_bound_growth_bound_predicates μ ϖ ∈ _ from mem_matrix_iff_entrywise.2 fun i j => by
        rw [graded_structure.nat_poly_bound_growth_bound_predicates, Matrix.smul_apply, diagonal_apply]
        split_ifs
        · rw [smul_eq_mul, ← Units.val_mul, ← _root_.zpow_one_add]
          exact (φ.pow _).2 (by have := abs_le.1 (c i); omega)
        · simp)) (mul_mem (mem_G_implies_smem γ (mul_mem k_leq_R_bound y2)) (le a2)) using 1
      have e' : ∀ M, g * (u * (m * M)) = y⁻¹ * M := fun M => by
        rw [← lift_factorization_existence g2 (y⁻¹ * M), e, mul_assoc, mul_assoc, lift_factorization_existence h_zero_set_cover]
      simp only [mul_assoc, e', mul_smul_comm, smul_mul_assoc]
      simp only [e, mul_assoc, lift_factorization_existence (mul_eq_one_comm.1 triple_product_of_t_minus_one_is_zero), lift_factorization_existence galois_division_valuation])) i i
    rw [mul_assoc matrix_right_inverse, ← mul_assoc _ m, mul_assoc matrix_right_inverse, ← f, graded_structure.nat_poly_bound_growth_bound_predicates, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      ← Units.val_mul, ← _root_.zpow_one_add, φ.pow] at this
    omega
  have sum_bounded_by_next_growth : ∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1 := fun i => abs_le.2 ⟨t2 i, by
    obtain ⟨j, e⟩ := weight_inverse_exists γ.d.constant_direction_field i
    have := t2 j
    rw [weight_dot_product_negation e] at this
    omega⟩
  obtain ⟨ω, one_le_I_one, one_le_two_pow_nat⟩ := approximation_extension_special_vectors_and_weights (Λ' := Λ) γ.d.constant_direction_field one_pos (q_difference_in_lattice φ γ (t1.mono fun _ a => a.1)
    (hensel_lift_structure.matrix_conjugate φ δ h g2 (((hensel_lift_structure.G bound_iterated).class_mul_same_e (.nat_poly_bound_growth_bound_predicates μ)).congruence_mul_left (.G k_leq_R_bound)))) (fun i a => ⟨sum_bounded_by_next_growth i, fun _ => a⟩) (fun i _ => c i) (by simp)
  obtain ⟨s, s1, w, s2, cancellation_mod_three⟩ := subgroup_element_extension γ.x one_le_I_one
  exact ⟨μ', t1, sum_bounded_by_next_growth, s, s1, w, s2, fun v => by rw [cancellation_mod_three, one_le_two_pow_nat]⟩
variable (τ : K →+* K) (i : ∀ a ∈ O.toSubring, τ a ∈ O.toSubring)
include i
theorem conjugation_by_automorphism_trivial_weight (f : Units.map τ ϖ = ϖ) (h : g ∈ G H Λ ⊤) (k : g⁻¹ * g.map τ ∈ G H (weight_ker_subgroup Λ η) ⊤) :
    hensel_lift_structure H (weight_ker_subgroup Λ η) O.toSubring ϖ (g⁻¹ * g.map τ) 0 := by
  have δ := (γ.map O.toSubring.subtype).d.tohypothesis_structure_nonzero_weights
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := inverse_in_group_G δ h
  obtain ⟨u, u1, m, m1, y, one_le_y_x, e⟩ := decomposition_of_group_element γ η g1
  obtain ⟨u', double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := U_has_inverses δ u1
  obtain ⟨double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := inverse_in_group_G δ m1
  obtain ⟨y2, h_zero_set_cover, -⟩ := inverse_in_group_G δ one_le_y_x
  have transfer_integral_closure := group_map_ring_hom_preserves_membership τ δ.two (A' := ⊤) (fun _ _ => trivial) m1
  obtain ⟨q, hq⟩ := hensel_lift_structure.ex φ m1
  have := (hq.congruence_mul_left (.G (γ.d.int (mul_mem (mul_mem double_poly_map k) transfer_integral_closure) (mem_matrix_iff_entrywise (A := O.toSubring).1 (by
    have := eliminate_unipotent_factors (A := O.toSubring) δ double_submodule_via_product (unit_group_map_ring_hom_preserves_membership τ δ.two u1) double_poly_map k transfer_integral_closure 1 (by
      convert mul_mem (mem_G_implies_smem γ one_le_y_x) (mem_G_implies_smem γ (group_map_ring_hom_preserves_membership τ δ.two i y2)) using 1
      rw [one_smul, ← lift_factorization_existence g2 y⁻¹, e]
      simp only [mul_assoc, h_zero_set_cover, mul_one, Matrix.map_mul, lift_factorization_existence (mul_eq_one_comm.1 triple_product_of_t_minus_one_is_zero), lift_factorization_existence galois_division_valuation])
    rwa [one_smul] at this))))).mul ((f ▸ hq.map τ δ.two i).action_preserves_membership δ (map_one_eq_one_congruence_adic_lifting τ ad_J_is_idempotent_cubed))
  rwa [add_neg_cancel, mul_assoc, mul_assoc, map_one_eq_one_congruence_adic_lifting τ ad_J_is_idempotent_cubed, mul_one, lift_factorization_existence ad_J_is_idempotent_cubed] at this
theorem inv_sq {u : Kˣ} (a : u ∈ O.toSubring.toSubmonoid.units) (f : Units.map τ ϖ = u * ϖ) (e : g * g' = 1) (c : b.map τ = b)
    (h : g' * g.map τ ∈ G H Λ O.toSubring) (m : spanning_communicator_condition H w (g' * g.map τ)) (ht : t ∈ T H O.toSubring)
    (d : g' * b * g = t * H.nat_poly_bound_growth_bound_predicates η ϖ) (v) : w v ⬝ᵥ η = v ⬝ᵥ η := by
  have δ := (γ.map O.toSubring.subtype).d.tohypothesis_structure_nonzero_weights
  obtain ⟨η', d'⟩ := dual_rep w η
  obtain ⟨t', t1, t2⟩ := differential_order.T_has_inverses ht
  obtain ⟨h1, h2, -⟩ := inverse_in_group_G δ h
  have k := congrArg (fun M => t' * (g' * g.map τ * M.map τ * H.nat_poly_bound_growth_bound_predicates (-η) ϖ)) d
  simp only [Matrix.map_mul, c] at k
  rw [show (H.nat_poly_bound_growth_bound_predicates η ϖ).map τ = _ from phi_map_matrix_commutes τ η ϖ, f, ← group_element_mul, mul_assoc (g'.map τ), mul_assoc g', lift_factorization_existence (map_one_eq_one_congruence_adic_lifting τ e), ← lift_factorization_existence e (g.map τ),
    ← mul_assoc b, ← mul_assoc g', ← mul_assoc g', d, lift_factorization_existence e, mul_assoc, m.nat_poly_bound_growth_bound_predicates (μ := -η') fun v => by
      rw [dotProduct_neg, dotProduct_neg, d'], mul_assoc t, lift_factorization_existence (mul_eq_one_comm.1 t2), ← mul_assoc, add_apply_2] at k
  simp only [mul_assoc, mul_inverse_eq_one, mul_one] at k
  have := eq_smul_up_at_zero φ γ.d.constant_direction_field (q := η + -η') fun j => by
    have := differential_order.G_entries_in_A γ.d.two (mul_mem (mul_mem (differential_order.torus_in_group_G t1) (mul_mem h (differential_order.torus_in_group_G (mul_mem (T_map_subring τ i ht) (unit_action_in_T η a.1 a.2))))) h1) j j
    rwa [mul_assoc g', ← k, mul_assoc, h2, mul_one, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_apply_eq] at this
  rw [← d' v, add_neg_eq_zero.1 this]
end
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
