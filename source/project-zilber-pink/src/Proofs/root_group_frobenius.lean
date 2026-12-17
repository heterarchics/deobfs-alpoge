import Proofs.flat_polynomial_congruence
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

theorem nilpotent_perturbation_identity {B : Type} [Ring B] [Algebra R B] {p : ℕ} (hp : p.Prime) (reduction_coordinate_height_dichotomy : 6 ≤ p) {ε : R} (e1 : ε * ε = 0) (e2 : p * ε = 0) {N : B}
    (h : N ^ 3 = 0) (Y : B) : (N + ε • Y + 1) ^ p = (N + 1) ^ p := by
  have k : ∀ m : ℕ, ∃ W, (N + ε • Y) ^ m = N ^ m + ε • W := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨W, e⟩ := ih
      exact ⟨N ^ m * Y + W * (N + ε • Y), by rw [pow_succ, e, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← pow_succ, add_assoc, ← smul_add]⟩
  rw [(Commute.one_right _).add_pow, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [one_pow, mul_one, mul_one]
  by_cases m0 : m = 0
  · rw [m0, pow_zero, pow_zero]
  by_cases m1 : m < p
  · obtain ⟨W, e⟩ := k m
    obtain ⟨c, f⟩ := hp.dvd_choose_self m0 m1
    rw [e, add_mul, ← nsmul_eq_mul' (ε • W), ← smul_assoc, nsmul_eq_mul, f, Nat.cast_mul (α := R), mul_right_comm, e2, zero_mul, zero_smul,
      add_zero]
  · obtain ⟨W, e⟩ := k 3
    rw [pow_eq_zero_of_le (by omega) h, pow_eq_zero_of_le (show 3 + 3 ≤ m by omega) (by
      rw [pow_add, e, h, zero_add, smul_mul_smul_comm, e1, zero_smul])]
theorem root_group_power_rule (γ : hypothesis_structure_nonzero_weights H R) (hi : H.wt i ≠ 0) (a : R) (k : ℕ) : x H i a ^ k = x H i (k * a) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, x_at_zero_is_one]
  | succ k ih => rw [pow_succ, ih, γ.x_function_additive_in_second_arg hi, Nat.cast_succ, add_mul, one_mul]
theorem root_group_unipotent_cubed (γ : hypothesis_structure_nonzero_weights H R) (hi : H.wt i ≠ 0) (a : R) : (x H i a - 1) ^ 3 = 0 := by
  rw [show x H i a - 1 = ad H.L R (Pi.single i 1) * (a • 1 + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1)) by
    rw [x, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_two, add_assoc, add_sub_cancel_left],
    (((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right _)).mul_pow, γ.uniform_ball i hi, zero_mul]
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') {S : Submonoid (sq_matrix n R)}
theorem map_matrix_preserves_torus (h : g ∈ T H A) : φ.mapMatrix g ∈ T H ⊤ :=
  t_upper_bound (M := (T H ⊤).comap φ.mapMatrix) (fun ν u _ _ => show φ.mapMatrix _ ∈ _ from phi_map_matrix_commutes (H := H) φ ν u ▸ mem_T ν _) h
theorem graded_hopf_algebra_structure.kernel_membership_via_root_groups (γ : graded_hopf_algebra_structure H R) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S) (h : g ∈ p_adic_field_data H Λ ⊤ ν) (e : φ.mapMatrix g = 1) :
    g ∈ S := by
  obtain ⟨s, nd, -, hs⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ ν 0)
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.tohypothesis_structure_nonzero_weights.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs ((graded_piece_characterization γ.tohypothesis_structure_nonzero_weights).1 h)
  rw [ring_hom_commutes_with_F _ γ.two] at e
  have := ((γ.map φ).tohypothesis_structure_nonzero_weights.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs (one_mem _)).unique ⟨fun i p => by rw [a1 i p, map_zero], e.symm⟩ ⟨fun _ _ => rfl, (B_F_zero_is_zero s).symm⟩
  exact filtration_element_in_submonoid fun i p => k i _ (filtration_element_nonzero_algebraic_group_decomposition ((hs i).1 p)) ((hs i).1 p).1 (congrFun this i)
theorem graded_hopf_algebra_structure.equiv_extension_pointwise_iff [IsLocalRing R] [Nontrivial R'] (γ : graded_hopf_algebra_structure H R) (tower_one_lower_bound : lead_unit_factorization_property H R Λ) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S)
    (t : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ S) (h : g ∈ G H Λ ⊤) (e : φ.mapMatrix g = 1) : g ∈ S := by
  have γ' := γ.map φ
  obtain ⟨g', -, f⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights h
  obtain ⟨u, a1, u', a2, m, a3, rfl⟩ := tower_one_lower_bound 1 g h (lead_unit_from_inverse_and_weight f fun a b c z => (z.map φ).ne_zero
    ((matrix_eq_entrywise e a b).trans (one_apply_ne fun y => by simp [y] at c)))
  have a_le_t_minus_invR_times_J_with_Q := mem_G_implies_mem_T (all_ones_satisfies_weight_condition γ.constant_direction_field) a3
  have bound_iterated : φ.mapMatrix u ∈ p_adic_field_data H Λ ⊤ (-1) := ring_hom_preserves_U_membership φ γ.two a1
  have k_leq_R_bound : φ.mapMatrix u' ∈ p_adic_field_data H Λ ⊤ 1 := ring_hom_preserves_U_membership φ γ.two a2
  obtain ⟨v, v1, v2⟩ := U_has_inverses γ'.tohypothesis_structure_nonzero_weights bound_iterated
  rw [map_mul, map_mul, mul_assoc] at e
  have e1 : v * 1 = φ.mapMatrix m * φ.mapMatrix u' := by rw [← e, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul]
  have e2 := γ'.joint_condition_transfer one_in_subgroup (by rw [one_mul, mul_one, good_pair_structure_is_idempotent]) (torus_in_group_G (map_matrix_preserves_torus φ a_le_t_minus_invR_times_J_with_Q)) (torus_weight_shifted_refl (map_matrix_preserves_torus φ a_le_t_minus_invR_times_J_with_Q)) v1 k_leq_R_bound e1
  rw [← e2, mul_one, one_mul] at e1
  have g_inverse_lipschitz := trivial_intersection_of_conjugates γ'.tohypothesis_structure_nonzero_weights k_leq_R_bound (e1 ▸ v1)
  rw [← e2, g_inverse_lipschitz, mul_one, mul_one] at e
  exact mul_mem (mul_mem (γ.kernel_membership_via_root_groups φ k a1 e) (t m a_le_t_minus_invR_times_J_with_Q e2.symm)) (γ.kernel_membership_via_root_groups φ k a2 g_inverse_lipschitz)
end
theorem congruence_iff_mod_reduction {I : Ideal R} : comparison_condition I g g' ↔ (Ideal.Quotient.mk I).mapMatrix g = (Ideal.Quotient.mk I).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (matrix_eq_entrywise h a b)⟩
theorem frobenius_map_matrix_power (γ : graded_hopf_algebra_structure H R) {R' : Type} [CommRing R'] (ψ : R →+* R') {p : ℕ} (hp : p.Prime) (reduction_coordinate_height_dichotomy : 6 ≤ p) {ε a : R} (e1 : ψ ε * ψ ε = 0)
    (e2 : p * ψ ε = 0) (hi : H.wt i ≠ 0) (h : comparison_condition (Ideal.span {ε}) (x H i a) g) : ψ.mapMatrix (g ^ p) = ψ.mapMatrix (x H i (p * a)) := by
  choose Y hY using fun a b => Ideal.mem_span_singleton.1 (h a b)
  have e : ψ.mapMatrix g = x H i (ψ a) - 1 + ψ ε • ψ.mapMatrix (-of Y) + 1 := by
    rw [add_right_comm, sub_add_cancel, ← map_x_component ψ γ.two]
    ext b c
    show ψ (g b c) = ψ (x H i a b c) + ψ ε * ψ (-Y b c)
    rw [← map_mul, ← map_add, mul_neg, ← hY, Matrix.sub_apply]
    congr 1; ring
  rw [map_pow, e, nilpotent_perturbation_identity hp reduction_coordinate_height_dichotomy e1 e2 (root_group_unipotent_cubed (γ.map ψ).tohypothesis_structure_nonzero_weights hi _), sub_add_cancel, ← map_x_component ψ γ.two, ← map_pow, root_group_power_rule γ.tohypothesis_structure_nonzero_weights hi]
theorem graded_hopf_algebra_structure.congruence_lift_step [IsLocalRing R] (γ : graded_hopf_algebra_structure H R) (tower_one_lower_bound : lead_unit_factorization_property H R Λ) {p : ℕ} (hp : p.Prime) (reduction_coordinate_height_dichotomy : 6 ≤ p) (nu : ¬IsUnit (p : R))
    {S : Submonoid (sq_matrix n R)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (j : ℕ)
    (h : ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, comparison_condition (Ideal.span {(p : R) ^ (j + 1)}) g s) (hg : g ∈ G H Λ ⊤) :
    ∃ s ∈ S, comparison_condition (Ideal.span {(p : R) ^ (j + 1 + 1)}) g s := by
  obtain ⟨s, s1, s2⟩ := h g hg
  obtain ⟨s', cancellation_mod_three, existence_bound_nat_param⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights (h1 s1)
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun z =>
    nu ((isUnit_pow_iff j.succ_ne_zero).1 (Ideal.span_singleton_eq_top.1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1 + 1)}) := ⟨_, rfl⟩
  have z : (p : R ⧸ _) * ψ ((p : R) ^ (j + 1)) = 0 := by
    rw [← map_natCast ψ, ← map_mul, ← pow_succ', hψ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  suffices key : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1)}) a = 0 →
      x H i a ∈ (S.map ψ.mapMatrix).comap ψ.mapMatrix by
    obtain ⟨r, r1, r2⟩ := γ.equiv_extension_pointwise_iff _ tower_one_lower_bound key (fun t a _ => ⟨t, h2 a, rfl⟩) (mul_mem cancellation_mod_three hg) (by
      rw [map_mul, congruence_iff_mod_reduction.1 s2, ← map_mul, mul_eq_one_comm.1 existence_bound_nat_param, map_one])
    exact ⟨_, mul_mem s1 r1, congruence_iff_mod_reduction.2 (by rw [← hψ, map_mul, r2, ← map_mul, ← mul_assoc, existence_bound_nat_param, one_mul])⟩
  intro i a p1 p2 two_pow_le_ack_three
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 two_pow_le_ack_three)
  obtain ⟨r, r1, r2⟩ := h _ (root_elem_in_group_G (a := p ^ j * b) p1 p2 trivial)
  refine ⟨r ^ p, pow_mem r1 p, (frobenius_map_matrix_power γ ψ hp reduction_coordinate_height_dichotomy ?_ z p1 r2).trans (congrArg (fun a => ψ.mapMatrix (x H i a)) (by ring))⟩
  have : ψ ((p : R) ^ (j + 1)) = ψ ((p : R) ^ j) * p := by rw [← map_natCast ψ p, ← map_mul]; exact congrArg ψ (pow_succ _ _)
  exact (congrArg (· * _) this).trans ((mul_assoc _ _ _).trans (mul_eq_zero_of_right _ z))

theorem sigma_tends_to_limit_along_density_zero_filter (tower_one_lower_bound : prime_field_extension) : realization_and_frame_condition := fun n l H σ => by
  obtain ⟨c, hc⟩ := projection_inequality_from_dimension_bound tower_one_lower_bound σ
  refine ⟨c + 5, by omega, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, comparison_condition (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.congruence_lift_step (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
