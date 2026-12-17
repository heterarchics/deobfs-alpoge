import Proofs.invertible_pair_descends
import Proofs.root_group_unit_factorization
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {ν ν' nu_prime μ ρ : Fin l → ℤ} {Λ Λ' : lie_algebra_basis_structure l} {g g' : sq_matrix n R}

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem ring_hom_preserves_U_membership (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H ⊤ Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  (upper_monotone_in_level fun i a b c _ => Submonoid.mem_comap.2 (map_x_component φ h2 i c ▸ root_elem_in_unipotent a b trivial) : _ ≤ (U H ⊤ Ψ).comap φ.mapMatrix) h
theorem map_matrix_preserves_torus (h : g ∈ T H ⊤) : φ.mapMatrix g ∈ T H ⊤ :=
  (t_upper_bound fun ν u _ _ => Submonoid.mem_comap.2 (phi_map_matrix_commutes φ ν u ▸ unit_action_in_T ν trivial trivial) : _ ≤ (T H ⊤).comap φ.mapMatrix) h
theorem ring_hom_commutes_with_F (h2 : IsUnit (2 : R)) (s) (a : vec_2 n R) : φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_x_component _ h2 i _)
theorem unit_separated_ring.unipotent_submonoid_membership (γ : unit_separated_ring H R) {M : Submonoid (sq_matrix n R)} (hx : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ρ → ∀ a, φ a = 0 → x H i a ∈ M)
    (hg : g ∈ p_adic_field_data H Λ ⊤ ρ) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  classical
  have nd := (Finset.univ.filter fun i => H.wt i ∈ tower_10_pow_100 Λ ρ 0).nodup_toList
  have hs : ∀ i, i ∈ (Finset.univ.filter fun i => H.wt i ∈ tower_10_pow_100 Λ ρ 0).toList ↔ H.wt i ∈ tower_10_pow_100 Λ ρ 0 := by simp
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.mem_open_map_mul (differential_order.cone_closed_under_addition_root_group_frobenius Λ) nd hs (γ.up_positive_definite_criterion.1 hg)
  have := ((γ.map φ).mem_open_map_mul (differential_order.cone_closed_under_addition_root_group_frobenius Λ) nd hs (one_mem _)).unique (y₁ := fun i => φ (a i)) (y₂ := 0)
    ⟨fun i b => by simp [a1 i b], h1.symm.trans (ring_hom_commutes_with_F φ γ.two _ a)⟩ ⟨fun _ _ => rfl, by simp [F, x_at_zero_is_one]⟩
  exact differential_order.filtration_element_in_submonoid fun i b => hx i ((hs i).1 b).1 ((hs i).1 b).2 _ (congrFun this i)
end
theorem hypothesis_structure_nonzero_weights.trivial_intersection (γ : hypothesis_structure_nonzero_weights H R) (hg : g ∈ p_adic_field_data H Λ ⊤ ρ) (h : g ∈ approx_condition_A H R (differential_matrix_data (-ρ))) : g = 1 :=
  sub_eq_zero.1 (projection_zero_index (γ.up_positive_definite_criterion.1 hg).2 (sub_mem h (diagonal_mem_unipotent_submonoid (zero_mem (differential_matrix_data (-ρ))) _)) fun v a b => by
    have : 0 ≤ v ⬝ᵥ -ρ := b
    have := a.2
    rw [dotProduct_neg] at *; omega)
theorem hypothesis_structure_nonzero_weights.triangular_decomposition_triviality (γ : hypothesis_structure_nonzero_weights H R) {u t v : sq_matrix n R} (hu : u ∈ p_adic_field_data H Λ ⊤ (-ρ)) (ht : t ∈ T H ⊤) (boolean_component_weight : v ∈ p_adic_field_data H Λ ⊤ ρ) (e : u * t * v = 1) :
    u = 1 ∧ t = 1 ∧ v = 1 := by
  obtain ⟨v', v1, v2, -⟩ := γ.U_has_inverses boolean_component_weight
  have e1 : u * t = v' := by rw [← mul_one (u * t), ← v2, ← mul_assoc, e, one_mul]
  obtain rfl := γ.trivial_intersection v1 (e1 ▸ weight_support_mul (γ.mem_unipotent_of_mem_congruous hu) (torus_le_unipotent_submonoid (differential_matrix_data (-ρ)) ht).2 fun _ a _ b => add_mem a b)
  obtain ⟨t', t1, t2, -⟩ := T_has_inverses ht
  obtain rfl := γ.trivial_intersection hu (left_inv_eq_right_inv e1 t2 ▸ (torus_le_unipotent_submonoid _ t1).2)
  exact ⟨rfl, by rwa [one_mul] at e1, by rwa [mul_one] at v2⟩
variable (H Λ) in
def compatible_data (ν ν' : Fin l → ℤ) : Prop := ∃ ω ∈ transform_submonoid H Λ, ∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν
theorem compatible_data.symm (h : compatible_data H Λ ν ν') : compatible_data H Λ ν' ν :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := submonoid_le_normalizer a; ⟨ω, c, fun v => (b _).symm.trans (congrArg (· ⬝ᵥ ν') (LinearMap.congr_fun d v))⟩
theorem compatible_data.trans (h : compatible_data H Λ ν ν') (h' : compatible_data H Λ ν' nu_prime) : compatible_data H Λ ν nu_prime :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem c a, fun v => (d _).trans (b v)⟩
theorem power_monotonicity_test_function_smoothness (h : Λ ≤ Λ') : transform_submonoid H Λ ≤ transform_submonoid H Λ' := Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, h s, e⟩
theorem additive_map_on_field_extension (ω : commutant_of_J l) (ν) : ∃ ν', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ ν' := ⟨fun k => ω (Pi.single k 1) ⬝ᵥ ν, fun v => by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]⟩
theorem Std.affine_set (σ : Std H) (Λ ρ ν) : ∃ ν', compatible_data H Λ ν' ν ∧ ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ v ⬝ᵥ ν' :=
  let ⟨ω, a, b⟩ := σ.exists_nonneg_weight_vector Λ ρ ν; let ⟨ν', c⟩ := additive_map_on_field_extension ω ν; ⟨ν', ⟨ω, a, c⟩, fun v p => c v ▸ b v p⟩
theorem Std.std_inner_product_transfer (σ : Std H) (h : compatible_data H Λ ν ν') {p : ℤ → Prop} (e : ∀ i, p (H.wt i ⬝ᵥ ν')) (i) : p (H.wt i ⬝ᵥ ν) := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨j, f⟩ := (σ.submonoid_element_properties a).1 _ ⟨i, rfl⟩
  rw [← b, ← f]; exact e j
theorem Std.std_inner_product_bound_transfer (σ : Std H) {μ μ'} (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (m' : ∀ i, H.wt i ⬝ᵥ μ' ≤ 1) (h : compatible_data H Λ (ν - μ) (ν - μ')) :
    compatible_data H (weight_ker_subgroup Λ ν) μ μ' := by
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  have k : ∀ {μ}, (∀ i, H.wt i ⬝ᵥ μ ≤ 1) → ∃ η, compatible_data H (weight_ker_subgroup Λ ν) η μ ∧ compatible_data H Λ (ν - η) (ν - μ) ∧ ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ v ⬝ᵥ (ν - η) := fun {μ} m => by
    obtain ⟨ω, a, b⟩ := σ.exists_nonneg_weight_vector (weight_ker_subgroup Λ ν) ρ (-μ)
    obtain ⟨η, c⟩ := additive_map_on_field_extension ω μ
    refine ⟨η, ⟨ω, a, c⟩, ⟨ω, power_monotonicity_test_function_smoothness inf_le_left a, fun v => ?_⟩, ?_⟩
    · rw [dotProduct_sub, dotProduct_sub, c, sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (differential_order.membership_characterization_root_group_frobenius.1 ((σ.submonoid_element_properties a).2 v)).2)]
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    have := fun z => b _ ⟨⟨i, rfl⟩, differential_order.membership_characterization_root_group_frobenius.2 ⟨p, z⟩, q⟩
    have := r2 i q
    have := σ.std_inner_product_transfer (p := (· ≤ 1)) ⟨ω, a, c⟩ m i
    simp only [dotProduct_neg, dotProduct_sub, c] at *
    omega
  obtain ⟨η, a1, a2, a3⟩ := k m
  obtain ⟨η', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := k m'
  obtain ⟨ω, c, d⟩ := a2.trans (h.trans k_leq_R_bound.symm)
  obtain rfl := sub_right_injective (σ.dot_product_determines_vector (fun a b _ => r1 a b) a3 card_le_two_pow_T c d)
  exact a1.symm.trans bound_iterated
theorem unit_separated_ring.subring_equiv_conjugation {A : Subring R} (γ : unit_separated_ring H A) (h : compatible_data H Λ ν ν') : ∃ s ∈ G H Λ A, ∀ u, s * H.nat_poly_bound_growth_bound_predicates ν u = H.nat_poly_bound_growth_bound_predicates ν' u * s := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨s, s1, w, s2, rfl⟩ := γ.linear_map_lift_to_group_element a
  exact ⟨_, differential_order.G_map_ring_hom γ.two s1, (map_preserves_algebraic_group_decomposition_5 A.subtype s2).nat_poly_bound_growth_bound_predicates b⟩

variable (γ : unit_separated_ring H R) (δ : graded_hopf_algebra_structure H R)
include γ δ
theorem unit_separated_ring.equiv_extension_pointwise_iff {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Submonoid (sq_matrix n R)}
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a, φ a = 0 → x H i a ∈ M) (ht : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ M)
    (hg : g ∈ G H Λ ⊤) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  obtain ⟨g', g1, g2, -⟩ := γ.G_has_inverses hg
  obtain ⟨u, a, t, b, v, c, rfl⟩ := γ.div_nat_map δ φ (fun a b => differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) γ.constant_direction_field a b trivial) (γ.group_G_le_weight_submonoid hg).1 g2 (γ.group_G_le_weight_submonoid hg).2 (γ.group_G_le_weight_submonoid g1).2 h1
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := (γ.map φ).triangular_decomposition_triviality (ring_hom_preserves_U_membership φ γ.two a) (map_matrix_preserves_torus φ b) (ring_hom_preserves_U_membership φ γ.two c) (by rwa [← map_mul, ← map_mul])
  exact mul_mem (mul_mem (γ.unipotent_submonoid_membership φ (fun i p q => hx i (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero q.ne') p) a e1) (ht t b e2))
    (γ.unipotent_submonoid_membership φ (fun i p q => hx i (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero q.ne') p) c g_inverse_lipschitz)
theorem unit_separated_ring.surjective_local_hom_congruence_bound {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (sj : Function.Surjective φ) :
    cross_ratio_def H R' Λ ≤ (cross_ratio_def H R Λ).map φ.mapMatrix := by
  rintro g ⟨a, w, b, c⟩
  obtain ⟨s, s1, w', s2, cancellation_mod_three⟩ := γ.linear_map_lift_to_group_element c
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun cancellation_mod_three)
  obtain ⟨t, ht, rfl⟩ := (δ.map φ).ratio_in_torus ((γ.map φ).map (Subring.topEquiv (R := R')).symm.toRingHom).two a (map_matrix_preserves_group φ γ.two s1) b (map_preserves_algebraic_group_decomposition_5 φ s2)
  exact mul_mem ⟨s, ⟨s1, _, s2, c⟩, rfl⟩ (Submonoid.monotone_map torus_le_submonoid (torus_le_image_under_local_hom φ sj ht))
theorem unit_separated_ring.local_ring_group_factorization [IsLocalRing R] (hμ : PerfectoidData H Λ μ) (hν : PerfectoidData H Λ ν) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ s ∈ cross_ratio_def H R Λ, ∃ y ∈ G H Λ ⊤,
    ∃ v ∈ p_adic_field_data H Λ ⊤ ν, (IsLocalRing.residue R).mapMatrix y = 1 ∧ g = u * s * y * v := by
  have sj := IsLocalRing.residue_surjective (R := R)
  obtain ⟨u, u1, s, s1, v, v1, e⟩ := (γ.map (IsLocalRing.residue R)).bruhat_decomposition_gauss hμ hν (map_matrix_preserves_group (IsLocalRing.residue R) γ.two hg)
  replace u1 := unipotent_le_image_under_map _ γ.two sj u1
  replace v1 := unipotent_le_image_under_map _ γ.two sj v1
  replace s1 := γ.surjective_local_hom_congruence_bound δ _ sj s1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨s, s1, rfl⟩ := s1
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := γ.G_has_inverses (mul_mem (mem_G_of_mem_G_prime u1) s1.1)
  obtain ⟨v', v2, v3, bound_g_by_beta_J⟩ := γ.G_has_inverses (mem_G_of_mem_G_prime v1)
  refine ⟨u, u1, s, s1, _, mul_mem (mul_mem t1 hg) v2, v, v1, ?_, by rw [mul_assoc, mul_assoc _ v', bound_g_by_beta_J, mul_one, ← mul_assoc, t2, one_mul]⟩
  rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [← mul_assoc, sum_bounded_by_next_growth, one_mul, v3, map_one]

end almost_complex_lattice_automorphic.algebraic_group_decomposition
