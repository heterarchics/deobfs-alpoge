import Proofs.graded_weight_decomposition
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing Polynomial
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation)
variable {n l : ℕ} {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {ν : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : bounded_degree_condition_witness_weighted_valuation p ε K F)
variable (H) in
def indicator_vec (m : ℕ → Fin l → ℤ) (a : Fin n) : F[X] := ∏ i ∈ Finset.range ε, (X - C (twist_unit E i).1) ^ (1 + H.wt a ⬝ᵥ m i).toNat
theorem eval_pair_in (P : E.W[X]) : P.eval₂ (ring_homomorphism_composition_special_vectors_and_weights E) E.v ∈ E.O.toSubring := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((E.int _).2 (P.coeff i).2) (pow_mem (monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).mem i)
variable {k ϱ bound_3 : sq_matrix n F} {w : integer_vector_equiv l} {m : ℕ → Fin l → ℤ} (e : ϱ * bound_3 = 1) (hw : spanning_communicator_condition H w (bound_3 * ϱ.map E.τ))
  (γ : conjunction_prop_special_vectors_and_weights H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (h_kernel_cond : ϱ = H.nat_poly_bound_growth_bound_predicates ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (double_poly_map : m ε = m 0) (ad_J_is_idempotent_cubed : ∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1)
  (galois_division_valuation : ∀ a, H.wt a ∈ Λ → H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i = 0) (hp : 2 * ε < p)
include e hw γ hν hk h_kernel_cond m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation hp
theorem zeta_ratio_in_subring_gen : ϱ.map C * diagonal (indicator_vec H E m) * bound_3.map C ∈ matrix_subring_image (mapRingHom (ring_homomorphism_composition_special_vectors_and_weights E)).range := by
  have three_way_shifted_sum : ∀ i a, H.wt a ⬝ᵥ m i = -1 ∨ H.wt a ⬝ᵥ m i = 0 ∨ H.wt a ⬝ᵥ m i = 1 := fun i a => by
    have := abs_le.1 (ad_J_is_idempotent_cubed i a)
    omega
  have cs : ∀ c ∈ (ring_homomorphism_composition_special_vectors_and_weights E).range, ∀ y, matrix_conjugate e y ∈ matrix_subring_image (ring_homomorphism_composition_special_vectors_and_weights E).range → matrix_conjugate e (c • y) ∈ matrix_subring_image (ring_homomorphism_composition_special_vectors_and_weights E).range := fun c a y b => by
    convert smem_smul_mem_smem a b using 1
    show ϱ * _ * bound_3 = c • (ϱ * _ * bound_3)
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have N := hensel_lift_nilpotent ((matrix_subring_image (ring_homomorphism_composition_special_vectors_and_weights E).range).comap (matrix_conjugate e))
    (fun (s : Fin ε × Fin 2) a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (twist_unit E s.1).1 else 0) (fun j => by
      convert (add_mem (cs _ (tau_fixed_element_in_range E (a := ∑ i ∈ Finset.range ε, (twist_unit E i).1 ^ (j + 1)) (r := 0) (by
        simp only [map_sum, map_pow, tau_maps_twist_unit]
        exact periodic_rewrite (fun i => (twist_unit E i).1 ^ (j + 1)) (by rw [twist_unit_eps_periodic])) (by
          rw [zpow_zero, Units.val_one, mul_one]
          exact sum_mem fun i _ => pow_mem (mul_mem (pow_mem (zeta_is_unit_special_vectors_and_weights E) i).1 (monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).mem) _) (origin_point E)) 1
        (map_one (matrix_conjugate e) ▸ one_mem _)) (intertwining_smul E e hw γ hν hk h_kernel_cond m1 double_poly_map j) : _ + _ ∈ (matrix_subring_image (ring_homomorphism_composition_special_vectors_and_weights E).range).comap (matrix_conjugate e)) using 1
      funext a
      simp only [Finset.sum_apply, Pi.pow_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rcases three_way_shifted_sum i a with h | h | h <;> simp [h]) fun N triangular_action_conditions height_bound_implications y h => by
    obtain ⟨c, hc⟩ := (distance_bound_for_approximants_probabilistic_independence_bounds E (N := N) (Nat.coprime_of_lt_prime triangular_action_conditions.ne' (by
      simp only [Fintype.card_prod, Fintype.card_fin] at height_bound_implications; omega) E.laurent_quotient_is_power_series.2.2.2.2.1).symm).exists_left_inv
    have := cs _ ⟨c, rfl⟩ _ h
    rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← map_natCast (ring_homomorphism_composition_special_vectors_and_weights E), ← map_mul,
      show (c * N : E.W) = 1 from hc, map_one, one_smul] at this
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin n → ℕ, (∀ a, (δ a : ℤ) = ε - H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i) ∧ ∀ a j,
      (∏ s : Fin ε × Fin 2, (X - C fun a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (twist_unit E s.1).1 else 0)).coeff (j + δ a) a =
        (indicator_vec H E m a).coeff j := by
    refine ⟨fun a => ∑ i ∈ Finset.range ε, (1 - H.wt a ⬝ᵥ m i).toNat, fun a => ?_, fun a j => ?_⟩
    · rw [Nat.cast_sum, dotProduct_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (ad_J_is_idempotent_cubed i a)).2)]
      simp
    refine (coeff_map (Pi.evalRingHom (fun _ => F) a) _).symm.trans (Eq.trans (congrArg (coeff · _) ?_) (coeff_X_pow_mul _ _ _))
    rw [indicator_vec, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Polynomial.map_prod, Fintype.prod_prod_type,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by rcases three_way_shifted_sum i a with h | h | h <;> simp [h, sq, mul_comm]
  refine mem_matrix_iff_entrywise.2 fun a b => (lifts_iff_coeff_lifts _).2 fun j => ?_
  convert mem_matrix_iff_entrywise.1 (N (j + δ a)) a b using 1
  show _ ↔ (ϱ * _ * bound_3) a b ∈ Set.range (ring_homomorphism_composition_special_vectors_and_weights E)
  rw [Matrix.mul_apply, Matrix.mul_apply, finset_sum_coeff]
  refine iff_of_eq (congrArg (· ∈ _) (Finset.sum_congr rfl fun c _ => ?_))
  rw [mul_diagonal, mul_diagonal, map_apply, map_apply, coeff_mul_C, coeff_C_mul]
  obtain z | z := eq_or_ne (ϱ a c) 0
  · simp only [z, zero_mul]
  rw [← d2, show δ a = δ c from Int.natCast_inj.1 (by
    rw [d1, d1, sub_right_inj, ← sub_eq_zero, ← sub_dotProduct]
    exact (membership_characterization_root_group_frobenius.1 (by_contra fun f => z (G_subset (h_kernel_cond ▸ mul_mem (differential_order.torus_in_group_G (mem_T _ _))
      (G_monotone_in_A le_top (G_mono hk fun i a => membership_characterization_root_group_frobenius.2 ⟨a, galois_division_valuation i a⟩))) a c f))).2)]
theorem count_in_set : ∃ t ∈ G H Λ (⊤ : Subring K), t.map E.ι = ϱ * diagonal_torus_element_root_group_frobenius H (trace_norm_weight E m) * bound_3 ∧ ∃ k₀ ∈ G H Λ E.W.toSubring,
    t * k₀ * H.nat_poly_bound_growth_bound_predicates (-m 0) E.ϖ ∈ G H Λ E.W.toSubring ∧ ∃ y ∈ G H Λ E.O.toSubring, transfer_structure_embedding_tower_proportionality E.O.toSubring E.v y (k₀.map E.ι) ∧
      bound_3 * y ∈ approx_condition_A H F (differential_matrix_data (m 0)) := by
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  have std_basis_exists : conjunction_prop_special_vectors_and_weights H E.W := γ
  have two := (std_basis_exists.map C).d.two
  have r1 : ϱ ∈ G H Λ ⊤ := h_kernel_cond ▸ mul_mem (differential_order.torus_in_group_G (mem_T _ _)) (G_monotone_in_A le_top hk)
  have r2 : bound_3 ∈ G H Λ ⊤ := (G_has_inverses set_matrix_gamma r1).elim fun _ h => left_inv_eq_right_inv (mul_eq_one_comm.1 h.2) e ▸ h.1
  obtain ⟨t, ht⟩ := bounded_of_succ E (tau_invariant E e hw (f := fun v => (prod_pow_units (trace_norm_weight E m) v).1) fun v => by
    rw [of_product_formula, of_product_formula, ← shift (fun i => (-twist_unit E i) ^ (w v ⬝ᵥ m i)) (by rw [double_poly_map, twist_unit_eps_periodic])]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg, tau_maps_twist_unit, m1])
  replace ht : t.map E.ι = ϱ * diagonal_torus_element_root_group_frobenius H (trace_norm_weight E m) * bound_3 := ht
  have t1 := main_height_and_denominator_result (unit_inverse_in_group E γ) E.ι (ht ▸ mul_mem (mul_mem r1 (differential_order.torus_in_group_G (diagonal_in_full_torus _))) r2)
  obtain ⟨y, one_le_y_x, y2⟩ : ∃ y ∈ U H E.O.toSubring Λ, bound_3 * y ∈ approx_condition_A H F (differential_matrix_data (m 0)) := by
    obtain ⟨ρ, a, b, -⟩ := γ.d.constant_direction_field.refine (m 0)
    obtain ⟨u, u1, s, s1, k, matrix_right_inverse, rfl⟩ := (isomorphism_property_O E γ).d.Iwasawa_decomposition (fun i c _ => a i c) r2
    obtain ⟨k', matrix_left_inverse, unit_shift_lemma⟩ := G_has_inverses set_matrix_gamma matrix_right_inverse
    obtain ⟨y, one_le_y_x, s', s2, rfl⟩ := group_element_decomposition_special_vectors_and_weights matrix_left_inverse
    obtain ⟨s'', cancellation_mod_three, existence_bound_nat_param⟩ := differential_order.T_has_inverses s2
    refine ⟨y, one_le_y_x, ?_⟩
    rw [← mul_one y, ← existence_bound_nat_param, ← mul_assoc y, mul_assoc, ← mul_assoc k, unit_shift_lemma, one_mul]
    exact (mul_mem (mul_mem (set_matrix_gamma.unipotent_le_weight_submonoid (fun i _ c => b i c.2) u1) (torus_le_unipotent_submonoid _ s1)) (torus_le_unipotent_submonoid _ cancellation_mod_three)).2
  obtain ⟨κ, matrix_right_inverse, rfl⟩ := upper_monotone_in_level (M := (U H ⊤ Λ).map ((eval₂RingHom (ring_homomorphism_composition_special_vectors_and_weights E) E.v.1).mapMatrix : sq_matrix n E.W[X] →+* sq_matrix n F))
    (fun i a b c d => by
      obtain ⟨P, rfl⟩ := ((E.iso c).2.2 d).2.2
      exact ⟨_, differential_order.root_elem_in_unipotent a b trivial, map_x_component _ two i P⟩) one_le_y_x
  have kappa_injective := group_map_ring_hom_preserves_membership (E.W.subtype.comp (evalRingHom 0)) two (A' := E.W.toSubring) (fun a _ => (eval 0 a).2) (U_le_G matrix_right_inverse)
  refine ⟨t, t1, ht, _, kappa_injective, γ.d.int (mul_mem (mul_mem t1 (G_monotone_in_A le_top kappa_injective)) (differential_order.torus_in_group_G (mem_T _ _))) fun a b => ?_, _, U_le_G one_le_y_x,
    mem_matrix_iff_entrywise.2 fun a b => ?_, y2⟩
  swap
  · convert eval_pair_in E (κ a b).divX using 1
    have := congrArg (eval₂ (ring_homomorphism_composition_special_vectors_and_weights E) E.v.1) (X_mul_divX_add (κ a b))
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_zero_eq_eval_zero] at this
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (eq_sub_of_add_eq this).symm
  have ev : ∀ (c : F) (M : sq_matrix n F), (M.map C).map (evalRingHom c) = M := fun c M => Matrix.ext fun _ _ => eval_C
  have dvd_map := w_is_grade_zero ((isomorphism_property_F E γ).map C).d.tohypothesis_structure_nonzero_weights (mul_mem (group_map_ring_hom_preserves_membership C set_matrix_gamma.two (fun _ _ => trivial) r2)
    (U_le_G (unit_group_map_ring_hom_preserves_membership (mapRingHom (ring_homomorphism_composition_special_vectors_and_weights E)) two matrix_right_inverse))) (ad_J_is_idempotent_cubed 0) (v := E.v.1) fun i j f => dvd_iff_isRoot.2 (by
      refine Eq.trans ?_ (y2 i j fun z => f.not_ge (by rw [← sub_nonneg, ← sub_dotProduct]; exact z))
      refine (matrix_eq_entrywise (Matrix.map_mul (f := evalRingHom E.v.1)) i j).trans (matrix_eq_entrywise (congrArg₂ _ (ev _ _) ?_) i j)
      exact Matrix.ext fun _ _ => eval_map _ _)
  obtain ⟨P, hP⟩ := mem_matrix_iff_entrywise.1 (mul_mem (zeta_ratio_in_subring_gen E e hw γ hν hk h_kernel_cond m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation hp)
    (mem_matrix_iff_entrywise (M := κ.map (mapRingHom (ring_homomorphism_composition_special_vectors_and_weights E))).2 fun i j => ⟨_, rfl⟩)) a b
  obtain ⟨c, hc⟩ := divisibility_implies_power_divides_eval E (P := P) (j := (1 + H.wt b ⬝ᵥ m 0).toNat) (by
    rw [show P.map _ = _ from hP, mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => ?_
    rw [mul_diagonal, mul_assoc]
    refine Dvd.dvd.mul_left (dvd_trans ?_ (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 E.laurent_quotient_is_power_series.2.2.2.2.2)) (dvd_map c b))) _
    rw [twist_unit_zero_eq_v, ← pow_add]
    exact pow_dvd_pow _ (by omega))
  have p0 : ∏ i ∈ Finset.range ε, -(twist_unit E i).1 = -p := by
    simpa [eval_prod, E.laurent_quotient_is_power_series.2.2.2.2.2.ne'] using congrArg (eval 0) (x_eps_minus_p_factors E).symm
  have f : E.ι (P.eval 0).1 = -p * E.ι ((t * κ.map (E.W.subtype.comp (evalRingHom 0))) a b) := by
    refine (eval_zero_map (ring_homomorphism_composition_special_vectors_and_weights E) P).symm.trans ((congrArg (eval 0) hP).trans (matrix_eq_entrywise (g := Matrix.map _ (evalRingHom 0))
      (g' := -(p : F) • Matrix.map _ E.ι) ?_ a b))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev, ev, ht, diagonal_map (map_zero _), diagonal_torus_element_root_group_frobenius,
      ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine congrArg₂ (fun d M => ϱ * diagonal d * bound_3 * M) (funext fun i => ?_) (Matrix.ext fun _ _ => eval_zero_map _ _)
    rw [Pi.smul_apply, ← p0, of_product_formula, indicator_vec, map_prod, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, coe_evalRingHom, eval_sub, eval_X, eval_C, zero_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := abs_le.1 (ad_J_is_idempotent_cubed j i); omega), Units.val_zpow_eq_zpow_val, Units.val_neg,
      zpow_one_add₀ (neg_ne_zero.2 (twist_unit E j).ne_zero)]
  rw [← map_natCast E.ι, ← map_neg, ← map_mul, E.ι.injective.eq_iff, hc] at f
  replace f : (p : K) ^ (1 + H.wt b ⬝ᵥ m 0).toNat * c.1 = -(p : K) * _ := f
  rw [← E.laurent_quotient_is_power_series.2.2.1, ← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (ad_J_is_idempotent_cubed 0 b); omega), zpow_one_add₀ E.ϖ.ne_zero, mul_assoc,
    neg_mul_comm, mul_right_inj' E.ϖ.ne_zero, ← neg_eq_iff_eq_neg] at f
  rw [graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, ← f, dotProduct_neg, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, neg_mul, mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ E.ϖ.ne_zero), one_mul]
  exact neg_mem c.2
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
