import Proofs.special_vector_subgroup
import Proofs.local_field_compatibility
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {Λ Λ' : lie_algebra_basis_structure l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : sq_matrix n R} {ϖ : Rˣ}
variable (H R) in
structure conjunction_prop_special_vectors_and_weights : Prop where
  x : unit_separated_ring H R
  d : graded_hopf_algebra_structure H R
theorem conjunction_prop_special_vectors_and_weights.map (γ : conjunction_prop_special_vectors_and_weights H R) {R' : Type} [CommRing R'] (φ : R →+* R') : conjunction_prop_special_vectors_and_weights H R' := ⟨γ.x.map φ, γ.d.map φ⟩
theorem conjunction_prop_special_vectors_and_weights.top (γ : conjunction_prop_special_vectors_and_weights H R) : conjunction_prop_special_vectors_and_weights H (⊤ : Subring R) := γ.map (Subring.topEquiv (R := R)).symm.toRingHom
theorem torus_mem_top (h : g ∈ T H A) : g ∈ T H ⊤ := let ⟨u, _, e⟩ := mem_torus_iff_diagonal.1 h; e ▸ diagonal_in_full_torus u
theorem diag_zero_eq_one : H.nat_poly_bound_growth_bound_predicates 0 ϖ = 1 := by simp [graded_structure.nat_poly_bound_growth_bound_predicates]
theorem H_inv_mul_self (ν) (ϖ : Rˣ) : H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * H.nat_poly_bound_growth_bound_predicates ν ϖ = 1 := mul_eq_one_comm.1 (mul_inverse_eq_one ν ϖ)
theorem diag_conjugation_entrywise (a b : Fin l → ℤ) (g : sq_matrix n R) (i j) :
    (H.nat_poly_bound_growth_bound_predicates a ϖ * g * H.nat_poly_bound_growth_bound_predicates b ϖ) i j = g i j * (ϖ ^ (H.wt i ⬝ᵥ a + H.wt j ⬝ᵥ b)).1 := by
  rw [graded_structure.nat_poly_bound_growth_bound_predicates, graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul, _root_.zpow_add, Units.val_mul]
  ring
theorem diag_conjugation_preserves_unipotent {Ψ} (h : g ∈ U H ⊤ Ψ) : H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * g * H.nat_poly_bound_growth_bound_predicates ν ϖ ∈ U H ⊤ Ψ := by
  obtain ⟨y, a, b⟩ := T_conjugates_U (mem_T (-ν) ϖ) h
  rwa [b, mul_assoc, H_inv_mul_self, mul_one]
theorem is_lift_unique (δ : graded_hopf_algebra_structure H R) {u s u' a t a' : sq_matrix n R} (h1 : u ∈ p_adic_field_data H Λ ⊤ (-ρ)) (hm : parabolic_automorphism_structure H.L s)
    (h0 : s * good_pair_structure_good_pair_approximation H R 0 = good_pair_structure_good_pair_approximation H R 0 * s * good_pair_structure_good_pair_approximation H R 0) (h3 : u' ∈ p_adic_field_data H Λ ⊤ ρ) (matrix_right_inverse : a ∈ p_adic_field_data H Λ ⊤ (-ρ)) (matrix_left_inverse : t ∈ T H ⊤)
    (unit_shift_lemma : a' ∈ p_adic_field_data H Λ ⊤ ρ) (e : u * s * u' = a * t * a') : u = a ∧ s = t ∧ u' = a' := by
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := U_has_inverses δ.tohypothesis_structure_nonzero_weights matrix_right_inverse
  obtain ⟨c, c1, c2⟩ := U_has_inverses δ.tohypothesis_structure_nonzero_weights h3
  have f : b * u * s = t * (a' * c) := by
    rw [← mul_one (b * u * s), ← c2, ← mul_assoc, mul_assoc b, mul_assoc b, e, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 k_leq_R_bound, one_mul, mul_assoc]
  obtain rfl := δ.joint_condition_transfer hm h0 (differential_order.torus_in_group_G (Λ := Λ) matrix_left_inverse) (torus_weight_shifted_refl matrix_left_inverse) (mul_mem bound_iterated h1) (mul_mem unit_shift_lemma c1) f
  obtain ⟨y, one_le_y_x, y2⟩ := T_conjugates_U matrix_left_inverse (mul_mem unit_shift_lemma c1)
  have us : IsUnit s := (differential_order.T_has_inverses matrix_left_inverse).elim fun _ h => IsUnit.of_mul_eq_one _ h.2
  obtain rfl : u = a := by
    rw [← one_mul u, ← k_leq_R_bound, mul_assoc, trivial_intersection_of_conjugates δ.tohypothesis_structure_nonzero_weights (us.mul_right_cancel (f.trans y2) ▸ one_le_y_x) (mul_mem bound_iterated h1), mul_one]
  exact ⟨rfl, rfl, ((IsUnit.of_mul_eq_one _ k_leq_R_bound).mul us).mul_left_cancel e⟩
theorem unipotent_factorization (γ : hypothesis_structure_nonzero_weights H R) (r : PerfectoidData H Λ ρ) (h : g ∈ p_adic_field_data H Λ ⊤ ν) : ∃ u ∈ p_adic_field_data H Λ ⊤ (-ρ), ∃ u' ∈ p_adic_field_data H Λ ⊤ ρ, g = u * u' := by
  obtain ⟨s, a, -, b⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ -ρ})
  obtain ⟨s', a', -, b'⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ ρ})
  obtain ⟨y, ⟨-, rfl⟩, -⟩ := γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) (s := s ++ s') (a.append a' fun i c c' => by
    have c1 : 0 < H.wt i ⬝ᵥ -ρ := ((b i).1 c).2
    have c2 : 0 < H.wt i ⬝ᵥ ρ := ((b' i).1 c').2
    rw [dotProduct_neg] at c1
    omega) (fun i => by
      rw [List.mem_append, b, b']
      refine ⟨fun c => c.elim And.left And.left, fun c => (r i (filtration_element_nonzero_algebraic_group_decomposition c) c.1).lt_or_gt.imp (fun d => ⟨c, ?_⟩) fun d => ⟨c, d⟩⟩
      rwa [Set.mem_setOf, dotProduct_neg, neg_pos]) ((graded_piece_characterization γ).1 h)
  exact ⟨F H s y, filtration_element_in_submonoid fun i c => x_mem_G_prime ((b i).1 c).1.1 ((b i).1 c).2 trivial, F H s' y,
    filtration_element_in_submonoid fun i c => x_mem_G_prime ((b' i).1 c).1.1 ((b' i).1 c).2 trivial, by simp [F]⟩
theorem unipotent_times_set_factorization (γ : hypothesis_structure_nonzero_weights H R) (σ : Std H) {Z : Set (sq_matrix n R)} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a,
    ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (r : PerfectoidData H Λ μ) (h : g ∈ U H ⊤ Λ) (h' : g' ∈ Z) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ z ∈ Z, g * g' = u * z := by
  have := induction_on_U (P := fun g => ∀ u ∈ p_adic_field_data H Λ (⊤ : Subring R) μ, ∀ z ∈ Z, ∃ u' ∈ p_adic_field_data H Λ (⊤ : Subring R) μ, ∃ z' ∈ Z,
      g * (u * z) = u' * z')
    (fun u a z b => ⟨u, a, z, b, one_mul _⟩) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) h 1 (one_mem _) g' h'
  · rwa [one_mul] at this
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (x_mem_G_prime (Λ := Λ) b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, integer_matrix_one, p2, two_pow_le_ack_three⟩ := grid_point γ σ one_point_weighted_sum_probabilistic_independence_bounds r.neg_2 r d f
    rw [two_pow_le_ack_three, ← mul_assoc]
    exact grid_point γ σ one_point_weighted_sum_probabilistic_independence_bounds r r.neg_2 (mul_mem (x_mem_G_prime (Λ := Λ) b (by have := r i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, integer_matrix_one, p2, two_pow_le_ack_three⟩ := pb u d z f
    rw [mul_assoc, two_pow_le_ack_three]
    exact pa u1 p1 integer_matrix_one p2
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem adjoint_map_commutes (g : sq_matrix n R) (y) : φ.mapMatrix (ad H.L R (g *ᵥ y) * g) = ad H.L R' (g.map φ *ᵥ fun i => φ (y i)) * g.map φ := by
  rw [map_mul, differential_order.map_ad_map]
  exact congrArg (ad H.L R' · * _) (funext fun i => φ.map_mulVec g y i)
theorem weight_condition_ring_map (i : Function.Injective φ) (h : parabolic_automorphism_structure H.L (g.map φ)) : parabolic_automorphism_structure H.L g := fun y => map_injective i
  (show φ.mapMatrix _ = φ.mapMatrix _ by rw [adjoint_map_commutes, ← h, map_mul, differential_order.map_ad_map]; rfl)
theorem invertible_map (h : parabolic_automorphism_structure H.L g) : parabolic_automorphism_structure H.L (g.map φ) := of_commute_condition fun i => by
  have := (congrArg φ.mapMatrix (h (Pi.single i 1))).trans (adjoint_map_commutes φ g _)
  rwa [map_mul, differential_order.map_ad_map, show (fun j => φ ((Pi.single i 1 : vec_2 n R) j)) = Pi.single i 1 from
    funext fun j => by by_cases e : j = i <;> simp [e]] at this
variable (H Λ A ϖ) in
def hensel_lift_structure (g : sq_matrix n R) (q : Fin l → ℤ) : Prop := ∃ e ∈ U H ⊤ Λ, ∃ t ∈ T H A, g = e * (t * H.nat_poly_bound_growth_bound_predicates q ϖ)
theorem hensel_lift_structure.mul (h : hensel_lift_structure H Λ A ϖ g q) (h' : hensel_lift_structure H Λ A ϖ g' q') : hensel_lift_structure H Λ A ϖ (g * g') (q + q') := by
  obtain ⟨⟨e, a, t, b, rfl⟩, e', a', t', b', rfl⟩ := And.intro h h'
  obtain ⟨y, c, d⟩ := T_conjugates_U (mul_mem (torus_mem_top b) (mem_T q ϖ)) a'
  refine ⟨_, mul_mem a c, _, mul_mem b b', ?_⟩
  rw [mul_assoc, ← mul_assoc _ e', d, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ t',
    T_H_A_commutative (mem_T q ϖ) (torus_mem_top b'), mul_assoc, add_apply_2]
theorem hensel_lift_structure.nat_poly_bound_growth_bound_predicates (q) : hensel_lift_structure H Λ A ϖ (H.nat_poly_bound_growth_bound_predicates q ϖ) q := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem hensel_lift_structure.U (h : g ∈ U H ⊤ Λ) : hensel_lift_structure H Λ A ϖ g 0 := ⟨g, h, 1, one_mem _, by simp [diag_zero_eq_one]⟩
theorem hensel_lift_structure.p_adic_field_data (h : g ∈ p_adic_field_data H Λ ⊤ ν) : hensel_lift_structure H Λ A ϖ g 0 := .U (differential_order.unipotent_weight_subset h fun _ _ a => a.1)
theorem hensel_lift_structure.class_mul_same_e (h : hensel_lift_structure H Λ A ϖ g 0) (h' : hensel_lift_structure H Λ A ϖ g' q) : hensel_lift_structure H Λ A ϖ (g * g') q := zero_add q ▸ h.mul h'
theorem hensel_lift_structure.congruence_mul_left (h : hensel_lift_structure H Λ A ϖ g q) (h' : hensel_lift_structure H Λ A ϖ g' 0) : hensel_lift_structure H Λ A ϖ (g * g') q := add_zero q ▸ h.mul h'
theorem hensel_lift_structure.G (h : g ∈ G H Λ A) : hensel_lift_structure H Λ A ϖ g 0 := differential_order.induction_on_G (P := (hensel_lift_structure H Λ A ϖ · 0))
  (fun u a => ⟨1, one_mem _, _, mem_torus_iff_diagonal.2 ⟨u, a, rfl⟩, by simp [diag_zero_eq_one]⟩) (fun _ a b _ _ => .U (differential_order.root_elem_in_unipotent a b trivial))
  (fun _ _ => .class_mul_same_e) h
theorem hensel_lift_structure.lift_zero_mem (h : hensel_lift_structure H Λ A ϖ g q) : g ∈ algebraic_group_decomposition.G H Λ ⊤ :=
  let ⟨_, a, _, b, e⟩ := h; e ▸ mul_mem (U_le_G a) (differential_order.torus_in_group_G (mul_mem (torus_mem_top b) (mem_T q ϖ)))
theorem hensel_lift_structure.action_preserves_membership (γ : hypothesis_structure_nonzero_weights H R) (h : hensel_lift_structure H Λ A ϖ g q) (e : g * g' = 1) : hensel_lift_structure H Λ A ϖ g' (-q) := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  obtain ⟨u', a', f⟩ := U_has_inverses γ a
  obtain ⟨t', b', f'⟩ := differential_order.T_has_inverses b
  rw [left_inv_eq_right_inv (mul_eq_one_comm.1 e) (product_of_inverses f (product_of_inverses f' (mul_inverse_eq_one q ϖ)))]
  exact ((hensel_lift_structure.nat_poly_bound_growth_bound_predicates _).congruence_mul_left (.G (differential_order.torus_in_group_G b'))).congruence_mul_left (.U a')
theorem hensel_lift_structure.mono (h : hensel_lift_structure H Λ A ϖ g q) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : hensel_lift_structure H Λ' A ϖ g q :=
  let ⟨u, a, b⟩ := h; ⟨u, differential_order.unipotent_weight_subset a fun i _ => k i, b⟩
theorem G_mono (h : g ∈ G H Λ A) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : g ∈ G H Λ' A :=
  (sup_le_sup_left (algebraic_group_decomposition.unipotent_weight_subset fun i _ => k i) _ : T H A ⊔ U H A Λ ≤ T H A ⊔ U H A Λ') h
theorem T_map_subring {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : g ∈ T H A) : g.map φ ∈ T H A' :=
  t_upper_bound (M := (T H A').comap (φ.mapMatrix : sq_matrix n R →+* sq_matrix n R')) (fun ν u p q => show φ.mapMatrix _ ∈ T H A' from
    phi_map_matrix_commutes φ ν u ▸ unit_action_in_T ν (k _ p) (k _ q)) h
theorem hensel_lift_structure.map (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : hensel_lift_structure H Λ A ϖ g q) :
    hensel_lift_structure H Λ A' (Units.map φ ϖ) (g.map φ) q := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  exact ⟨_, unit_group_map_ring_hom_preserves_membership φ h2 a, _, T_map_subring φ k b, by rw [Matrix.map_mul, Matrix.map_mul, ← phi_map_matrix_commutes]; rfl⟩
theorem hensel_lift_structure.integrable_zero_2 {h_param_17 : Rˣ} (h : hensel_lift_structure H Λ A ϖ g 0) : hensel_lift_structure H Λ A h_param_17 g 0 := by simpa only [hensel_lift_structure, diag_zero_eq_one] using h
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : sq_matrix n K} (φ : discrete_valuation_structure_root_group_frobenius O ϖ)
include φ
theorem T_top_decomposition (h : g ∈ T H ⊤) : ∃ q, ∃ t ∈ T H O.toSubring, g = t * H.nat_poly_bound_growth_bound_predicates q ϖ := by
  obtain ⟨v, -, rfl⟩ := mem_torus_iff_diagonal.1 h
  choose ν ε a b using fun s => φ.fac (v s)
  exact ⟨ν, _, mem_torus_iff_diagonal.2 ⟨ε, a, rfl⟩, by rw [diagonal_of_coroot, diagonal_mul_2, mul_comm ε, show v = (fun s => ϖ ^ ν s) * ε from funext b]⟩
theorem hensel_lift_structure.ex (h : g ∈ algebraic_group_decomposition.G H Λ ⊤) : ∃ q, hensel_lift_structure H Λ O.toSubring ϖ g q := differential_order.induction_on_G (P := fun g => ∃ q, hensel_lift_structure H Λ O.toSubring ϖ g q)
  (fun u _ => (T_top_decomposition φ (diagonal_in_full_torus u)).imp fun _ ⟨t, a, e⟩ => ⟨1, one_mem _, t, a, by rw [e, one_mul]⟩)
  (fun _ a b _ _ => ⟨0, .U (differential_order.root_elem_in_unipotent a b trivial)⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) h
theorem hensel_lift_structure.matrix_conjugate (γ : hypothesis_structure_nonzero_weights H K) (h : g ∈ algebraic_group_decomposition.G H Λ ⊤) (e : g * g' = 1) (k : hensel_lift_structure H Λ O.toSubring ϖ b q) :
    hensel_lift_structure H Λ O.toSubring ϖ (g' * b * g) q := by
  obtain ⟨a, f⟩ := hensel_lift_structure.ex φ h
  simpa using ((f.action_preserves_membership γ e).mul k).mul f
theorem eq_smul_up_at_zero (σ : Std H) (h : ∀ i, (ϖ ^ (H.wt i ⬝ᵥ q)).1 ∈ O.toSubring) : q = 0 :=
  let ⟨a, b⟩ := box σ (B := 0) fun i => ((φ.pow _).1 (h i)).trans_eq (zero_add _).symm
  le_antisymm b a
variable (γ' : conjunction_prop_special_vectors_and_weights H O.toSubring)
include γ'
theorem element_in_group_decomposition (h : g ∈ def_root_group_frobenius H Λ ⊤) : ∃ q, ∃ s ∈ G H Λ O.toSubring, ∃ w, spanning_communicator_condition H w s ∧ g = H.nat_poly_bound_growth_bound_predicates q ϖ * s := by
  have γ := γ'.map O.toSubring.subtype
  obtain ⟨a, w, b, ω, c, d⟩ := h
  obtain ⟨s, s1, w', s2, cancellation_mod_three⟩ := subgroup_element_extension γ'.x c
  obtain rfl : w' = w := AddEquiv.ext fun v => (cancellation_mod_three v).trans (d v).symm
  obtain ⟨t, t1, rfl⟩ := γ.d.ratio_in_torus γ.top.d.two a (G_monotone_in_A le_top s1) b s2
  obtain ⟨q, t, t2, rfl⟩ := T_top_decomposition φ t1
  obtain ⟨μ, e⟩ := dual_rep w' q
  have m : spanning_communicator_condition H w' (s * t) := s2.mul (torus_weight_shifted_refl t2)
  exact ⟨μ, _, mul_mem s1 (differential_order.torus_in_group_G t2), w', m, by rw [← mul_assoc, m.nat_poly_bound_growth_bound_predicates e]⟩
theorem q_difference_in_lattice (h : hensel_lift_structure H Λ O.toSubring ϖ g q) (h' : hensel_lift_structure H Λ O.toSubring ϖ g q') : q - q' ∈ main_hypothesis_bundle_derivations_valuations_frobenius H Λ := by
  have γ := (γ'.d.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  have σ := γ'.d.constant_direction_field
  have r : PerfectoidData H Λ 1 := all_ones_satisfies_weight_condition σ
  obtain ⟨g', -, e⟩ := G_has_inverses γ h.lift_zero_mem
  obtain ⟨u, a, t, b, f⟩ := h'.mul (h.action_preserves_membership γ e)
  obtain ⟨Z, mZ⟩ : ∃ Z : Set (sq_matrix n K), ∀ z, z ∈ Z ↔ ∃ q ∈ main_hypothesis_bundle_derivations_valuations_frobenius H Λ, ∃ k ∈ G H Λ O.toSubring, z = H.nat_poly_bound_growth_bound_predicates q ϖ * k :=
    ⟨_, fun _ => Iff.rfl⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z,
      x H i a * z = x H j b * z' := fun i j hi matrix_right_inverse e a z hz => by
    obtain ⟨q, hq, k, hk, rfl⟩ := (mZ z).1 hz
    rw [← mul_assoc, ← Units.mul_inv_cancel_left (ϖ ^ (H.wt i ⬝ᵥ q)) a, ← group_element_root_vector_commutation]
    generalize (ϖ ^ (H.wt i ⬝ᵥ q))⁻¹.1 * a = a
    by_cases ha : a ∈ O
    · exact ⟨0, _, (mZ _).2 ⟨q, hq, _, mul_mem (differential_order.root_elem_in_group_G hi matrix_right_inverse (show a ∈ O.toSubring from ha)) hk, rfl⟩, by
        rw [x_at_zero_is_one, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
    obtain ⟨m, ρ, b, c, k', matrix_left_inverse, f⟩ := γ'.d.swap_parity_below_bound hi matrix_right_inverse e a ha
    obtain ⟨s, ε, p, rfl⟩ := φ.fac a
    refine ⟨(ϖ ^ (H.wt j ⬝ᵥ q)).1 * b, _, (mZ _).2 ⟨_, add_mem hq (zsmul_mem (derivation_basis_structure.construct_H_from_e ⟨i, j, m, c, matrix_right_inverse⟩) s), _,
      mul_mem (mul_mem (differential_order.torus_in_group_G (unit_action_in_T ρ p.1 p.2)) matrix_left_inverse) hk, rfl⟩, ?_⟩
    rw [f, ← add_apply_2, map_smul_commute, ← group_element_mul]
    simp only [← mul_assoc, group_element_root_vector_commutation]
  obtain ⟨y, one_le_y_x, z, hz, y2⟩ := unipotent_times_set_factorization γ σ one_point_weighted_sum_probabilistic_independence_bounds r a ((mZ t).2 ⟨0, zero_mem _, t, differential_order.torus_in_group_G b, by rw [diag_zero_eq_one, one_mul]⟩)
  obtain ⟨s, s1, k, matrix_right_inverse, rfl⟩ := (mZ z).1 hz
  obtain ⟨k', matrix_left_inverse, unit_shift_lemma⟩ := G_has_inverses γ matrix_right_inverse
  rw [e, ← mul_assoc, y2, ← mul_assoc] at f
  have f2 : H.nat_poly_bound_growth_bound_predicates (q' + -q) ϖ * y * H.nat_poly_bound_growth_bound_predicates s ϖ = k' := left_inv_eq_right_inv (by
    rw [mul_assoc (H.nat_poly_bound_growth_bound_predicates _ ϖ), mul_assoc (H.nat_poly_bound_growth_bound_predicates _ ϖ)]
    exact mul_eq_one_comm.1 f.symm) unit_shift_lemma
  have := eq_smul_up_at_zero φ σ (q := q' + -q + s) fun i => by
    have := differential_order.G_entries_in_A γ'.d.two matrix_left_inverse i i
    rwa [← f2, diag_conjugation_entrywise, diagonal_entries_are_one γ one_le_y_x, one_mul, ← dotProduct_add] at this
  rwa [show q - q' = s by rw [eq_neg_of_add_eq_zero_right this]; abel]
omit φ γ'
theorem main_height_and_denominator_result (γ : conjunction_prop_special_vectors_and_weights H K) {F : Type} [Field F] (ι : K →+* F) (h : g.map ι ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  have δ := γ.map ι
  have r : PerfectoidData H Λ 1 := all_ones_satisfies_weight_condition γ.d.constant_direction_field
  obtain ⟨u, a, s, ⟨s1, w, s2, ω, cancellation_mod_three, existence_bound_nat_param⟩, u', c, e⟩ := δ.d.double_unipotent_decomposition r r h
  obtain ⟨μ, hμ⟩ := dual_rep w.symm 1
  obtain ⟨y, one_le_y_x, y2⟩ := induction_on_U (P := fun u => ∃ y ∈ p_adic_field_data H Λ ⊤ μ, u * s = s * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ => by
    obtain ⟨i', d, e1, -, e2, g_inverse_lipschitz⟩ := s2.pass δ.d.tohypothesis_structure_nonzero_weights s1 p q.1
    exact ⟨_, x_mem_G_prime e2 (by rw [e1, hμ]; exact q.2) trivial, g_inverse_lipschitz a⟩)
    (fun _ _ ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨_, mul_mem p p', by rw [mul_assoc, q', ← mul_assoc, q, mul_assoc]⟩) a
  obtain ⟨v, v1, v', v2, rfl⟩ := unipotent_factorization δ.d.tohypothesis_structure_nonzero_weights r one_le_y_x
  obtain ⟨k, matrix_right_inverse, w', matrix_left_inverse, unit_shift_lemma⟩ := γ.x.linear_map_lift_to_group_element cancellation_mod_three
  obtain rfl : w' = w := AddEquiv.ext fun v => (LinearMap.congr_fun unit_shift_lemma v).trans (existence_bound_nat_param v).symm
  obtain ⟨t, t1, rfl⟩ := δ.d.ratio_in_torus δ.top.d.two s1 (group_map_ring_hom_preserves_membership ι γ.d.two (fun _ _ => trivial) matrix_right_inverse) s2
    fun i j f => (congrArg ι (matrix_left_inverse i j f)).trans ι.map_zero
  obtain ⟨k', pair_four_eq_neg_2, K_difference_in_span⟩ := G_has_inverses γ.d.tohypothesis_structure_nonzero_weights matrix_right_inverse
  obtain ⟨z, integer_matrix_one, total_scale⟩ := T_conjugates_U t1 v1
  rw [← one_mul g, ← K_difference_in_span, mul_assoc]
  refine mul_mem matrix_right_inverse ?_
  have f : (k' * g).map ι = z * t * (v' * u') := by
    rw [Matrix.map_mul, e, y2, ← total_scale]
    simp only [← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 K_difference_in_span, Matrix.map_one _ ι.map_zero ι.map_one, one_mul]
  have f1 : (k' * g).map ι ∈ G H Λ ⊤ := f ▸ mul_mem (mul_mem (differential_order.mem_G_of_mem_G_prime integer_matrix_one) (differential_order.torus_in_group_G t1)) (differential_order.mem_G_of_mem_G_prime (mul_mem v2 c))
  generalize k' * g = g at f f1
  obtain ⟨g', g1, g2⟩ := G_has_inverses δ.d.tohypothesis_structure_nonzero_weights f1
  have u0 : g * g⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun z => (isUnit_det_of_right_inverse g2).ne_zero
    ((ι.map_det g).symm.trans (by rw [z, map_zero])))
  obtain rfl : g' = g⁻¹.map ι := left_inv_eq_right_inv (mul_eq_one_comm.1 g2) (by
    rw [← Matrix.map_mul, u0, Matrix.map_one _ ι.map_zero ι.map_one])
  obtain ⟨d, rfl⟩ := torus_element_is_diagonal t1
  obtain ⟨a, a1, a', a2, m, m1, rfl, double_poly_map⟩ := γ.x.tower_one_lower_bound (ν := 1) (weight_condition_ring_map ι ι.injective (group_elements_satisfy_homogeneous_degree_bound δ.d.tohypothesis_structure_nonzero_weights f1)) u0
    (fun i j k => (map_eq_zero ι).1 (G_subset f1 i j k)) (fun i j k => (map_eq_zero ι).1 (G_subset g1 i j k)) (Ne.isUnit fun z0 =>
      (δ.d.tohypothesis_structure_nonzero_weights.lead_is_unit_of_unipotent_times_block_diagonal integer_matrix_one (mul_mem v2 c) ((differential_order.T_has_inverses t1).elim fun _ h => IsUnit.of_mul_eq_one _ h.2) fun i j k =>
        diagonal_apply_ne _ fun e => k (by rw [e])).ne_zero (by rw [← f]; exact (lead_map_commutes ι g).symm.trans (by rw [z0, map_zero])))
  rw [Matrix.map_mul, Matrix.map_mul] at f
  have := (is_lift_unique δ.d (unit_group_map_ring_hom_preserves_membership ι γ.d.two a1) (invertible_map ι m1.2) (Matrix.ext fun i j => by
    rw [good_pair_structure_good_pair_approximation, mul_diagonal, mul_diagonal, diagonal_mul]
    split_ifs with p q
    · rw [one_mul]
    · rw [map_apply, double_poly_map i j (by
        rw [p, zero_dotProduct, Int.sign_zero, Ne, Int.sign_eq_zero_iff_zero]
        exact all_ones_satisfies_weight_condition (Λ := ⊤) γ.d.constant_direction_field i q trivial), map_zero, mul_zero]
    all_goals rw [mul_zero, mul_zero]) (unit_group_map_ring_hom_preserves_membership ι γ.d.two a2) integer_matrix_one t1 (mul_mem v2 c) f).2.1
  exact mul_mem (mul_mem (differential_order.mem_G_of_mem_G_prime a1) (differential_order.torus_in_group_G (γ.d.tor m1.2 m1.1.exists_right_inv.choose_spec (fun i j k =>
    (map_eq_zero ι).1 ((matrix_eq_entrywise this i j).trans (diagonal_mem (Set.mem_singleton _) d i j k))) fun _ => trivial))) (differential_order.mem_G_of_mem_G_prime a2)
theorem gcd_in_span_bound : filtration_structure_module_map_teichmuller_2.subfield_integral_element := fun _ _ _ σ => σ.parameterized_level_map.imp fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  main_height_and_denominator_result ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
