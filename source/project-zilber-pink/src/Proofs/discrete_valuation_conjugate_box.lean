import Proofs.root_group_unit_factorization
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ}
variable (O ϖ) in
structure discrete_valuation_structure_root_group_frobenius : Prop where
  mem : ϖ.1 ∈ O.toSubring
  pow : ∀ r : ℤ, (ϖ ^ r).1 ∈ O.toSubring ↔ 0 ≤ r
  fac : ∀ a : Kˣ, ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε
theorem monic_polynomial_eval (d : discrete_valuation_ring_with_uniformizer O ϖ) : discrete_valuation_structure_root_group_frobenius O ϖ := by
  obtain ⟨fiber_norm_scaling, h, e⟩ := d
  have nu : ¬IsUnit (⟨ϖ.1, h⟩ : O) := (mem_maximalIdeal _).1 (e ▸ Ideal.mem_span_singleton_self _)
  have f : ∀ a : Kˣ, a.1 ∈ O → ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε := fun a ha => by
    obtain ⟨r, b, bound_iterated, k_leq_R_bound⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a.1, ha⟩ : O)) (fun z => a.ne_zero (congrArg Subtype.val z)) nu
    obtain ⟨ε, rfl⟩ := notMem_maximalIdeal.1 (show b ∉ maximalIdeal O by rw [e, Ideal.mem_span_singleton]; exact bound_iterated)
    exact ⟨r, Units.map O.subtype.toMonoidHom ε, ⟨ε.1.2, ε⁻¹.1.2⟩, Units.ext (by simpa using congrArg Subtype.val k_leq_R_bound)⟩
  refine ⟨h, fun r => alt_denominator_iff (A := O.toSubring) h fun z => nu (IsUnit.of_mul_eq_one ⟨_, z⟩ (Subtype.ext ϖ.mul_inv)),
    fun a => (O.mem_or_inv_mem a.1).elim (f a) fun ha => ?_⟩
  obtain ⟨r, ε, p, q⟩ := f a⁻¹ (by rwa [Units.val_inv_eq_inv_val])
  exact ⟨-r, ε⁻¹, inv_mem p, by rw [_root_.zpow_neg, ← mul_inv, ← q, inv_inv]⟩
theorem discrete_valuation_structure_root_group_frobenius.bound (φ : discrete_valuation_structure_root_group_frobenius O ϖ) (g : sq_matrix n K) : ∃ B : ℤ, ∀ a b, ((ϖ ^ B).1 • g) a b ∈ O.toSubring := by
  have : ∀ z : K, ∃ r : ℤ, ∀ B, r ≤ B → (ϖ ^ B).1 * z ∈ O.toSubring := fun z => by
    by_cases h : z = 0
    · exact ⟨0, fun _ _ => by rw [h, mul_zero]; exact zero_mem _⟩
    obtain ⟨z, rfl⟩ := isUnit_iff_ne_zero.2 h
    obtain ⟨r, ε, p, rfl⟩ := φ.fac z
    exact ⟨-r, fun B q => by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 (by omega)) p.1⟩
  choose r hr using this
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => r (g p.1 p.2)
  exact ⟨B, fun a b => hr _ B (hB (a, b))⟩
theorem four_point_cayley_matrix (c : weight_pair_condition H i j m ν) (s : Fin l → ℤ) : 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem weight_dot_product_positive (c : weight_pair_condition H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem box (σ : Std H) {B : ℤ} (h : ∀ a, 0 ≤ B + H.wt a ⬝ᵥ ν) : ν ∈ Set.Icc (fun _ => -B) fun _ => B := by
  have : ∀ k, -B ≤ ν k ∧ ν k ≤ B := fun k => by
    obtain ⟨i, hi⟩ := σ.base.1 k
    obtain ⟨j, e⟩ := weight_inverse_exists σ i
    have p := h i
    have q := h j
    rw [weight_dot_product_negation e] at q
    rw [hi, single_dotProduct] at p q
    omega
  exact ⟨fun k => (this k).1, fun k => (this k).2⟩
theorem trivial_intersection_of_conjugates (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ p_adic_field_data H Λ ⊤ ν) (h' : g ∈ p_adic_field_data H Λ ⊤ (-ν)) : g = 1 :=
  sub_eq_zero.1 (projection_zero_index ((graded_piece_characterization γ).1 h).2 ((graded_piece_characterization γ).1 h').2 fun v a b => by
    have p := a.2; have q := b.2; rw [dotProduct_neg] at q; omega)
theorem conjugate_stability (γ : hypothesis_structure_nonzero_weights H R) {u} (h : g ∈ G H (weight_ker_subgroup Λ ν) ⊤) (h' : g' ∈ G H (weight_ker_subgroup Λ ν) ⊤) (e : g * g' = 1) (hu : u ∈ p_adic_field_data H Λ ⊤ ν) :
    g * u * g' ∈ p_adic_field_data H Λ ⊤ ν := by
  obtain ⟨p, q⟩ := (graded_piece_characterization γ).1 hu
  refine (graded_piece_characterization γ).2 ⟨((group_elements_satisfy_homogeneous_degree_bound γ h).mul p).mul (group_elements_satisfy_homogeneous_degree_bound γ h'), ?_⟩
  rw [show g * u * g' - 1 = g * (u - 1) * g' by rw [mul_sub, sub_mul, mul_one, e]]
  exact weight_support_mul (S := tower_10_pow_100 Λ ν 0) (weight_support_mul (G_subset h) q fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (membership_characterization_root_group_frobenius.1 a).2, zero_add]; exact b.2⟩) (G_subset h') fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (membership_characterization_root_group_frobenius.1 b).2, add_zero]; exact a.2⟩
theorem weight_nonneg_from_positive_dot (σ : Std H) (h : 0 < H.wt i ⬝ᵥ 1) : 0 ≤ H.wt i := (σ.base.2 i).resolve_right fun f =>
  h.not_ge (Finset.sum_nonpos fun k _ => by simpa using f k)
variable (H Λ) in
def structure_ambient_group_axioms (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν
theorem structure_ambient_group_axioms.neg_2 (d : structure_ambient_group_axioms H Λ ν) (σ : Std H) (i) (_ : H.wt i ≠ 0) (h : H.wt i ∈ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ (-1)}) : H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0 := by
  obtain ⟨j, e⟩ := weight_inverse_exists σ i
  have := d j (wt_sum_zero_mem_of_mem e h.1) (weight_nonneg_from_positive_dot σ (by rw [weight_dot_product_negation e, ← dotProduct_neg]; exact h.2))
  rw [weight_dot_product_negation e] at this
  exact ⟨h.1, by omega⟩
section
variable (γ' : graded_hopf_algebra_structure H O.toSubring) (φ : discrete_valuation_structure_root_group_frobenius O ϖ) {g : sq_matrix n K}
include γ' φ
theorem graded_hopf_algebra_structure.dual_vector_uniqueness [IsLocalRing O.toSubring] (tower_one_lower_bound : lead_unit_factorization_property H O.toSubring Λ) (d : structure_ambient_group_axioms H Λ ν) (d' : structure_ambient_group_axioms H Λ μ) (hg : g ∈ G H Λ O.toSubring)
    (h : right_divisibility H Λ O.toSubring (H.nat_poly_bound_growth_bound_predicates ν ϖ) (g * H.nat_poly_bound_growth_bound_predicates μ ϖ)) : μ = ν := by
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  have σ := γ'.constant_direction_field
  obtain ⟨u, a1, s, a2, v, a3, t, a_le_t_minus_invR_times_J_with_Q, v', ackermann_bound_by_A, rfl⟩ := γ'.Iwasawa_decomposition_subring tower_one_lower_bound (all_ones_satisfies_weight_condition σ).neg_2 (all_ones_satisfies_weight_condition σ).neg_2 hg
  obtain ⟨u0, bound_iterated, k_leq_R_bound⟩ := U_has_inverses γ a1
  obtain ⟨s0, ⟨c1, w, c2, ω, abs_le_one_cases, main_result_step_three⟩, linear_bound_coefficient⟩ := def_root_group_frobenius.action_preserves_membership γ a2
  obtain ⟨ρ, hρ⟩ := dual_rep w ν
  have h1 : right_divisibility H Λ O.toSubring (u * s * (v * t * v') * H.nat_poly_bound_growth_bound_predicates μ ϖ) (u * (s * (v * H.nat_poly_bound_growth_bound_predicates μ ϖ))) := by
    simpa only [mul_assoc] using (((equiv_torus_element φ.mem ackermann_bound_by_A (d'.neg_2 σ)).mul t).trans (equiv_torus_element_T a_le_t_minus_invR_times_J_with_Q)).mul (u * s * v)
  have h2 := (((equiv_torus_element φ.mem bound_iterated (d.neg_2 σ)).symm γ).trans ((h.trans h1).mul u0)).mul s0
  rw [← mul_assoc u0, mul_eq_one_comm.1 k_leq_R_bound, one_mul, ← mul_assoc s0, mul_eq_one_comm.1 linear_bound_coefficient, one_mul, c2.nat_poly_bound_growth_bound_predicates hρ] at h2
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := ((h2.symm γ).trans ⟨s0, c1, rfl⟩).mul (H.nat_poly_bound_growth_bound_predicates (-ρ) ϖ)
  rw [mul_eq_one_comm.1 (mul_inverse_eq_one ρ ϖ), one_mul] at matrix_left_inverse
  have := box σ (ν := μ - ρ) (B := 0) fun a => (φ.pow _).1 (by
    have := G_entries_in_A γ'.two matrix_right_inverse a a
    rw [← matrix_left_inverse, graded_structure.nat_poly_bound_growth_bound_predicates, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_mul, mul_diagonal, diagonal_entries_are_one γ (subset_ring_inclusion a3), one_mul, ← Units.val_mul, ← _root_.zpow_add] at this
    rwa [zero_add, sub_eq_neg_add, dotProduct_add])
  obtain rfl : μ = ρ := sub_eq_zero.1 (le_antisymm this.2 this.1)
  have p : ∀ {ν}, structure_ambient_group_axioms H Λ ν → ∀ v, transcendence_setup_transcendence_approximation_main H 1 Λ v → 0 ≤ v ⬝ᵥ ν := fun d => by rintro _ ⟨⟨i, rfl⟩, a, b⟩; exact d i a (weight_nonneg_from_positive_dot σ b)
  exact σ.dot_product_determines_vector (all_ones_satisfies_weight_condition σ) (p d) (p d') abs_le_one_cases fun v => main_result_step_three v ▸ hρ v
theorem graded_hopf_algebra_structure.exists_weight_diagonal_element (hg : g ∈ G H Λ ⊤) : ∃ ν, structure_ambient_group_axioms H Λ ν ∧ ∃ k ∈ G H Λ O.toSubring, right_divisibility H Λ O.toSubring (H.nat_poly_bound_growth_bound_predicates ν ϖ) (k * g) := by
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  have σ := γ'.constant_direction_field
  let D : sq_matrix n K → Prop := fun y => ∃ k ∈ G H Λ O.toSubring, right_divisibility H Λ O.toSubring y (k * g)
  have schmidt_subspace_conditions : ∀ {k y}, k ∈ G H Λ O.toSubring → D y → D (k * y) := fun a ⟨k, b, c⟩ => ⟨_, mul_mem a b, mul_assoc _ k g ▸ c.mul _⟩
  have jacobian_criterion_structure : ∀ {y y'}, right_divisibility H Λ O.toSubring y y' → D y → D y' := fun a ⟨k, b, c⟩ => ⟨k, b, (a.symm γ).trans c⟩
  let S : Set (Fin l → ℤ) := {ν | ∃ μ, PerfectoidData H Λ μ ∧ ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring K) μ, D (u * H.nat_poly_bound_growth_bound_predicates ν ϖ)}
  have fin : S.Finite := by
    obtain ⟨B, hB⟩ := φ.bound g
    refine (Set.finite_Icc _ _).subset fun ν ⟨μ, _, u, p, k, q, k', q', e⟩ => box σ (B := B) fun a => (φ.pow _).1 ?_
    have := matrix_mul_subring (matrix_mul_subring (G_entries_in_A γ'.two q) hB) (G_entries_in_A γ'.two q') a a
    rwa [mul_smul_comm, smul_mul_assoc, ← e, Matrix.smul_apply, graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_entries_are_one γ p, one_mul, smul_eq_mul, ← Units.val_mul,
      ← _root_.zpow_add] at this
  have list_to_fin_function : ∀ (ρ) {ε : Kˣ}, ε ∈ O.toSubring.toSubmonoid.units → H.nat_poly_bound_growth_bound_predicates ρ ε ∈ G H Λ O.toSubring := fun ρ ε p =>
    torus_in_group_G (mem_torus_iff_diagonal.2 ⟨_, fun k => zpow_mem p _, diagonal_of_coroot ρ ε⟩)
  have ne : S.Nonempty := by
    obtain ⟨u, p, t, q, k, r, e⟩ := γ'.Iwasawa_decomposition (all_ones_satisfies_weight_condition σ) hg
    obtain ⟨v, -, rfl⟩ := mem_torus_iff_diagonal.1 q
    choose ν ε a b using fun s => φ.fac (v s)
    refine ⟨ν, 1, all_ones_satisfies_weight_condition σ, u, p, jacobian_criterion_structure ⟨_, mul_mem (torus_in_group_G (mem_torus_iff_diagonal.2 ⟨ε, a, rfl⟩)) r, ?_⟩ ⟨1, one_mem _, .of_equality (one_mul g).symm⟩⟩
    rw [e, diagonal_of_coroot, ← mul_assoc, mul_assoc u, mul_assoc u, diagonal_mul_2, ← mul_assoc, show v = (fun s => ϖ ^ ν s) * ε from funext b]
  obtain ⟨ν, ⟨μ, height_zero_real, u, p, q⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.exists_max_image S (fun ν => ∑ a, (H.wt a ⬝ᵥ ν) ^ 2) fin ne
  have h0 : D (H.nat_poly_bound_growth_bound_predicates ν ϖ) := by
    refine weight_induction_on_cone σ height_zero_real.neg_2 (P := fun ρ => ∀ u ∈ p_adic_field_data H Λ (⊤ : Subring K) ρ, u ∈ p_adic_field_data H Λ ⊤ μ → D (u * H.nat_poly_bound_growth_bound_predicates ν ϖ) → D (H.nat_poly_bound_growth_bound_predicates ν ϖ))
      (fun i ρ ρ₀ ρ' r r' f d ih u p1 p2 q => ?_) (fun ρ h u p1 p2 q => ?_) height_zero_real u p p q
    swap
    · rwa [trivial_intersection_of_conjugates γ p2 (unipotent_in_positive_group p1 fun i _ b => ⟨b.1, h i b.1 b.2⟩), one_mul] at q
    obtain ⟨j, e⟩ := weight_inverse_exists σ i
    have hi := wt_dot_nu_ne_zero_implies_wt_ne_zero d.pos.ne'
    obtain ⟨v, boolean_component_weight, a, rfl⟩ := split γ d.mem d.pos p1
    have v0 : v ∈ p_adic_field_data H Λ ⊤ ρ₀ := unipotent_in_positive_group boolean_component_weight fun a _ c => ⟨c.1, (d.h_weight_split_bound a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).1⟩
    have up : ∀ {v : sq_matrix n K}, v ∈ p_adic_field_data H Λ ⊤ ρ₀ → v ∈ p_adic_field_data H Λ ⊤ ρ' := fun h => unipotent_in_positive_group h fun a _ c =>
      let ⟨s, t⟩ := d.weight_split_cross_positive σ r c.1 c.2; ⟨c.1, (d.h_weight_split_bound a s c.1 t).2⟩
    have witt_index_inl : x H i (-a) ∈ p_adic_field_data H Λ ⊤ μ := x_mem_G_prime d.mem (by rw [dotProduct_neg] at f; omega) trivial
    by_cases ha : a ∈ O.toSubring
    · have z : ∀ b : K, x H i b ∈ G H (weight_ker_subgroup Λ ρ₀) ⊤ := fun b => root_elem_in_group_G hi ⟨d.mem, d.zero⟩ trivial
      refine ih _ (up (conjugate_stability γ (z _) (z _) (mul_eq_one_comm.1 (x_mul_neg_x_eq_one γ hi a)) v0)) (by rw [mul_assoc]; exact mul_mem witt_index_inl p2) ?_
      simpa only [mul_assoc] using schmidt_subspace_conditions (root_elem_in_group_G hi d.mem (neg_mem ha)) q
    obtain ⟨a', e1⟩ : ∃ a', a = (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a' := ⟨_, (Units.mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc, e1, ← group_element_root_vector_commutation, ← mul_assoc] at q
    by_cases ha' : a' ∈ O.toSubring
    · exact ih v (up v0) (by simpa only [mul_assoc, x_mul_neg_x_eq_one γ hi, mul_one] using mul_mem p2 witt_index_inl) (jacobian_criterion_structure ⟨_, root_elem_in_group_G hi d.mem ha', rfl⟩ q)
    exfalso
    obtain ⟨a', rfl⟩ : IsUnit a' := isUnit_iff_ne_zero.2 fun z => ha' (z ▸ zero_mem _)
    obtain ⟨m, τ, b, c, k, matrix_right_inverse, matrix_left_inverse⟩ := γ'.swap_parity_below_bound hi d.mem e a' ha'
    obtain ⟨s, ε, two_pow_le_ack_three, rfl⟩ := φ.fac a'
    have s1 : ¬0 ≤ s := fun z => ha' (mul_mem ((φ.pow _).2 z) two_pow_le_ack_three.1)
    have s2 : ¬0 ≤ H.wt i ⬝ᵥ ν + s := fun z => ha (by
      rw [e1, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 z) two_pow_le_ack_three.1)
    have := max_bound_bounded_arithmetic_instances_3_2 (ν + s • τ) ⟨ρ', r', _, mul_mem (up v0) (x_mem_G_prime (a := (ϖ ^ (H.wt j ⬝ᵥ ν)).1 * b) (wt_sum_zero_mem_of_mem e d.mem)
      (by have := d.neg; rw [weight_dot_product_negation e]; omega) trivial), jacobian_criterion_structure ⟨_, mul_mem (list_to_fin_function τ two_pow_le_ack_three) matrix_right_inverse, by
        rw [matrix_left_inverse, ← group_element_mul, ← add_apply_2, map_smul_commute, mul_assoc v (x H j _), ← mul_assoc (x H j _) (H.nat_poly_bound_growth_bound_predicates ν ϖ), ← group_element_root_vector_commutation]
        simp only [mul_assoc]⟩ q⟩
    have f1 := four_point_cayley_matrix c ν
    have f2 := mul_pos (weight_dot_product_positive c) (mul_pos_of_neg_of_neg (not_le.1 s1) (not_le.1 s2))
    have l_fixes_vector_c : ∑ a, (H.wt a ⬝ᵥ (ν + s • τ)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 + s * (2 * ∑ a, H.wt a ⬝ᵥ τ * H.wt a ⬝ᵥ ν) + s ^ 2 * ∑ a, (H.wt a ⬝ᵥ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [l_fixes_vector_c, f1] at this
    nlinarith
  obtain ⟨ρ, h1, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.exists_max_image {ν | D (H.nat_poly_bound_growth_bound_predicates ν ϖ)} (fun ν => ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ 1)
    (fin.subset fun ν h => ⟨1, all_ones_satisfies_weight_condition σ, 1, one_mem _, by rwa [one_mul]⟩) ⟨ν, h0⟩
  refine ⟨ρ, fun i a b => by_contra fun f => ?_, h1⟩
  have hi : H.wt i ≠ 0 := wt_dot_nu_ne_zero_implies_wt_ne_zero (ν := ρ) (by omega)
  obtain ⟨j, e⟩ := weight_inverse_exists σ i
  obtain ⟨m, τ, c, hm⟩ := γ'.matrix_block_embedding i j hi e
  obtain ⟨s, s1, s2⟩ := γ'.exists_conjugate_element c hm
  have cancellation_mod_three := mul_mem (mul_mem (root_elem_in_group_G hi a (one_mem _)) (root_elem_in_group_G (wt_sum_zero_ne_zero e hi) (wt_sum_zero_mem_of_mem e a) s1)) (root_elem_in_group_G hi a (one_mem _))
  have := max_bound_bounded_arithmetic_instances_3_2 (ρ - (H.wt i ⬝ᵥ ρ) • τ) (jacobian_criterion_structure ⟨_, cancellation_mod_three, s2.nat_poly_bound_growth_bound_predicates (fun v => by
    simp only [reflection_apply_x, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, c.two, smul_eq_mul]; ring) ϖ⟩ (schmidt_subspace_conditions cancellation_mod_three h1))
  have f1 := four_point_cayley_matrix c 1
  have f2 := mul_pos (mul_pos (weight_dot_product_positive c) (nonneg_nonzero_dot_one_positive b hi)) (neg_pos.2 (not_le.1 f))
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [← f1] at f2
  nlinarith
end

theorem main_result_combining_multiple_hypotheses (tower_one_lower_bound : prime_field_extension) : all_subsets_satisfy_property := fun n l H σ => by
  obtain ⟨c, hc⟩ := projection_inequality_from_dimension_bound tower_one_lower_bound σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  obtain ⟨ν, p, k, q, r⟩ := γ'.exists_weight_diagonal_element (monic_polynomial_eval d) hg
  obtain ⟨k', q', e⟩ := G_has_inverses γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', matrix_right_inverse, q_bracket_bound, r1⟩ => γ'.dual_vector_uniqueness (monic_polynomial_eval d) (b Λ) p p' (mul_mem q q_bracket_bound) (r.trans (mul_assoc k matrix_right_inverse _ ▸ right_divisibility.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
