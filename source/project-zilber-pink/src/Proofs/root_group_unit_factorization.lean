import Proofs.iwasawa_decomposition
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

open IsLocalRing
variable (H Λ R) in
def lead_unit_factorization_property : Prop := ∀ ν, ∀ g ∈ G H Λ (⊤ : Subring R), IsUnit (lead H ν g) →
  ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ p_adic_field_data H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (weight_ker_subgroup Λ ν) (⊤ : Subring R), g = u * m * u'
theorem factorial_unit_implies {c : ℕ} (h : IsUnit (c.factorial : R)) : base_change_data c (⊤ : Subring R) := let ⟨b, hb⟩ := h.exists_left_inv; ⟨b, trivial, hb⟩
theorem factorial_le_tower_exp {c c' : ℕ} (h : c ≤ c') (u : IsUnit (c'.factorial : R)) : IsUnit (c.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem projection_inequality_from_dimension_bound (tower_one_lower_bound : prime_field_extension) (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → graded_hopf_algebra_structure H R ∧ ∀ Λ, lead_unit_factorization_property H R Λ := by
  obtain ⟨c1, h1⟩ := graded_hopp_exists_for_large_factorial σ
  obtain ⟨c2, -, h2⟩ := tower_one_lower_bound n l H σ
  refine ⟨c1 + c2, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (factorial_unit_implies (factorial_le_tower_exp (by omega) u)) ν g ⟨?_, group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
theorem lead_unit_from_inverse_and_weight [IsLocalRing R] (e : g * g' = 1) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ¬IsUnit (g a b)) : IsUnit (lead H ν g) := by
  have d := twoBlockTriangular_det ((residue R).mapMatrix g) (fun a => 0 ≤ H.wt a ⬝ᵥ ν) fun a p b q =>
    (residue_eq_zero_iff _).2 (h a b (by
      have p' : ¬0 ≤ H.wt a ⬝ᵥ ν := p
      have q' : 0 ≤ H.wt b ⬝ᵥ ν := q
      rw [sub_dotProduct]; omega))
  have u : IsUnit ((residue R).mapMatrix g).det := by rw [← RingHom.map_det]; exact (isUnit_det_of_right_inverse e).map _
  rw [d] at u
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  rw [lead, RingHom.map_det]
  exact (isUnit_of_mul_isUnit_left u).ne_zero
theorem vanishing_on_nonpositive_weight (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ p_adic_field_data H Λ ⊤ ν) {a b} (e : a ≠ b) (f : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0) : g a b = 0 := by
  have := ((graded_piece_characterization γ).1 h).2 a b fun z => f.not_gt z.2
  rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
theorem subset_ring_inclusion (h : g ∈ p_adic_field_data H Λ A ν) : g ∈ p_adic_field_data H Λ ⊤ ν :=
  induction_on_U (P := (· ∈ p_adic_field_data H Λ ⊤ ν)) (one_mem _) (fun _ _ b _ _ => x_mem_G_prime b.1 b.2 trivial) (fun _ _ => mul_mem) h
theorem membership_characterization_root_group_frobenius {v} : v ∈ weight_ker_subgroup Λ ν ↔ v ∈ Λ ∧ v ⬝ᵥ ν = 0 := Iff.rfl
theorem mem_G_implies_mem_T (r : PerfectoidData H Λ ν) (h : g ∈ G H (weight_ker_subgroup Λ ν) A) : g ∈ T H A :=
  induction_on_G (Λ := weight_ker_subgroup Λ ν) (P := (· ∈ T H A)) (fun u a => mem_torus_iff_diagonal.2 ⟨u, a, rfl⟩)
    (fun i a b _ _ => (r i a (membership_characterization_root_group_frobenius.1 b).1 (membership_characterization_root_group_frobenius.1 b).2).elim) (fun _ _ => mul_mem) h
theorem graded_hopf_algebra_structure.Iwasawa_decomposition_top [IsLocalRing R] (γ : graded_hopf_algebra_structure H R) (tower_one_lower_bound : lead_unit_factorization_property H R Λ) (hμ : PerfectoidData H Λ μ) (hν : PerfectoidData H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ s ∈ def_root_group_frobenius H Λ ⊤, ∃ v ∈ p_adic_field_data H Λ ⊤ (-ν), ∃ t ∈ T H ⊤, ∃ v' ∈ p_adic_field_data H Λ ⊤ ν, g = u * s * (v * t * v') := by
  obtain ⟨u, a, s, b, y, ⟨one_le_y_x, y2⟩, rfl⟩ := γ.existence_of_decomposition_with_ideal hμ hν (J := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ p_adic_field_data H Λ ⊤ ν})
    ⟨one_mem _, by rw [map_one]; exact one_mem _⟩ (fun i a p q r y hy => ⟨mul_mem (root_elem_in_group_G p q trivial) hy.1, by
      rw [map_mul, map_x_component _ γ.two]
      refine r.elim (fun r => mul_mem (x_mem_G_prime q r trivial) hy.2) fun r => ?_
      rw [(residue_eq_zero_iff _).2 r, x_at_zero_is_one, one_mul]; exact hy.2⟩) hg
  obtain ⟨y', -, e⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights one_le_y_x
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := tower_one_lower_bound ν y one_le_y_x (lead_unit_from_inverse_and_weight e fun a b f => (residue_eq_zero_iff _).1
    (vanishing_on_nonpositive_weight (γ.map (residue R)).tohypothesis_structure_nonzero_weights y2 (fun z => by simp [z] at f) f.le))
  exact ⟨u, a, s, b, v, v1, t, mem_G_implies_mem_T hν t1, v', v2, rfl⟩
section
variable (h2 : IsUnit (2 : A)) {M : sq_matrix n A}
include h2
theorem mapMatrix_preserves_root_group_frobenius_2 (h : M ∈ p_adic_field_data H Λ ⊤ ν) : A.subtype.mapMatrix M ∈ p_adic_field_data H Λ A ν := (U_map_subring_top A h2 _).le ⟨M, h, rfl⟩
theorem G_map_ring_hom (h : M ∈ G H Λ ⊤) : A.subtype.mapMatrix M ∈ G H Λ A := (G_map_subring_top A h2 _).le ⟨M, h, rfl⟩
theorem mapMatrix_preserves_root_group_frobenius_3 (h : M ∈ def_root_group_frobenius H Λ ⊤) : A.subtype.mapMatrix M ∈ def_root_group_frobenius H Λ A :=
  let ⟨a, w, b, c⟩ := h; ⟨G_map_ring_hom h2 a, w, fun s t f => congrArg Subtype.val (b s t f), c⟩
theorem G_over_A_lifts_to_top (h : g ∈ G H Λ A) : ∃ M ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix M :=
  let ⟨M, a, b⟩ := (G_map_subring_top A h2 Λ).ge h; ⟨M, a, b.symm⟩
end
section
variable [IsLocalRing A] (γ : graded_hopf_algebra_structure H A) (tower_one_lower_bound : lead_unit_factorization_property H A Λ)
include γ tower_one_lower_bound
theorem graded_hopf_algebra_structure.Iwasawa_decomposition_subring (hμ : PerfectoidData H Λ μ) (hν : PerfectoidData H Λ ν) (hg : g ∈ G H Λ A) :
    ∃ u ∈ p_adic_field_data H Λ A μ, ∃ s ∈ def_root_group_frobenius H Λ A, ∃ v ∈ p_adic_field_data H Λ A (-ν), ∃ t ∈ T H A, ∃ v' ∈ p_adic_field_data H Λ A ν, g = u * s * (v * t * v') := by
  obtain ⟨M, a, rfl⟩ := G_over_A_lifts_to_top γ.two hg
  obtain ⟨u, a1, s, a2, v, a3, t, a_le_t_minus_invR_times_J_with_Q, v', ackermann_bound_by_A, rfl⟩ := γ.Iwasawa_decomposition_top tower_one_lower_bound hμ hν a
  exact ⟨_, mapMatrix_preserves_root_group_frobenius_2 γ.two a1, _, mapMatrix_preserves_root_group_frobenius_3 γ.two a2, _, mapMatrix_preserves_root_group_frobenius_2 γ.two a3, A.subtype.mapMatrix t, (T_map_subring_top A).le ⟨t, a_le_t_minus_invR_times_J_with_Q, rfl⟩, _,
    mapMatrix_preserves_root_group_frobenius_2 γ.two ackermann_bound_by_A, by simp only [map_mul]⟩
theorem graded_hopf_algebra_structure.theta_proportionality (hg : g ∈ G H Λ A) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ∀ r ∈ A, g a b * r ≠ 1) :
    ∃ u ∈ p_adic_field_data H Λ A (-ν), ∃ m ∈ G H (weight_ker_subgroup Λ ν) A, ∃ u' ∈ p_adic_field_data H Λ A ν, g = u * m * u' := by
  obtain ⟨M, a, rfl⟩ := G_over_A_lifts_to_top γ.two hg
  obtain ⟨M', -, e⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights a
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := tower_one_lower_bound ν M a (lead_unit_from_inverse_and_weight e fun a b f z => let ⟨r, r1, r2⟩ := unit_has_inverse_in_subring z; h a b f r r1 r2)
  exact ⟨_, mapMatrix_preserves_root_group_frobenius_2 γ.two v1, _, G_map_ring_hom γ.two t1, _, mapMatrix_preserves_root_group_frobenius_2 γ.two v2, by simp only [map_mul]⟩
end

variable {ϖ : Rˣ} {r : ℤ}
theorem uniformizer_power_in_A (h : ϖ.1 ∈ A) (hr : 0 ≤ r) : (ϖ ^ r).1 ∈ A := by
  lift r to ℕ using hr; rw [_root_.zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h _
theorem alt_denominator_iff (h : ϖ.1 ∈ A) (h' : ϖ⁻¹.1 ∉ A) : (ϖ ^ r).1 ∈ A ↔ 0 ≤ r := ⟨fun a => by_contra fun f => h' (by
  have := mul_mem a (uniformizer_power_in_A h (r := -r - 1) (by omega))
  rwa [← Units.val_mul, ← _root_.zpow_add, show r + (-r - 1) = -1 by ring, _root_.zpow_neg_one] at this), uniformizer_power_in_A h⟩
theorem mul_inverse_eq_one (ν) (ϖ : Rˣ) : H.nat_poly_bound_growth_bound_predicates ν ϖ * H.nat_poly_bound_growth_bound_predicates (-ν) ϖ = 1 := by rw [add_apply_2, add_neg_cancel]; simp [graded_structure.nat_poly_bound_growth_bound_predicates]
theorem mem_T (ν) (ϖ : Rˣ) : H.nat_poly_bound_growth_bound_predicates ν ϖ ∈ T H (⊤ : Subring R) := diagonal_of_coroot (H := H) ν ϖ ▸ diagonal_in_full_torus _
theorem spanning_communicator_condition.nat_poly_bound_growth_bound_predicates {w : integer_vector_equiv l} (h : spanning_communicator_condition H w g) (e : ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν) (ϖ : Rˣ) : g * H.nat_poly_bound_growth_bound_predicates ν ϖ = H.nat_poly_bound_growth_bound_predicates μ ϖ * g := Matrix.ext fun a b => by
  rw [graded_structure.nat_poly_bound_growth_bound_predicates, graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a = w (H.wt b)
  · rw [f, e, mul_comm]
  · rw [h a b f, zero_mul, mul_zero]
theorem commute_orthogonal (h : g ∈ G H Λ A) (k : ∀ v ∈ Λ, v ⬝ᵥ ν = 0) (ϖ : Rˣ) : g * H.nat_poly_bound_growth_bound_predicates ν ϖ = H.nat_poly_bound_growth_bound_predicates ν ϖ * g := Matrix.ext fun a b => by
  rw [graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a - H.wt b ∈ Λ
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (k _ f)), mul_comm]
  · rw [G_subset h a b f, zero_mul, mul_zero]
theorem dual_rep (w : integer_vector_equiv l) (ν : Fin l → ℤ) : ∃ μ, ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν := by
  refine ⟨fun k => w.symm (Pi.single k 1) ⬝ᵥ ν, fun v => ?_⟩
  conv_rhs => rw [← w.symm_apply_apply v, pi_eq_sum_univ' (w v), map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
variable (H Λ A) in
def right_divisibility (a b : sq_matrix n R) : Prop := ∃ k ∈ G H Λ A, a = b * k
variable {a b c : sq_matrix n R}
theorem right_divisibility.rfl : right_divisibility H Λ A a a := ⟨1, one_mem _, (mul_one _).symm⟩
theorem right_divisibility.of_equality (h : a = b) : right_divisibility H Λ A a b := h ▸ .rfl
theorem right_divisibility.trans (h : right_divisibility H Λ A a b) (h' : right_divisibility H Λ A b c) : right_divisibility H Λ A a c :=
  let ⟨_, p, q⟩ := h; let ⟨_, p', q'⟩ := h'; ⟨_, mul_mem p' p, by rw [q, q', mul_assoc]⟩
theorem right_divisibility.symm (h : right_divisibility H Λ A a b) (γ : hypothesis_structure_nonzero_weights H R) : right_divisibility H Λ A b a :=
  let ⟨_, p, q⟩ := h; let ⟨k, p', q'⟩ := G_has_inverses γ p; ⟨k, p', by rw [q, mul_assoc, q', mul_one]⟩
theorem right_divisibility.mul (h : right_divisibility H Λ A a b) (c : sq_matrix n R) : right_divisibility H Λ A (c * a) (c * b) := let ⟨k, p, q⟩ := h; ⟨k, p, by rw [q, mul_assoc]⟩
theorem equiv_torus_element (h : ϖ.1 ∈ A) (hg : g ∈ U H A Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) :
    right_divisibility H Λ A (g * H.nat_poly_bound_growth_bound_predicates ν ϖ) (H.nat_poly_bound_growth_bound_predicates ν ϖ) := by
  obtain ⟨y, one_le_y_x, y2⟩ := conjugation_into_submonoid (g := H.nat_poly_bound_growth_bound_predicates (-ν) ϖ) (G H Λ A) (fun i p q s t => ⟨_, root_elem_in_group_G p (k i p q).1 (mul_mem (uniformizer_power_in_A h (by
    have := (k i p q).2; rw [dotProduct_neg]; omega)) t), group_element_root_vector_commutation _ _ i s⟩) hg
  exact ⟨y, one_le_y_x, by rw [← one_mul g, ← mul_inverse_eq_one (H := H) ν ϖ, mul_assoc _ _ g, y2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (mul_inverse_eq_one ν ϖ), mul_one]⟩
theorem equiv_torus_element_T (hg : g ∈ T H A) : right_divisibility H Λ A (g * H.nat_poly_bound_growth_bound_predicates ν ϖ) (H.nat_poly_bound_growth_bound_predicates ν ϖ) := ⟨g, torus_in_group_G hg, (torus_weight_shifted_refl hg).nat_poly_bound_growth_bound_predicates (fun _ => _root_.rfl) ϖ⟩
theorem graded_hopf_algebra_structure.exists_conjugate_element (γ : graded_hopf_algebra_structure H A) (c : weight_pair_condition H i j m ν) (hm : IsUnit (m : A)) : ∃ b ∈ A, spanning_communicator_condition H (zeta_norm_bounds _ ν c.two) (x H i 1 * x H j b * x H i 1) := by
  obtain ⟨p, hp, up⟩ := unit_factor_two γ.tohypothesis_structure_nonzero_weights hm
  obtain ⟨r, r1, r2⟩ := unit_has_inverse_in_subring up
  have minimum_exponential_sum_implies_zero_derivative : A.subtype p * r = 1 := r2
  exact ⟨-r, neg_mem r1, quadratic_form_identity_root_group_frobenius (γ.map A.subtype).tohypothesis_structure_nonzero_weights c (p := A.subtype p)
    (by simpa only [map_mul, map_ofNat, map_intCast] using congrArg A.subtype hp) (by linear_combination -minimum_exponential_sum_implies_zero_derivative)⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
