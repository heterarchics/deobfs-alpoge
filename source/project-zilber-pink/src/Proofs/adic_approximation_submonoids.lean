import Proofs.adic_approximation_units
import Proofs.congruence_subgroup_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix data_bundle_almost_complex_lattice_automorphic K
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N m : ℕ} {a b k t t' κ γ η : sq_matrix D.n (contraction_like_map p)} {q : primes_neq_p p}

theorem epsilon_approximation_by_adjoin (h : m ≠ 0) : ∀ x : contraction_like_map p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : primes_neq_p p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : contraction_like_map p) (q : primes_neq_p p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : primes_neq_p p => norm_self_positive q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, one_le_y_x⟩ : ∃ y : contraction_like_map p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : primes_neq_p p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : primes_neq_p p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, one_le_y_x q⟩ : ℤ_[q.1.1]) (norm_self_positive q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (one_le_y_x q)).trans_eq (p_is_nonunit hl ⟨q.1, c⟩).symm]
theorem membership_divisibility_monotone (h : M ∣ N) (u : k ∈ unit_approximation_set D p N) : k ∈ unit_approximation_set D p M := ⟨u.1, equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 u.2.1 q).mono (norm_monotone_divisibility q h), u.2.2⟩
theorem conjugate_power_identity_adic_approximation_submonoids (h : a * a⁻¹ = 1) (j : ℕ) : (a⁻¹ * γ * a) ^ j = a⁻¹ * γ ^ j * a := (map_pow (matrix_conjugate (mul_eq_one_comm.1 h) h) γ j).symm
theorem conjugate_power_preserves_property (h : unit_norm_condition_p_adic_valuation_galois_2 1 (a⁻¹ * γ * a)) (j : ℕ) : unit_norm_condition_p_adic_valuation_galois_2 1 (a⁻¹ * γ ^ j * a) := by
  obtain ⟨o, u, h1, h2⟩ := h
  rw [← conjugate_power_identity_adic_approximation_submonoids (mul_nonsing_inv _ (isUnit_of_mul_isUnit_right (det_mul (a⁻¹ * γ) a ▸ (isUnit_iff_isUnit_det _).1 u))), unit_norm_condition_p_adic_valuation_galois_2,
    ← Matrix.inv_pow']
  simp only [Nat.cast_one, one_smul, integral_iff_unit_everywhere] at h1 h2 ⊢
  exact ⟨o, u.pow j, fun q => (h1 q).pow j, fun q => (h2 q).pow j⟩

variable [Fact p.Prime]
variable (D p) in
theorem zmod_char_group_homomorphism (h : m ≠ 0) : ∃ cl : sq_matrix D.n (contraction_like_map p) → sq_matrix D.n (ZMod m), ∀ a b, p_adic_approximation_p_adic_valuation_galois_2 1 a 0 → p_adic_approximation_p_adic_valuation_galois_2 1 b 0 → cl a = cl b → p_adic_approximation_p_adic_valuation_galois_2 m a b := by
  choose! z hz using epsilon_approximation_by_adjoin (p := p) h
  have k : ∀ a : sq_matrix D.n (contraction_like_map p), p_adic_approximation_p_adic_valuation_galois_2 1 a 0 → p_adic_approximation_p_adic_valuation_galois_2 m (semiconj_map p (map_int_to_rat (a.map z))) a := fun a u i j q =>
    (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz _ (fun q => integral_iff_unit_everywhere.1 u q i j) q)
  exact ⟨fun a => (a.map z).map Int.cast, fun a b u v e => equiv_iff_valuation.2 fun q => ((equiv_iff_valuation.1 (k a u) q).symm.trans (equiv_iff_valuation.1 (congruent_implies_prime_congruence hasDerivAt_product_scaled
    fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j).symm) q)).trans (equiv_iff_valuation.1 (k b v) q)⟩
theorem membership_closed_under_power (h : k ∈ unit_approximation_set D p M) (j : ℕ) : k ^ j ∈ unit_approximation_set D p M := by
  induction j with
  | zero => rw [pow_zero]; exact one_in_modular_set
  | succ j ih => rw [pow_succ]; exact modular_set_mul_closed ih h

variable {C : D.galois_descent_data_approximation_admissibility} {e : p_adic_data_structure D C p} {P Q T P' Q' : triplet_structure e}
def equivalence_relation_def_adic_approximation_submonoids (P Q : triplet_structure e) : Prop := ∃ d α, Nat.Coprime d p ∧ multiplier_structure D D d α ∧ Q.y = transpose_2 α P.y ∧ Q.a = semiconj_map p α * P.a
theorem eq' (h : Eq P Q) : equivalence_relation_def_adic_approximation_submonoids P Q := let ⟨d, c, α, a, b, f, _⟩ := h; ⟨d, α, c, a, b, f⟩
theorem component_equality_implies_equivalence (h : Q.y = P.y) (h' : Q.a = P.a) : equivalence_relation_def_adic_approximation_submonoids P Q :=
  ⟨1, 1, Nat.coprime_one_left p, positive_d, h.trans (hom_identity_action _).symm, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul, h']⟩
theorem equivalence_relation_def_adic_approximation_submonoids.symm (h : equivalence_relation_def_adic_approximation_submonoids P Q) : equivalence_relation_def_adic_approximation_submonoids Q P := let ⟨d, _, c, a, b, f⟩ := h
  ⟨d, _, c, inv_integral_extension_automorphism a, by rw [b, ← hom_composition_action, left_inv_2 a, hom_identity_action], by rw [f, ← mul_assoc, inv_det_mul_det_eq_one a, one_mul]⟩
theorem equivalence_relation_def_adic_approximation_submonoids.trans (h : equivalence_relation_def_adic_approximation_submonoids P Q) (h' : equivalence_relation_def_adic_approximation_submonoids Q T) : equivalence_relation_def_adic_approximation_submonoids P T := let ⟨_, _, c, a, b, f⟩ := h; let ⟨_, _, c', a', b', f'⟩ := h'
  ⟨_, _, c'.mul_left c, mul_integral_extension_automorphism_3 a' a, by rw [b', b, hom_composition_action], by rw [f', f, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc]⟩
theorem equivalence_relation_def_adic_approximation_submonoids.mul_preservation (h : equivalence_relation_def_adic_approximation_submonoids P Q) (η) : equivalence_relation_def_adic_approximation_submonoids (P.mul_preservation η) (Q.mul_preservation η) := let ⟨d, α, c, a, b, f⟩ := h
  ⟨d, α, c, a, b, (congrArg (· * η) f).trans (mul_assoc _ _ _)⟩
theorem equivalence_relation_def_adic_approximation_submonoids.eq (h : equivalence_relation_def_adic_approximation_submonoids P Q) : ∃ E, Eq P ⟨Q.y, Q.a, E⟩ := let ⟨d, α, c, a, b, f⟩ := h
  ⟨P.E * le_pow_base_bound α⁻¹, d, c, α, a, b, f, by rw [Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, left_inv_2 a, one_integral_extension_automorphism, Matrix.mul_one]⟩
theorem equivalence_relation_def_adic_approximation_submonoids.integral_at_top (h : equivalence_relation_def_adic_approximation_submonoids P Q) (o : P.base_change_data) : Q.base_change_data := let ⟨_, _, _, a, b, f⟩ := h
  ⟨by rw [b]; exact e.extract_witness_from_existential_bounded_field_degree_framework _ _ _ a o.1, by rw [f]; exact target_set_mul_closed (alpha_construction_in_target_set a) o.2⟩
theorem rel_from_delta_conditions {δ : gl_int D.n} (g : δ ∈ D.tag_of 3) (h : Q.y = multiplicative_action_instance δ P.y) (h' : Q.a = semiconj_map p (int_vec_to_rat δ) * P.a) : equivalence_relation_def_adic_approximation_submonoids P Q :=
  ⟨1, _, Nat.coprime_one_left p, unit_for g, h.trans (hom_group_action_equiv _ _).symm, h'⟩
theorem rel_implies (h : equivalence_relation_def_adic_approximation_submonoids P P') (h' : equivalence_relation_def_adic_approximation_submonoids Q Q') (r : approximable_by_witness P' Q') : approximable_by_witness P Q :=
  let ⟨_, _, a, b, c⟩ := r; let ⟨_, a'⟩ := (h.trans (eq' a)).eq; let ⟨_, b'⟩ := (h'.trans (eq' b)).eq
  ⟨_, _, a', b', c⟩
theorem implies_adic_approximation_submonoids (r : approximable_by_witness P Q) : P.base_change_data := by
  obtain ⟨P', Q', a, -, c, h⟩ := r
  obtain ⟨δ, g, ⟨i, s, -⟩, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  exact ((eq' a).trans (rel_from_delta_conditions (Q := ⟨_, _, P.E⟩) g rfl rfl)).symm.integral_at_top ⟨⟨i, s⟩, target_set_mul_closed (alpha_construction_in_target_set (unit_for g)) c.1⟩
theorem implies_y_in_X (o : P.base_change_data) : P.y ∈ D.X := let ⟨_, c⟩ := o.1; c.1
theorem mul_p_adic_valuation_galois_2_5 (P : triplet_structure e) (a b) : (P.mul_preservation a).mul_preservation b = P.mul_preservation (a * b) := congrArg (triplet_structure.mk P.y · P.E) (mul_assoc _ _ _)
theorem one_p_adic_valuation_galois_2_2 (P : triplet_structure e) : P.mul_preservation 1 = P := congrArg (triplet_structure.mk P.y · P.E) (mul_one _)
theorem growth_factor_growth_sequence_moments {κ : Type} {x x' : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x x') (j i) : x' j / x' i = x j / x i :=
  let ⟨_, z, e⟩ := h; e ▸ mul_div_mul_left _ _ z
theorem invariant_under_transform {δ δ' : gl_int D.n} (g : δ ∈ D.tag_of 3) (g' : δ' ∈ D.tag_of 3) {y y'} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (h : matrix_degree_bounded.multiplicative_submultiplicative e.w C 3 0 (multiplicative_action_instance δ y) (multiplicative_action_instance δ' y')) : matrix_degree_bounded.multiplicative_submultiplicative e.w C 3 0 y y' := by
  have k : ∀ δ ∈ D.tag_of 3, ∀ y ∈ D.X, ∀ i, matrix_degree_bounded.matrix_inverse_data e.w C i (multiplicative_action_instance δ y) → matrix_degree_bounded.matrix_inverse_data e.w C i y ∧
      ∀ j, C.θ 3 (multiplicative_action_instance δ y) j / C.θ 3 (multiplicative_action_instance δ y) i = C.θ 3 y j / C.θ 3 y i := fun δ g y m i ⟨a, b, c, f⟩ => by
    have r := fun j => growth_factor_growth_sequence_moments (((C.base 3 three_pos dvd_rfl).1.sep y m _ a).2 ⟨δ, g, rfl⟩) j i
    simp only [r] at c f
    exact ⟨⟨m, fun z => one_ne_zero ((div_self b).symm.trans ((r i).trans (by rw [z, zero_div]))), c, f⟩, r⟩
  obtain ⟨i, a, b, c⟩ := (e.M_of.red _ _).1 h
  simp only [(k δ g y m i a).2, (k δ' g' y' m' i b).2] at c
  exact (e.M_of.red _ _).2 ⟨i, (k δ g y m i a).1, (k δ' g' y' m' i b).1, c⟩
def period_domain_seminorm_axiom_bundle (P P' : triplet_structure e) : Prop := ∃ u u', C.is_Galois_equivariant_pair e.v.σ P.y P'.y u ∧ structure_good_function u u' ∧ P'.a = u' * P.a
theorem period_domain_seminorm_axiom_bundle.mul_preservation (h : period_domain_seminorm_axiom_bundle P P') (η) : period_domain_seminorm_axiom_bundle (P.mul_preservation η) (P'.mul_preservation η) := let ⟨u, u', a, b, c⟩ := h
  ⟨u, u', a, b, (congrArg (· * η) c).trans (mul_assoc _ _ _)⟩
theorem reindex_eq_standard {V : ValuationSubring ℂ} (x y : V) : IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
omit [Fact p.Prime] in
theorem sigma_iterate_residue_power (e : Loc p) (x : e.w.V) (j : ℕ) : ∃ m : (e.v.σ ^ j) x ∈ e.w.V,
    IsLocalRing.residue _ (⟨_, m⟩ : e.w.V) = IsLocalRing.residue _ x ^ p ^ j := by
  induction j with
  | zero => exact ⟨x.2, (pow_one _).symm⟩
  | succ j ih =>
    obtain ⟨m, h⟩ := ih
    rw [pow_succ', pow_succ p, pow_mul, ← h, ← map_pow]
    exact ⟨(e.valuation_power_set_bound _).2 ((e.v.fr _).1.trans_le ((e.valuation_power_set_bound _).1 m)), (reindex_eq_standard _ _).2 (sigma_is_unit e _ m)⟩

variable (h3 : 3 < p)
include h3
theorem mem_via_pairing (u : a ∈ unit_approximation_set D p 1) (v : b ∈ unit_approximation_set D p 1) (h : p_adic_approximation_p_adic_valuation_galois_2 m a b) : a * b⁻¹ ∈ unit_approximation_set D p m :=
  have w := modular_set_mul_closed u (inverse_in_level_set h3 v)
  ⟨w.1, equiv_iff_valuation.2 fun q => by
    rw [← right_inverse_in_units_set h3 v.1, ← sub_mul, ← mul_one ‖_‖]; exact (equiv_iff_valuation.1 h q).mul (integral_iff_unit_everywhere.1 v.2.2 q) (norm_nonneg _) one_pos.le, w.2.2⟩
theorem scaled_conjugate_in_level_3 (u : t ∈ transfer_structure_congruence D p) (u' : t' ∈ transfer_structure_congruence D p) (h : unit_norm_condition_p_adic_valuation_galois_2 N t) (h' : unit_norm_condition_p_adic_valuation_galois_2 N t') (c : p_adic_approximation_p_adic_valuation_galois_2 (3 * N ^ 2) ((N : contraction_like_map p) • t) ((N : contraction_like_map p) • t'))
    (v : κ ∈ unit_approximation_set D p (3 * N ^ 2)) : t * κ * t'⁻¹ ∈ unit_approximation_set D p 3 := by
  have k : ∀ t t' κ : sq_matrix D.n (contraction_like_map p), t' ∈ transfer_structure_congruence D p → unit_norm_condition_p_adic_valuation_galois_2 N t → unit_norm_condition_p_adic_valuation_galois_2 N t' → κ ∈ unit_approximation_set D p (3 * N ^ 2) → ∀ q : primes_neq_p p,
      norm_bounded_by_p_adic_valuation_galois_2 q ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖ ((N : contraction_like_map p) • t - (N : contraction_like_map p) • t') → norm_bounded_by_p_adic_valuation_galois_2 q ‖((3 : ℕ) : ℚ_[q.1.1])‖ (t * κ * t'⁻¹ - 1) := by
    intro t t' κ u' h h' v q c
    have o := norm_self_positive q h.1
    have c' : norm_bounded_by_p_adic_valuation_galois_2 q (‖(N : ℚ_[q.1.1])‖⁻¹ * ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖) (t - t') := fun i j => by
      rw [le_inv_mul_iff₀ o, ← norm_mul]
      rw [← smul_sub] at c
      exact c i j
    have := ((((membership_char_q_scaled h.1).1 h.2.2.1 q).mul (equiv_iff_valuation.1 v.2.1 q) (by positivity) (norm_nonneg _)).add c').mul
      ((membership_char_q_scaled h.1).1 h'.2.2.2 q) (by positivity) (by positivity)
    rw [mul_sub, mul_one, sub_add_sub_cancel, sub_mul, right_inverse_in_units_set h3 u'] at this
    exact this.mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp))
  refine ⟨target_set_mul_closed (target_set_mul_closed u v.1) (inverse_in_units_set h3 u').2, equiv_iff_valuation.2 fun q => k _ _ _ u' h h' v q (equiv_iff_valuation.1 c q), integral_iff_unit_everywhere.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (right_inverse_in_units_set h3 u'), ← mul_assoc]
  exact (k _ _ _ u h' h (inverse_in_level_set h3 v) q (equiv_iff_valuation.1 c q).symm).integral_of_close_and_integral (nat_le_pow_T q 3) rho_identity_quotient_lift_trivial
theorem power_factorial_in_level_set (g : γ ∈ transfer_structure_congruence D p) (h : ∀ j, unit_norm_condition_p_adic_valuation_galois_2 N (γ ^ j)) : γ ^ ((3 * N ^ 2) ^ (D.n * D.n)).factorial ∈ unit_approximation_set D p 3 := by
  haveI : NeZero (3 * N ^ 2) := ⟨(mul_pos three_pos (pow_pos (h 0).1 2)).ne'⟩
  obtain ⟨cl, hc⟩ := zmod_char_group_homomorphism D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, n, c⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin ((3 * N ^ 2) ^ (D.n * D.n) + 1) =>
    cl ((N : contraction_like_map p) • γ ^ i.1)) (by simp [Matrix, pow_mul])
  generalize (3 * N ^ 2) ^ (D.n * D.n) = K at i j n c
  wlog l : j < i generalizing i j
  · exact this j i n.symm c.symm (n.lt_or_gt.resolve_right l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.2))
  have := scaled_conjugate_in_level_3 h3 (mem_set_pow_closed g _) (mem_set_pow_closed g _) (h _) (h _) (hc _ _ (h _).2.2.1 (h _).2.2.1 c) one_in_modular_set
  rw [mul_one, ← pow_sub_mul_pow γ (le_of_lt l : j.1 ≤ i.1), mul_assoc, right_inverse_in_units_set h3 (mem_set_pow_closed g _), mul_one] at this
  rw [hs, pow_mul]
  exact membership_closed_under_power this s
theorem relation_preserves_level_membership (h : equivalence_relation_def_adic_approximation_submonoids P Q) (u : P.a ∈ unit_approximation_set D p 3) (v : Q.a ∈ unit_approximation_set D p 3) : ∃ δ ∈ D.tag_of 3, Q.y = multiplicative_action_instance δ P.y := by
  obtain ⟨d, α, c, a, b, f⟩ := h
  have := modular_set_mul_closed v (inverse_in_level_set h3 u)
  rw [f, mul_assoc, right_inverse_in_units_set h3 u.1, mul_one] at this
  obtain ⟨δ, g, rfl⟩ := lift_to_set_member a c three_pos (abs_le_one_cases h3) this
  exact ⟨δ, g, b.trans (hom_group_action_equiv _ _)⟩
theorem existence_scaled_bound (r : approximable_by_witness P Q) (u : P.a ∈ unit_approximation_set D p 3) (v : Q.a ∈ unit_approximation_set D p 3) (m : Q.y ∈ D.X) : matrix_degree_bounded.multiplicative_submultiplicative e.w C 3 0 P.y Q.y := by
  have o := implies_y_in_X (implies_adic_approximation_submonoids r)
  obtain ⟨P', Q', a, b, c, h⟩ := r
  have := modular_set_mul_closed (unit_in_level_set h3 (k := Q'.a * P'.a⁻¹) fun M m l => (h M m l).imp fun δ g => ⟨g.1, equiv_iff_valuation.2 fun q => by
    have := ((equiv_iff_valuation.1 g.2.2 q).mono (norm_monotone_divisibility q (dvd_mul_left M 3))).mul (integral_iff_unit_everywhere.1 c.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, mul_assoc, right_inverse_in_units_set h3 c.1, mul_one] at this⟩) c
  rw [mul_assoc, left_inverse_in_units_set h3 c.1, mul_one] at this
  obtain ⟨δ, g, s, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨δ₁, g₁, e₁⟩ := relation_preserves_level_membership h3 (eq' a) u c
  obtain ⟨δ₂, g₂, e₂⟩ := relation_preserves_level_membership h3 (eq' b) v this
  rw [e₁, e₂, ← hom_group_action_equiv, ← hom_group_action_equiv δ₁, ← hom_composition_action, ← character_mul_homomorphism, hom_group_action_equiv] at s
  exact invariant_under_transform (mul_mem g g₁) g₂ o m s
theorem existence_of_transformed_point (o : P.base_change_data) : ∃ P', period_domain_seminorm_axiom_bundle P P' ∧ (P.a ∈ unit_approximation_set D p 3 → P'.a ∈ unit_approximation_set D p 3) ∧ valid_params_probabilistic_independence_bounds (fun i => e.v.σ (C.θ 3 P.y i)) (C.θ 3 P'.y) :=
  let ⟨y, u, m, c⟩ := exists_transition_and_convergence e (implies_y_in_X o); let ⟨u', a, b⟩ := exists_u_prime_in_set h3 e m
  ⟨⟨y, u' * P.a, P.E⟩, ⟨u, u', m, b, rfl⟩, modular_set_mul_closed a, c⟩
theorem relation_transitivity_via_common_source (h : period_domain_seminorm_axiom_bundle P P') (h' : period_domain_seminorm_axiom_bundle P Q') : equivalence_relation_def_adic_approximation_submonoids P' Q' := by
  obtain ⟨u, u', a, b, c⟩ := h
  obtain ⟨v, v', a', b', c'⟩ := h'
  obtain ⟨δ, g, e1, e2⟩ := (transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) _ _ _ _ a).2.1 1 (one_mem _) _ v (by
    rw [← hom_group_action_equiv, show int_vec_to_rat (1 : gl_int D.n) = 1 from L.gl_int_to_matrix_R_one, hom_identity_action]; exact a')
  refine rel_from_delta_conditions g e1 (c'.trans (by
    rw [c, ← mul_assoc]
    refine congrArg (· * _) (prime_gt_three_implies_equal hasDerivAt_product_scaled h3 fun M l => equiv_iff_valuation.2 fun q => ?_)
    have := equiv_iff_valuation.1 (congruent_implies_prime_congruence hasDerivAt_product_scaled (e2 M l.1)) q
    rw [Units.val_one, mul_one, mul_integral_extension_automorphism_2, map_preserves_multiplication_p_adic_valuation_galois_2] at this
    exact ((equiv_iff_valuation.1 (b' M l.1 l.2.2) q).symm.trans this).trans ((integral_zero_diff (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 (b M l.1 l.2.2) q)
      (norm_nonneg _) (int_reduction_norm_bounded _) b.int)))

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
