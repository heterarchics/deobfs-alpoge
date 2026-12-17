import Proofs.commutator_approximation_props
import Proofs.matrix_factorization_identities
import Proofs.loc_integral_matrix_conds
import Proofs.integral_extension_automorphism_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling)
variable {p n m N N' M : ℕ} {a b : sq_matrix n (contraction_like_map p)} {q : primes_neq_p p} {r : ℝ}

theorem epsilon_approximation_by_adjoin (h : m ≠ 0) : ∀ x : contraction_like_map p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : primes_neq_p p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : contraction_like_map p) (q : primes_neq_p p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : primes_neq_p p => K.norm_self_positive q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, one_le_y_x⟩ : ∃ y : contraction_like_map p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : primes_neq_p p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : primes_neq_p p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, one_le_y_x q⟩ : ℤ_[q.1.1]) (K.norm_self_positive q hl.pos)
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
theorem integer_matrix_congruence_mod_p (h : m ≠ 0) (u : p_adic_approximation_p_adic_valuation_galois_2 1 a 0) : ∃ A : sq_matrix n ℤ, p_adic_approximation_p_adic_valuation_galois_2 m (semiconj_map p (map_int_to_rat A)) a := by
  choose z hz using fun i j => epsilon_approximation_by_adjoin h (a i j) fun q => unit_criterion_iff.1 u q i j
  exact ⟨.of z, fun i j q => (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz i j q)⟩
theorem congruent_mod_N_iff_map_zmod (hp : p.Prime) {A B : sq_matrix n ℤ} (h : congruent_mod_n M A B) : p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat A)) (semiconj_map p (map_int_to_rat B)) := by
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using h
  refine equiv_of_eqv hp ⟨0, .of Z, Matrix.ext fun i j => ?_⟩
  simpa [map_int_to_rat] using congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
theorem iff_exists_scaled (h : 0 < N) : norm_bounded_by_p_adic_valuation_galois_2 q (‖(N : ℚ_[q.1.1])‖ * r) ((N : contraction_like_map p) • a) ↔ norm_bounded_by_p_adic_valuation_galois_2 q r a := forall₂_congr fun i j =>
  (iff_of_eq (congrArg (· ≤ _) (norm_mul (N : ℚ_[q.1.1]) (a i j q)))).trans (mul_le_mul_iff_right₀ (K.norm_self_positive q h))
theorem congruence_respects_equality (e : a = b) (h : norm_bounded_by_p_adic_valuation_galois_2 q r b) : norm_bounded_by_p_adic_valuation_galois_2 q r a := e ▸ h
theorem mul_totalDegree_le_add (h : unit_norm_condition_p_adic_valuation_galois_2 N a) (h' : unit_norm_condition_p_adic_valuation_galois_2 N' b) : unit_norm_condition_p_adic_valuation_galois_2 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  unit_criterion_iff.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (unit_criterion_iff.1 h.2.2.1 q).hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 h'.2.2.1 q),
  unit_criterion_iff.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (unit_criterion_iff.1 h'.2.2.2 q).hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 h.2.2.2 q)⟩
abbrev U (n p : ℕ) := (sq_matrix n (contraction_like_map p))ˣ
def dual_basis_pair_for_submodule (N : ℕ) (u : U n p) : Prop := unit_norm_condition_p_adic_valuation_galois_2 N u.1
variable {g u x y : U n p}
theorem omega_T_property : dual_basis_pair_for_submodule N u ↔ 0 < N ∧ ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • u.1) ∧ norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • u⁻¹.1) := by
  simp only [dual_basis_pair_for_submodule, unit_norm_condition_p_adic_valuation_galois_2, unit_criterion_iff, u.isUnit, true_and, coe_units_inv, forall_and]
theorem unit_norm_condition_at_one_iff : dual_basis_pair_for_submodule 1 u ↔ ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 u.1 ∧ norm_bounded_by_p_adic_valuation_galois_2 q 1 u⁻¹.1 := by simp only [omega_T_property, one_pos, true_and, Nat.cast_one, one_smul]
theorem dual_basis_pair_for_submodule.mul (h : dual_basis_pair_for_submodule N x) (h' : dual_basis_pair_for_submodule N' y) : dual_basis_pair_for_submodule (N * N') (x * y) := mul_totalDegree_le_add h h'
theorem dual_basis_pair_for_submodule.action_preserves_membership (h : dual_basis_pair_for_submodule N x) : dual_basis_pair_for_submodule N x⁻¹ := omega_T_property.2 ⟨h.1, fun q => ((omega_T_property.1 h).2 q).symm⟩
theorem dual_basis_pair_for_submodule.of_exists_and_bound (h : dual_basis_pair_for_submodule N x) (e : x = y) (e' : N = N' := by ring) : dual_basis_pair_for_submodule N' y := e ▸ e' ▸ h
variable (p) in
def rational_units_to_U_map : (sq_matrix n ℚ)ˣ →* U n p := Units.map (to_rat_alg_hom p).mapMatrix.toMonoidHom
theorem rho_quotient_smul_compat {α : sq_matrix n ℚ} (h : ∃ A, map_int_to_rat A = (N : ℚ) • α) : norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • semiconj_map p α) :=
  let ⟨A, e⟩ := h; map_commutes_with_nsmul (p := p) N α ▸ e ▸ int_reduction_norm_bounded A
theorem unit_val_is_unit_conjugate {α : (sq_matrix n ℚ)ˣ} (h : is_clearable_by_scaling N α.1) : dual_basis_pair_for_submodule N (rational_units_to_U_map p α) := let ⟨a, _, A, B, c, d⟩ := h
  omega_T_property.2 ⟨a, fun _ => ⟨rho_quotient_smul_compat ⟨A, c⟩, rho_quotient_smul_compat (α := α⁻¹.1) ⟨B, coe_units_inv α ▸ d⟩⟩⟩
theorem is_clearable_by_scaling.lift_mul_invariance {α : sq_matrix n ℚ} (h : is_clearable_by_scaling N α) : IsUnit α := (isUnit_iff_isUnit_det _).2 h.2.1.isUnit
theorem conjugate_unit_transfer (h : dual_basis_pair_for_submodule N g) (c : norm_bounded_by_p_adic_valuation_galois_2 q ‖((N ^ 2 : ℕ) : ℚ_[q.1.1])‖ (a - b)) (i : norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹.1 * b * g.1)) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹.1 * a * g.1) := by
  refine norm_bounded_by_p_adic_valuation_galois_2.integral_of_close_and_integral ((iff_exists_scaled (pow_pos h.1 2)).1 ?_) le_rfl i
  have := (((omega_T_property.1 h).2 q).2.mul c one_pos.le (norm_nonneg _)).mul ((omega_T_property.1 h).2 q).1 (by positivity) one_pos.le
  rwa [one_mul, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, ← pow_two, mul_sub, sub_mul] at this
theorem conjugation_of_identity (h : dual_basis_pair_for_submodule N g) (c : p_adic_approximation_p_adic_valuation_galois_2 (N ^ 2) x.1 1) (q) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * x * g).1 :=
  conjugate_unit_transfer h (equiv_iff_valuation.1 c q) (by rw [mul_one, g.inv_mul]; exact rho_identity_quotient_lift_trivial)
theorem coeff_is_integral (h : dual_basis_pair_for_submodule N x) (c : ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q ‖((N * (N * M) : ℕ) : ℚ_[q.1.1])‖ ((N : contraction_like_map p) • y.1 - (N : contraction_like_map p) • x.1)) :
    p_adic_approximation_p_adic_valuation_galois_2 M (x⁻¹ * y).1 1 := equiv_iff_valuation.2 fun q => (iff_exists_scaled h.1).1 ((iff_exists_scaled h.1).1 (by
  have := ((omega_T_property.1 h).2 q).2.mul (c q) one_pos.le (norm_nonneg _)
  rwa [one_mul, ← smul_sub, smul_mul_assoc, mul_smul_comm, mul_sub, x.inv_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at this))
theorem exp (hp : p.Prime) (h : ∀ j, dual_basis_pair_for_submodule N (u ^ j)) (m0 : 0 < M) : ∃ m, p_adic_approximation_p_adic_valuation_galois_2 M (u ^ (m + 1)).1 1 ∧ p_adic_approximation_p_adic_valuation_galois_2 M (u ^ (m + 1))⁻¹.1 1 := by
  haveI : NeZero (N * (N * M)) := ⟨(mul_pos (h 0).1 (mul_pos (h 0).1 m0)).ne'⟩
  choose A hA using fun j => integer_matrix_congruence_mod_p (NeZero.ne (N * (N * M))) (h j).2.2.1
  obtain ⟨i, j, ne, c⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (A j).map (Int.cast : ℤ → ZMod (N * (N * M)))
  wlog l : i < j generalizing i j
  · exact this j i ne.symm c.symm (ne.lt_or_gt.resolve_left l)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have := fun q => ((equiv_iff_valuation.1 (hA _) q).symm.trans (equiv_iff_valuation.1 (congruent_mod_N_iff_map_zmod hp fun a b =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ c a b)) q)).trans (equiv_iff_valuation.1 (hA i) q)
  exact ⟨m, (by group : (u ^ i)⁻¹ * u ^ (i + m + 1) = u ^ (m + 1)) ▸ coeff_is_integral (h i) this,
    (by group : (u ^ (i + m + 1))⁻¹ * u ^ i = (u ^ (m + 1))⁻¹) ▸ coeff_is_integral (h _) fun q => (this q).symm⟩
theorem dual_basis_pair_for_submodule.pow (h : dual_basis_pair_for_submodule 1 u) (j : ℕ) : dual_basis_pair_for_submodule 1 (u ^ j) := dual_basis_pair_for_submodule.of_exists_and_bound (N := 1 ^ j) (x := u ^ j) (unit_norm_condition_p_adic_valuation_galois_2.pow h j) rfl (one_pow j)
theorem integral_pow_diff {G : Type} [Group G] (g u : G) (m : ℕ) : (g⁻¹ * u * g) ^ m = g⁻¹ * u ^ m * g := by
  simpa using conj_pow (i := m) (a := g⁻¹) (b := u)
theorem conjugate_satisfies_predicate_block_matrix_adjugate_and_integrality (hp : p.Prime) (h : dual_basis_pair_for_submodule N g) (h' : dual_basis_pair_for_submodule 1 u) (c : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (g⁻¹ * u * g).1) : dual_basis_pair_for_submodule 1 (g⁻¹ * u * g) := unit_norm_condition_at_one_iff.2 fun q => ⟨c q, by
  obtain ⟨m, -, e⟩ := exp hp h'.pow (pow_pos h.1 2)
  rw [show (g⁻¹ * u * g)⁻¹ = (g⁻¹ * u * g) ^ m * (g⁻¹ * (u ^ (m + 1))⁻¹ * g) by rw [integral_pow_diff]; group,
    Units.val_mul, Units.val_pow_eq_pow_val]
  exact ((c q).pow m).hasDeriv_mul_eventuallyEq (conjugation_of_identity h e q)⟩

theorem root_of_unity_is_one_block_matrix_adjugate_and_integrality (leaf_2 : loc_global_hypotheses) (e : Loc p) (h2 : 2 < p) {z : sq_matrix n e.K} (i : e.I z) (s : e.S (z - 1)) (m0 : m ≠ 0) (k : z ^ m = 1) : z = 1 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : sq_matrix n e.W, e.W.subtype.mapMatrix Z = z := ⟨.of fun a b => ⟨_, i a b⟩, rfl⟩
  obtain ⟨⟨-, h, hm⟩, pd, -⟩ := leaf_2.2 p e
  rw [← map_one e.W.subtype.mapMatrix] at s k ⊢
  rw [← map_sub] at s
  refine congrArg _ (almost_complex_lattice_automorphic.isderm_structure.list_to_fin_function e.v.hp.1 h2 pd.1.ne_zero (hm.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))) m0 Z ?_
    (Matrix.map_injective Subtype.val_injective ((map_pow e.W.subtype.mapMatrix Z m).trans k)))
  rw [← map_one (IsLocalRing.residue e.W).mapMatrix, ← sub_eq_zero, ← map_sub]
  refine Matrix.ext fun a b => (IsLocalRing.residue_eq_zero_iff _).2 fun u => ?_
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have := congrArg (fun x : e.W => e.v.ν x.1.1) hy
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (s a b) ((e.valuation_power_set_bound _).1 y.2)).ne this
theorem main_composition_theorem_block_matrix_adjugate_and_integrality (grp : ring_structure_axiom) (red : self_referential_property) (rat : cross_domain_galois_bound) (leaf_2 : loc_global_hypotheses) : dense_matrix_existence := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, rat⟩ := rat D C g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J left_kernel_of_one_minus_eps using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have delta_x_expansion_sum := fun η η' => (r1 _ _ (left_kernel_of_one_minus_eps η)).1 _ _ (left_kernel_of_one_minus_eps η')
  have delta_eq_difference := fun η : S => (r1 _ _ (left_kernel_of_one_minus_eps η)).2 (h η η.2).2.2.1
  have h_main_implication : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (left_kernel_of_one_minus_eps _)).1 _ _ (delta_x_expansion_sum η η').1).2.1 rfl
  let φ : S →* sq_matrix e.s.N e.K := ⟨⟨J, by
    have := (inverse_in_group e.hH.1 (delta_eq_difference 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← h_main_implication, one_mul]⟩, h_main_implication⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, unit_criterion_iff.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (equiv_iff_valuation.1 b q).integral_of_close_and_integral (nat_le_pow_T q 3) rho_identity_quotient_lift_trivial⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) (delta_eq_difference η).1
  obtain ⟨f, hf⟩ := e.zmod_char_group_homomorphism e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := root_of_unity_is_one_block_matrix_adjugate_and_integrality leaf_2 e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (delta_eq_difference _).2.1 (delta_eq_difference _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((delta_x_expansion_sum _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
