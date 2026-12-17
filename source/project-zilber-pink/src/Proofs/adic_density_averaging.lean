import Proofs.p_adic_l_function_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.p_adic_density_averaging
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : full_setup_structure p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} {γ g : S.G} {x : S.Λ} {r : ℝ}
  {N : Subgroup S.G}
theorem poly_q_is : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem zeta_eval_pair : (0 : ℝ) < p := one_pos.trans poly_q_is
theorem abs_bound (g h : S.G) (x : S.Λ) : S.a (g * h) x = S.a g (S.a h x) := by rw [map_mul]; rfl
theorem a_le_t_minus_invR_times_J (x : S.Λ) : S.a 1 x = x := by rw [map_one]; rfl
theorem norm_sub_le_max {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} (h : ‖a‖ ≤ r) (h' : ‖b‖ ≤ r) : ‖a - b‖ ≤ r :=
  (sub_eq_add_neg a b).symm ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ((norm_neg b).trans_le h'))
theorem finite_sum_in_subring {ι : Type} {s : Finset ι} {f : ι → S.Λ} (height_zero_real : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg height_zero_real fun i _ => h i
def valuation_divisibility_property_bounded_integer_matrix_constructions (p : ℕ) [Fact p.Prime] : Prop := ∀ z w : ℚ_[p], ‖z - 1‖ < 1 → z ≠ 1 → ‖w - 1‖ ≤ ‖z - 1‖ → ∀ ε : ℝ, 0 < ε →
  ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
theorem den (theta_log_map : p_adic_convergence_property) (h : 2 < p) : valuation_divisibility_property_bounded_integer_matrix_constructions p := fun z w a b c ε d =>
  (theta_log_map p ⟨ℚ_[p], Unit, 1, 1, ∅⟩ Empty 1 z (inferInstanceAs (CompleteSpace ℚ_[p])) h (fun i => i.elim) a b).2 w ε c d
def prod_pow_units (S : full_setup_structure p) (g : S.G) : ℚ_[p] := (S.χ g : ℤ_[p])
theorem character_power_multiplicative (k : ℕ) : prod_pow_units S (γ ^ k) = prod_pow_units S γ ^ k := by simp [prod_pow_units]
theorem ev_z_factorization (g : S.G) : S.z g = prod_pow_units S g - 1 := rfl
theorem character_nontrivial_implies_nonunit (h : S.χ γ ≠ 1) : prod_pow_units S γ ≠ 1 := fun e => h (Units.ext (Subtype.ext e))
def theta_function_properties_trace_identities_and_valuation_bounds (S : full_setup_structure p) : AddSubgroup S.Λ where
  carrier := {x | ∃ ε : ℝ, 0 < ε ∧ ∀ g, ‖S.z g‖ ≤ ε → S.a g x = x}
  zero_mem' := ⟨1, one_pos, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨_, lt_min a a', fun g h => by
    rw [map_add, b g (h.trans (min_le_left _ _)), b' g (h.trans (min_le_right _ _))]⟩
  neg_mem' := fun ⟨ε, a, b⟩ => ⟨ε, a, fun g h => by rw [map_neg, b g h]⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.of_lb_and (h : x ∈ theta_function_properties_trace_identities_and_valuation_bounds S) : S.symplectic_structure S.χ.ker x := fun g u => h.elim fun _ b => b.2 g (by
  rw [full_setup_structure.z, MonoidHom.mem_ker.1 u]; simpa using b.1.le)
def closed_ball_in_X (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) (r : ℝ) : AddSubgroup S.Λ :=
  .closure {w | ∃ c ∈ A, ∃ j i, S.symplectic_structure ⊤ c ∧ ‖c‖ ≤ r ∧ w = c * ζ j ^ i}
theorem smul_preserves_ball_membership (c : ℚ_[p]) {r' : ℝ} (e : ‖c‖ * r ≤ r') (h : x ∈ closed_ball_in_X ζ A r) : c • x ∈ closed_ball_in_X ζ A r' :=
  (AddSubgroup.closure_le ((closed_ball_in_X ζ A r').comap (DistribSMul.toAddMonoidHom S.Λ c))).2 (by
    rintro _ ⟨d, a, j, i, f, n, rfl⟩
    exact AddSubgroup.subset_closure ⟨c • d, A.smul_mem a c, j, i, fun g u => by rw [map_smul, f g u],
      (norm_smul c d).trans_le ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans e), (smul_mul_assoc c d _).symm⟩) h
def transpose_2 (N : Subgroup S.G) (x : S.Λ) : S.Λ := ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x
theorem quotient_representative_action_independent (h : S.symplectic_structure (N ⊓ S.χ.ker) x) (u : S.χ.ker) : S.a (u : S.χ.ker ⧸ N.subgroupOf S.χ.ker).out.1 x = S.a u.1 x := by
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf S.χ.ker) u
  rw [e, Subgroup.coe_mul, abs_bound, h n.1.1 ⟨n.2, n.1.2⟩]
theorem fixed_points_closed_under_mul {y : S.Λ} (h : S.symplectic_structure N x) (h' : S.symplectic_structure N y) : S.symplectic_structure N (x * y) := fun g u => by rw [map_mul, h g u, h' g u]

variable (T : S.hypotheses_structure_linearization_hypotheses ζ A)
include T
theorem matrix_entry_bound_conjTranspose (g : S.G) : Continuous (S.a g) := (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous
theorem over_implies (j k : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, (T.scaling_factor_existence.2.2 _).1, ih]
theorem multiplicative_action_instance {j n : ℕ} (h : ‖prod_pow_units S g - n‖ ≤ (p : ℝ) ^ (-j : ℤ)) : S.a g (ζ j) = ζ j ^ n := by
  have o : ζ j ^ p ^ j = 1 := by simpa [T.scaling_factor_existence.1] using over_implies T j 0
  have a := (PadicInt.norm_le_pow_iff_mem_span_pow _ j).2 ((S.χ g).1.appr_spec j)
  have b : ‖(S.χ g).1 - n‖ ≤ (p : ℝ) ^ (-j : ℤ) := h
  have : (S.χ g).1.appr j ≡ n [MOD p ^ j] := (Nat.modEq_iff_dvd).2 (by
    rw [Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
    simpa using norm_sub_le_max a b)
  rw [(T.scaling_factor_existence.2.2 j).2.2, pow_eq_pow_mod _ o, this, ← pow_eq_pow_mod _ o]
theorem curry_uncurry_identity (height_zero_real : 0 ≤ r) (h : x ∈ closed_ball_in_X ζ A r) : x ∈ theta_function_properties_trace_identities_and_valuation_bounds S ∧ ‖x‖ ≤ r ∧ ∀ g, S.a g x ∈ closed_ball_in_X ζ A r := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, a, j, i, f, n, rfl⟩ := h
    exact ⟨⟨_, zpow_pos zeta_eval_pair (-j : ℤ), fun g u => by rw [map_mul, map_pow, f g trivial, multiplicative_action_instance T (n := 1) (by simpa [ev_z_factorization] using u), pow_one]⟩,
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le _ _).trans
        (pow_le_one₀ (norm_nonneg _) (T.scaling_factor_existence.2.2 j).2.1))).trans n), fun g => AddSubgroup.subset_closure
      ⟨c, a, j, _, f, n, by rw [map_mul, map_pow, f g trivial, (T.scaling_factor_existence.2.2 j).2.2, ← pow_mul]⟩⟩
  | zero => exact ⟨zero_mem _, norm_zero.trans_le height_zero_real, fun g => (map_zero (S.a g)).symm ▸ zero_mem _⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2.1 b.2.1),
      fun g => (map_add (S.a g) _ _).symm ▸ add_mem (a.2.2 g) (b.2.2 g)⟩
  | neg _ _ a => exact ⟨neg_mem a.1, (norm_neg _).trans_le a.2.1, fun g => (map_neg (S.a g) _).symm ▸ neg_mem (a.2.2 g)⟩
theorem fixed_element_in_scaled_ball (a : x ∈ A) (f : S.symplectic_structure S.χ.ker x) (n : ‖x‖ ≤ r) : x ∈ closed_ball_in_X ζ A (p ^ 2 * r) := by
  rcases n.eq_or_lt' |>.imp_right id, eq_or_ne x 0 with ⟨-, rfl | z⟩
  · exact zero_mem _
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 z) (poly_q_is (p := p))
  have c0 : (p : ℚ_[p]) ^ (k + 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← inv_smul_smul₀ c0 x]
  refine smul_preserves_ball_membership _ ?_ (T.cyc _ (A.smul_mem a _) (fun g u => by rw [map_smul, f g u]) ?_)
  · rw [norm_inv, Padic.norm_p_zpow, zpow_neg, inv_inv, zpow_add_one₀ zeta_eval_pair.ne', mul_assoc, ← pow_two, mul_comm]
    exact mul_le_mul_of_nonneg_left (matrix_right_inverse.le.trans n) (by positivity)
  · rw [norm_smul, Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos zeta_eval_pair _)]
    exact matrix_left_inverse
theorem integrable_zero_2 {w : S.Λ} (h : w ∈ theta_function_properties_trace_identities_and_valuation_bounds S) (f : S.a γ (S.a γ w - w) = S.a γ w - w) : S.a γ w - w = 0 := by
  obtain ⟨ε, e, h⟩ := h
  obtain ⟨N, n, q⟩ := T.Z_F_family ε e
  obtain ⟨_, i, -⟩ := T.top_divides_y0 N n
  have k : ∀ k : ℕ, S.a (γ ^ k) w = w + (k : ℚ_[p]) • (S.a γ w - w) := fun k => by
    induction k with
    | zero => rw [pow_zero, a_le_t_minus_invR_times_J, Nat.cast_zero, zero_smul, add_zero]
    | succ k ih => rw [pow_succ', abs_bound, ih, map_add, map_smul, f, Nat.cast_succ]; module
  have := k N.index
  rw [h _ (q _ (N.pow_index_mem γ)), left_eq_add] at this
  exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 i.index_ne_zero)
theorem averaging_operator_properties (n : N ∈ S.𝒪) : ∃ _ : Fintype (S.χ.ker ⧸ N.subgroupOf S.χ.ker), (∀ x, transpose_2 N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x) ∧
    (∀ x, ‖transpose_2 N x‖ ≤ ‖x‖) ∧ ∀ x, S.symplectic_structure (N ⊓ S.χ.ker) x → S.symplectic_structure S.χ.ker (transpose_2 N x) ∧ ∀ γ ∈ N, S.a γ (transpose_2 N x) = transpose_2 N (S.a γ x) := by
  obtain ⟨nm, i, -⟩ := T.top_divides_y0 N n
  letI := Fintype.ofFinite (S.χ.ker ⧸ N.subgroupOf S.χ.ker)
  have e : ∀ x, transpose_2 N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x := fun x => finsum_eq_sum_of_fintype _
  refine ⟨this, e, fun x => e x ▸ finite_sum_in_subring (norm_nonneg _) fun c => (T.iso _ x).le, fun x f => ⟨fun g u => ?_, fun γ u => ?_⟩⟩
  · rw [e, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨g, u⟩ : S.χ.ker)) _ _ fun c => ?_
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, quotient_representative_action_independent f, ← abs_bound]
    rfl
  · rw [e, e, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← abs_bound, ← abs_bound, show γ * c.out.1 = c.out.1 * γ * (γ⁻¹ * (c.out.1⁻¹ * γ * c.out.1)) by group, abs_bound _ (_ * _), f _
      (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem u) (nm.conj_mem' _ u _), by simp [MonoidHom.mem_ker]⟩)]
theorem exp_ad_in_closure (f : S.symplectic_structure S.χ.ker x) {ε : ℝ} (e : 0 < ε) : ∃ y ∈ A, S.symplectic_structure S.χ.ker y ∧ ‖x - y‖ ≤ ε := by
  obtain ⟨y, a, d⟩ := T.submatrix_2.1.exists_dist_lt x (div_pos e (zeta_eval_pair (p := p)))
  obtain ⟨N, n, q⟩ := (T.submatrix_2.2 y a).2
  obtain ⟨_, _, _, α, b, -, t⟩ := T.bas N n
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := b α (.inl rfl)
  obtain ⟨_, t1, t2, sum_bounded_by_next_growth⟩ := averaging_operator_properties T n
  refine ⟨transpose_2 N (α * y), t1 _ ▸ sum_mem fun c _ => (T.submatrix_2.2 _ (mul_mem bound_iterated a)).1 _, (sum_bounded_by_next_growth _ (fixed_points_closed_under_mul k_leq_R_bound fun g u => q g u.1)).1, ?_⟩
  rw [show x - transpose_2 N (α * y) = transpose_2 N (α * (x - y)) by
    refine (congrArg (· - _) ((one_mul x).symm.trans (congrArg (· * x) (show transpose_2 N α = 1 from t).symm))).trans ?_
    rw [t1, t1, t1, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by rw [mul_sub, map_sub, map_mul _ α x, f _ c.out.2]]
  refine (t2 _).trans ((norm_mul_le _ _).trans ((mul_le_mul card_le_two_pow_T ((dist_eq_norm x y).ge.trans d.le) (norm_nonneg _) zeta_eval_pair.le).trans_eq ?_))
  exact mul_div_cancel₀ _ zeta_eval_pair.ne'
variable (bounded_of_succ : valuation_divisibility_property_bounded_integer_matrix_constructions p) (integer_matrix_one : ‖S.z γ‖ < 1) (z0 : S.χ γ ≠ 1)
include bounded_of_succ integer_matrix_one z0
theorem span_implies (n : N ∈ S.𝒪 ∨ N = ⊤) (u : γ ∈ N) (f : S.symplectic_structure (N ⊓ S.χ.ker) x) (h : S.a γ x = x) (v : g ∈ N) (l : ‖S.z g‖ ≤ ‖S.z γ‖) :
    S.a g x = x := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  obtain ⟨y, a, d⟩ := T.submatrix_2.1.exists_dist_lt x e
  obtain ⟨N₁, n₁, q⟩ := (T.submatrix_2.2 y a).2
  obtain ⟨N₂, n₂, le⟩ : ∃ N₂ ∈ S.𝒪, N₂ ≤ N₁ ⊓ N := n.elim ((T.top_divides_y0 N₁ n₁).2.2.1 N) fun n => ⟨N₁, n₁, by simp [n]⟩
  obtain ⟨δ, d0, s⟩ := (T.top_divides_y0 N₂ n₂).2.2.2
  obtain ⟨k, hk⟩ := bounded_of_succ _ (prod_pow_units S g) integer_matrix_one (character_nontrivial_implies_nonunit z0) l δ d0
  obtain ⟨g', m, e'⟩ := s (S.χ (g * (γ ^ k)⁻¹)) (by
    rw [← mul_one ‖_‖, ← PadicInt.norm_units (S.χ (γ ^ k)), ← norm_mul, sub_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right,
      one_mul, norm_sub_rev]
    exact (congrArg (‖· - _‖) (character_power_multiplicative k)).trans_le hk)
  have nat_poly_bound_growth_bound_predicates : ∀ k : ℕ, S.a (γ ^ k) x = x := fun k => by
    induction k with
    | zero => rw [pow_zero, a_le_t_minus_invR_times_J]
    | succ k ih => rw [pow_succ, abs_bound, h, ih]
  rw [show g = g' * (g'⁻¹ * (g * (γ ^ k)⁻¹) * γ ^ k) by group, abs_bound, abs_bound, nat_poly_bound_growth_bound_predicates, f _ (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem
    (Subgroup.mem_inf.1 (le m)).2) (mul_mem v (inv_mem (pow_mem u k))), by
      rw [MonoidHom.mem_ker, map_mul, ← e', map_inv, inv_mul_cancel]⟩), zero_add,
    show S.a g' x - x = S.a g' (x - y) - (x - y) by rw [map_sub, q _ (le m).1]; ring]
  rw [dist_eq_norm] at d
  exact norm_sub_le_max ((T.iso _ _).trans_le d.le) d.le))
theorem c_vertex_element (height_zero_real : 0 ≤ r) (h : x ∈ closed_ball_in_X ζ A r) :
    ∃ x₀ ∈ closed_ball_in_X ζ A r, ∃ y ∈ closed_ball_in_X ζ A (p * r), S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) := by
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, map_zero _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    obtain ⟨_, bound_iterated, y', k_leq_R_bound, card_le_two_pow_T, rfl⟩ := b
    exact ⟨_, add_mem a1 bound_iterated, _, add_mem a2 k_leq_R_bound, by rw [map_add, a3, card_le_two_pow_T], by rw [map_add]; ring⟩
  | neg _ _ a =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    exact ⟨_, neg_mem a1, _, neg_mem a2, by rw [map_neg, a3], by rw [map_neg]; ring⟩
  | mem _ h =>
  obtain ⟨c, a, j, i, f, n, rfl⟩ := h
  have m : ∀ j i, c * ζ j ^ i ∈ closed_ball_in_X ζ A r := fun j i => AddSubgroup.subset_closure ⟨c, a, j, i, f, n, rfl⟩
  have hp : p.Prime := Fact.out
  induction j generalizing i with
  | zero => exact ⟨_, m 0 i, 0, zero_mem _, by rw [T.scaling_factor_existence.1, one_pow, mul_one, f _ trivial], by simp⟩
  | succ j ih =>
  by_cases d : p ∣ i
  · obtain ⟨i, rfl⟩ := d
    rw [pow_mul, (T.scaling_factor_existence.2.2 j).1]
    exact ih i
  by_cases l : ‖S.z γ‖ < (p : ℝ) ^ (-j : ℤ)
  · refine ⟨_, m (j + 1) i, 0, zero_mem _, ?_, by simp⟩
    rw [map_mul, map_pow, f _ trivial, multiplicative_action_instance T (n := 1) (j := j + 1) ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 (by simpa [ev_z_factorization] using l)), pow_one]
  obtain ⟨k, hk⟩ := bounded_of_succ (prod_pow_units S γ) (1 + p ^ j : ℕ) integer_matrix_one (character_nontrivial_implies_nonunit z0) (by simpa [ev_z_factorization] using l) _ (zpow_pos (zeta_eval_pair (p := p)) (-(j + 1 : ℕ) : ℤ))
  have e1 : ζ (j + 1) ^ p ^ j = ζ 1 := add_comm 1 j ▸ over_implies T j 1
  have e0 : ζ 1 ^ p = 1 := (T.scaling_factor_existence.2.2 0).1.trans T.scaling_factor_existence.1
  have ring_int_embedding : j ≠ 0 := fun e => l (by simpa [e] using integer_matrix_one)
  have b := multiplicative_action_instance T (character_power_multiplicative (γ := γ) k ▸ hk)
  rw [pow_add, pow_one, e1] at b
  have b' : S.a (γ ^ k) (ζ 1) = ζ 1 := by
    rw [← e1, map_pow, b, mul_pow, ← Nat.succ_pred_eq_of_ne_zero ring_int_embedding, pow_succ' p, pow_mul (ζ 1), e0, one_pow, mul_one]
  have id : ∀ (η : S.Λ) (q : ℕ), (η - 1) * ∑ s ∈ range q, s • η ^ s = q • η ^ q - η * ∑ s ∈ range q, η ^ s := fun η q => by
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]; simp only [nsmul_eq_mul]; push_cast; ring
  have pc : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have s0 : ∑ s ∈ range p, (ζ 1 ^ i) ^ s = 0 := by
    obtain ⟨i', -, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hp.coprime_iff_not_dvd.2 d).symm hp.one_lt
    obtain ⟨t, ht⟩ := sub_one_dvd_pow_sub_one (ζ 1 ^ i) i'
    have q := id (ζ 1) p
    rw [← pow_mul, pow_eq_pow_mod _ e0, e, pow_one] at ht
    rw [T.scaling_factor_existence.2.1, e0, mul_zero, sub_zero] at q
    refine (smul_eq_zero.1 (?_ : (p : ℚ_[p]) • (_ : S.Λ) = 0)).resolve_left pc
    rw [Nat.cast_smul_eq_nsmul, ← mul_one (∑ s ∈ range p, _), ← mul_smul_comm, ← q]
    conv_lhs => congr; rfl; congr; rw [ht]
    rw [mul_assoc, ← mul_assoc, geom_sum_mul, pow_right_comm, e0, one_pow, sub_self, zero_mul]
  have y0_in_domain_X : (p : ℚ_[p])⁻¹ • ∑ s ∈ range p, s • (c * ζ (j + 1) ^ i * (ζ 1 ^ i) ^ s) ∈ closed_ball_in_X ζ A (p * r) :=
    smul_preserves_ball_membership _ (by rw [norm_inv, Padic.norm_p, inv_inv]) (sum_mem fun s _ => nsmul_mem (by
      rw [← e1, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; exact m _ _) _)
  refine ⟨0, zero_mem _, _, sum_mem (t := range k) fun s _ => (curry_uncurry_identity T (mul_nonneg zeta_eval_pair.le height_zero_real) y0_in_domain_X).2.2 (γ ^ s), map_zero _, ?_⟩
  rw [zero_add, map_sum, ← sum_sub_distrib]
  simp only [← abs_bound, ← pow_succ']
  rw [sum_range_sub (fun s => S.a (γ ^ s) _), pow_zero, a_le_t_minus_invR_times_J, map_smul, ← smul_sub, eq_inv_smul_iff₀ pc]
  simp only [map_sum, map_nsmul, map_mul, map_pow (S.a (γ ^ k)), b, b', f _ trivial, ← mul_smul_comm, ← mul_sum]
  have q := id (ζ 1 ^ i) p
  rw [s0, pow_right_comm, e0, one_pow, mul_zero, sub_zero] at q
  rw [Nat.cast_smul_eq_nsmul, mul_pow, nsmul_eq_mul]
  rw [nsmul_eq_mul] at q
  linear_combination -(c * ζ (j + 1) ^ i) * q
theorem Z_satisfies_relation (a : x ∈ A) (f : S.symplectic_structure S.χ.ker x) (n : ‖S.a γ x - x‖ ≤ r) : ∃ y ∈ closed_ball_in_X ζ A (p * (p ^ 2 * r)), S.a γ (x - y) = x - y := by
  have height_zero_real := mul_nonneg (sq_nonneg (p : ℝ)) ((norm_nonneg _).trans n)
  have s := curry_uncurry_identity T (by positivity) (fixed_element_in_scaled_ball T a f le_rfl)
  obtain ⟨v, -, y, b, c, d⟩ := c_vertex_element T bounded_of_succ integer_matrix_one z0 height_zero_real (fixed_element_in_scaled_ball T (sub_mem ((T.submatrix_2.2 x a).1 γ) a)
    (theta_function_properties_trace_identities_and_valuation_bounds.of_lb_and (sub_mem (curry_uncurry_identity T (by positivity) (s.2.2 γ)).1 s.1)) n)
  have e : S.a γ (x - y) - (x - y) = v := by rw [map_sub]; linear_combination d
  exact ⟨y, b, sub_eq_zero.1 (integrable_zero_2 T (sub_mem s.1 (curry_uncurry_identity T (mul_nonneg zeta_eval_pair.le height_zero_real) b).1) (by rw [e, c]))⟩
theorem step_2a5_reduction (f : S.symplectic_structure S.χ.ker x) (h : S.a γ (S.a γ x - x) = S.a γ x - x) : S.a γ x = x :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  have q : (1 : ℝ) ≤ p * p ^ 2 := one_le_mul_of_one_le_of_one_le poly_q_is.le (one_le_pow₀ poly_q_is.le)
  obtain ⟨x', a, f', d⟩ := exp_ad_in_closure T f (div_pos e (one_pos.trans_le q))
  have s := curry_uncurry_identity T (by positivity) (fixed_element_in_scaled_ball T a f' le_rfl)
  have d1 := norm_sub_le_max ((T.iso γ _).trans_le d) d
  obtain ⟨y, b, c⟩ := Z_satisfies_relation T bounded_of_succ integer_matrix_one z0 (sub_mem ((T.submatrix_2.2 x' a).1 γ) a) (theta_function_properties_trace_identities_and_valuation_bounds.of_lb_and (sub_mem (curry_uncurry_identity T (by positivity) (s.2.2 γ)).1 s.1))
    (le_of_eq_of_le (congrArg norm (by simp only [map_sub] at h ⊢; linear_combination h)) (norm_sub_le_max d1 ((T.iso γ _).trans_le d1)))
  rw [← mul_assoc, mul_div_cancel₀ _ (one_pos.trans_le q).ne'] at b
  obtain ⟨y₀, index_three, y', bound_iterated, c0, c1⟩ := c_vertex_element T bounded_of_succ integer_matrix_one z0 e.le b
  have k : S.a γ (x' - y') - (x' - y') = S.a γ x' - x' - y + y₀ := by rw [map_sub]; linear_combination c1
  have := integrable_zero_2 T (γ := γ) (sub_mem s.1 (curry_uncurry_identity T (mul_nonneg zeta_eval_pair.le e.le) bound_iterated).1) (by rw [k, map_add, c, c0])
  rw [zero_add, show S.a γ x - x = S.a γ (x - x') - (x - x') - (y₀ - y) by rw [map_sub]; linear_combination this - k]
  exact norm_sub_le_max (d1.trans (div_le_self e.le q)) (norm_sub_le_max (curry_uncurry_identity T e.le index_three).2.1 (curry_uncurry_identity T e.le b).2.1)))
theorem scaled_cardinality [CompleteSpace S.Λ] (f : S.symplectic_structure S.χ.ker x) : ∃ x₀ y, S.symplectic_structure S.χ.ker y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧
    ‖x₀‖ ≤ p ^ 3 * ‖x‖ ∧ ‖y‖ ≤ p ^ 3 * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | z
  · exact ⟨0, 0, f, map_zero _, by simp, by simp, by simp⟩
  have o : ∀ n : ℕ, 0 < ‖x‖ * 2⁻¹ ^ n := fun n => mul_pos (norm_pos_iff.2 z) (by positivity)
  have : ∀ n : ℕ, ∃ y ∈ A, S.symplectic_structure S.χ.ker y ∧ ‖x - y‖ ≤ ‖x‖ * 2⁻¹ ^ n ∧ (n = 0 → y = 0) := fun n => n.casesOn
    ⟨0, zero_mem _, fun _ _ => map_zero _, by simp, fun _ => rfl⟩ fun n => (exp_ad_in_closure T f (o _)).imp fun _ h => ⟨h.1, h.2.1, h.2.2, nofun⟩
  choose u a f' d u0 using this
  choose v _ y b c e using fun n => c_vertex_element T bounded_of_succ integer_matrix_one z0 (mul_nonneg (sq_nonneg _) (o n).le) (fixed_element_in_scaled_ball T (sub_mem (a (n + 1)) (a n))
    (fun g w => by rw [map_sub, f' _ g w, f' _ g w]) (le_of_eq_of_le (congrArg norm (by ring)) (norm_sub_le_max (d n) ((d (n + 1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) (norm_nonneg _))))))
  have b' := fun n => curry_uncurry_identity T (mul_nonneg zeta_eval_pair.le (mul_nonneg (sq_nonneg _) (o n).le)) (b n)
  have n1 : ∀ n, ‖y n‖ ≤ p ^ 3 * ‖x‖ * 2⁻¹ ^ n := fun n => (b' n).2.1.trans_eq (by ring)
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => ∑ i ∈ range n, y i) 2⁻¹ _ (by norm_num)
    fun n => by rw [dist_comm, dist_eq_norm, sum_range_succ, add_sub_cancel_left]; exact n1 n)
  have shift_two : ‖Y‖ ≤ p ^ 3 * ‖x‖ := le_of_tendsto' hY.norm fun n => finite_sum_in_subring (by positivity) fun i =>
    (n1 i).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have unit_l_adic_element : Tendsto u atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_sub_rev _ _).trans_le (d n)) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul ‖x‖))
  have t0 : Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 (x - (S.a γ Y - Y))) :=
    (unit_l_adic_element.sub ((((matrix_entry_bound_conjTranspose T γ).tendsto Y).comp hY).sub hY)).congr fun n => by
      rw [Function.comp_apply, map_sum, ← sub_zero (u n), ← u0 0 rfl, ← sum_range_sub u, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [e i]; ring
  exact ⟨_, Y, fun g w => tendsto_nhds_unique ((((matrix_entry_bound_conjTranspose T g).tendsto Y).comp hY).congr fun n =>
      theta_function_properties_trace_identities_and_valuation_bounds.of_lb_and (sum_mem fun i _ => (b' i).1) g w) hY,
    tendsto_nhds_unique ((((matrix_entry_bound_conjTranspose T γ).tendsto _).comp t0).congr fun n => (map_sum _ _ _).trans (sum_congr rfl fun i _ => c i)) t0,
    by ring, norm_sub_le_max (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ poly_q_is.le)) (norm_sub_le_max ((T.iso _ _).trans_le shift_two) shift_two), shift_two⟩

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.p_adic_density_averaging
