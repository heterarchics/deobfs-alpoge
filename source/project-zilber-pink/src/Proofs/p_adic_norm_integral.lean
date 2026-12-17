import Proofs.idempotent_filtration_decomposition
import Proofs.semisimple_eigenspace
import Proofs.integer_rational_matrix

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.adic_norm_subgroup_structure
open Matrix almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.L IsUltrametricDist
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling Eqv)
open W (integrality_conditions_main irreducibility_and_nonzero)
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {M a b r j : ℕ} {ε : sq_matrix D.n ℚ_[l]} {α β : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ}

omit [Fact l.Prime] in
theorem implies_E (sp : transfer_structure_congruence.step_2_commutator_property) (h : irreducibility_and_nonzero D) : is_constructible_curve D := fun x z => by
  obtain ⟨⟨U, c, e, t⟩, -⟩ := sp D
  obtain ⟨t1, t2, -⟩ := t _ (show D.y₀ ∈ D.X from mem_connectedComponentIn D.mem)
  rcases h.2 U fun x y m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_add, show ad D.L ℚ y *ᵥ v = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 q y) m, add_zero]
    exact neg_mem (t1.1.2.1 y m u p) with rfl | rfl
  · exact (h.1 ((real_span_le_iff (W := ⊥)).2 (fun v m => by rw [(Submodule.mem_bot ℚ).1 m]; ext; simp [int_to_rat_coe]) t2)).elim
  · exact (Submodule.disjoint_def.1 c.disjoint) x trivial ((e x).2 z)
theorem one_le_pow_2 : 0 < l := (Fact.out : l.Prime).pos
theorem height_one_inv_le_two : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem real_pow_mono_int {n : ℕ} {A : sq_matrix n ℚ} (h : A ∈ matrix_Z_def n) : ‖le_pow_base_bound ℚ_[l] A‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (nat_le_pow_T zero_le_one).2 fun i j => by simpa using Padic.norm_int_le_one (A i j)
theorem int {n : ℕ} {A : sq_matrix n ℚ} (h : monotone_predicate_le (representable_by_polynomial l) A) (c : ‖le_pow_base_bound ℚ_[l] A‖ ≤ 1) : A ∈ matrix_Z_def n := by
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = A i j := fun i j => by
    obtain ⟨k, z, e⟩ := h i j
    obtain ⟨w, rfl⟩ := dvd_map (l := l) (z := z) (j := k) (by
      rw [← Rat.cast_intCast, ← e, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((nat_le_pow_T zero_le_one).1 c i j))
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (one_le_pow_2 (l := l)).ne')) (by rw [e]; push_cast; rfl)⟩
  choose z hz using this
  exact ⟨of z, Matrix.ext hz⟩
theorem norm_smul_pow_l {n : ℕ} (A : sq_matrix n ℚ) (k : ℤ) : ‖le_pow_base_bound ℚ_[l] ((l : ℚ) ^ k • A)‖ = (l : ℝ) ^ (-k) * ‖le_pow_base_bound ℚ_[l] A‖ := by
  rw [map_q_matrix_smul, norm_smul, Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow]
theorem zeta_eval_triple (k : ℤ) : (l : ℚ) ^ k ∈ representable_by_polynomial l := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨0, l ^ m, by simp⟩, ⟨m, 1, by simp [(one_le_pow_2 (l := l)).ne']⟩]
theorem member_implies_condition (h : α ∈ submodule_extension_structure D l M) : D.matroid_isomorphism D α := h.2.1.elim fun _ d => equiv_bounded_iff d.2.1.isUnit h.1.1 h.1.2
theorem product_closed_in (h : α ∈ submodule_extension_structure D l M) (h' : β ∈ submodule_extension_structure D l M) : α * β ∈ submodule_extension_structure D l M := by
  obtain ⟨γ, m, e⟩ := (pair_well_formed l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective Rat.cast_injective ((map_mul (le_pow_base_bound ℚ_[l]) α β).trans e)]
theorem inverse_closed_in (h : α ∈ submodule_extension_structure D l M) : α⁻¹ ∈ submodule_extension_structure D l M := by
  obtain ⟨-, α', B, i, p, q, s, e⟩ := (isunit_equiv_mod_p one_le_pow_2).1 h
  refine (isunit_equiv_mod_p one_le_pow_2).2 ⟨(inv_unit_closed (member_implies_condition h)).2.2, α, -(B * α'), ?_⟩
  rw [inv_eq_right_inv i]
  refine ⟨mul_eq_one_comm.1 i, q, p, fun i j => neg_mem (s.mul q i j), ?_⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem membership_char_q_scaled (h : α ∈ submodule_extension_structure D l M) : is_clearable_by_scaling (l ^ j) α ↔ ‖le_pow_base_bound ℚ_[l] α‖ ≤ (l : ℝ) ^ j ∧ ‖le_pow_base_bound ℚ_[l] α⁻¹‖ ≤ (l : ℝ) ^ j := by
  have k : ∀ α ∈ submodule_extension_structure D l M, (∃ A, map_int_to_rat A = ((l ^ j : ℕ) : ℚ) • α) ↔ ‖le_pow_base_bound ℚ_[l] α‖ ≤ (l : ℝ) ^ j := fun α h => by
    obtain ⟨-, _, _, -, p, -⟩ := (isunit_equiv_mod_p one_le_pow_2).1 h
    rw [← inv_mul_le_one₀ (pow_pos (zero_lt_one.trans height_one_inv_le_two) j), ← zpow_natCast, ← _root_.zpow_neg, ← norm_smul_pow_l, Nat.cast_pow, ← zpow_natCast]
    exact ⟨real_pow_mono_int, int (p.smul (zeta_eval_triple _))⟩
  exact ⟨fun ⟨_, _, A, B, p, q⟩ => ⟨(k _ h).1 ⟨A, p⟩, (k _ (inverse_closed_in h)).1 ⟨B, q⟩⟩, fun ⟨p, q⟩ => let ⟨A, p⟩ := (k _ h).2 p
    let ⟨B, q⟩ := (k _ (inverse_closed_in h)).2 q; ⟨pow_pos one_le_pow_2 _, (det_unit_of (member_implies_condition h)).ne_zero, A, B, p, q⟩⟩
theorem norm_embedding_approx_iff_existence (c : M.Coprime l) (h : α ∈ submodule_extension_structure D l M) :
    ‖le_pow_base_bound ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ∃ γ ∈ D.tag_of (M * l ^ a), int_vec_to_rat γ = α := by
  have k : ∀ S, α = 1 + (M * l ^ a) • S → (‖le_pow_base_bound ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ‖le_pow_base_bound ℚ_[l] S‖ ≤ 1) := fun S e => by
    rw [e, map_add, map_one, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ, map_q_matrix_smul, norm_smul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul, Padic.norm_p, inv_pow]
    exact mul_le_iff_le_one_right (inv_pos.2 (pow_pos (zero_lt_one.trans height_one_inv_le_two) a))
  refine ⟨fun p => ?_, fun ⟨γ, p, e⟩ => let ⟨S, s, t⟩ := relation_group_action_transfer (unit_in_set_implies_coprime p); (k S (e ▸ t)).2 (real_pow_mono_int s)⟩
  obtain ⟨-, _, B, -, -, -, s, e⟩ := (isunit_equiv_mod_p one_le_pow_2).1 h
  replace e : α = 1 + (M * l ^ a) • (l : ℚ) ^ (-a : ℤ) • B := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [(one_le_pow_2 (l := l)).ne']
  exact lift_to_set_member (member_implies_condition h) (int (s.smul (zeta_eval_triple _)) ((k _ e).1 p)) e
theorem ball_iff_norm_le_adic_norm_subgroup_structure {n : ℕ} {c : ℝ} {g : sq_matrix n ℚ_[l]} (h : 0 ≤ c) : abs_val_le_pow c g ↔ ‖g‖ ≤ c := (nat_le_pow_T h).symm
theorem mapped_G_satisfies_condition (p : ∀ a, ε * ad D.L ℚ_[l] a = ad D.L ℚ_[l] a * ε) (h : ∀ ω ∈ W.commutant_of_lie_element D, α * ω = ω * α) : ε * le_pow_base_bound ℚ_[l] α = le_pow_base_bound ℚ_[l] α * ε := by
  have u : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) A, (ε * le_pow_base_bound ℚ_[l] A).map φ = ε.map φ * A ∧ (le_pow_base_bound ℚ_[l] A * ε).map φ = A * ε.map φ := fun φ A =>
    ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (ε _ _), ← Rat.smul_def, mul_comm (φ _)],
      Matrix.ext fun i j => by simp [mul_apply, ← Rat.smul_def]⟩
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun (((u φ α).1.trans (h _ fun z => by rw [← (u φ _).1, ← (u φ _).2, map_ad_map, p]).symm).trans (u φ α).2.symm) i) j
theorem membership_iff_norm_conditions (p : transcendental_witness D ε) : α ∈ unitary_set_from_matrix D M ε ↔ α ∈ submodule_extension_structure D l M ∧ ‖(1 - ε) * le_pow_base_bound ℚ_[l] α‖ ≤ 1 ∧ ‖(1 - ε) * le_pow_base_bound ℚ_[l] α⁻¹‖ ≤ 1 := by
  have e := (ball_iff_norm_le_adic_norm_subgroup_structure zero_le_one).1 p.2
  have k : ∀ g, abs_val_le_pow 1 (ε + g) ↔ ‖g‖ ≤ 1 := fun g => (ball_iff_norm_le_adic_norm_subgroup_structure zero_le_one).trans ⟨fun h => neg_add_cancel_left ε g ▸
    (norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h), fun h => (norm_add_le_max _ _).trans (max_le e h)⟩
  exact and_congr_right fun _ => and_congr (k _) (k _)
theorem fin_castAdd_ne_natAdd (p : transcendental_witness D ε) : ‖1 - ε‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le sum_cubic_bound (by rw [norm_neg]; exact (ball_iff_norm_le_adic_norm_subgroup_structure zero_le_one).1 p.2))
theorem image_in (p : transcendental_witness D ε) {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : int_vec_to_rat γ ∈ unitary_set_from_matrix D M ε := (membership_iff_norm_conditions p).2 ⟨integral_matrix_maps_to_congruence_group one_le_pow_2 h,
  (norm_mul_le _ _).trans (mul_le_one₀ (fin_castAdd_ne_natAdd p) (norm_nonneg _) (real_pow_mono_int ⟨_, rfl⟩)), (norm_mul_le _ _).trans (mul_le_one₀ (fin_castAdd_ne_natAdd p)
    (norm_nonneg _) (real_pow_mono_int ⟨γ⁻¹.1, (inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1).symm⟩))⟩
variable (D M ε) in
structure base_change_data : Prop where
  distance_bound_for_approximants_probabilistic_independence_bounds : M.Coprime l
  pl : transcendental_witness D ε
  lin : ∀ α ∈ submodule_extension_structure D l M, ∀ ω ∈ W.commutant_of_lie_element D, α * ω = ω * α
variable (o : base_change_data D M ε)
include o in
theorem base_change_data.mapped_G_satisfies_condition (h : α ∈ submodule_extension_structure D l M) : (1 - ε) * le_pow_base_bound ℚ_[l] α = le_pow_base_bound ℚ_[l] α * (1 - ε) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, adic_norm_subgroup_structure.mapped_G_satisfies_condition o.pl.1.2.1 (o.lin α h)]
def unit_subgroup : Subgroup (sq_matrix D.n ℚ)ˣ where
  carrier := {g | g.1 ∈ unitary_set_from_matrix D M ε}
  one_mem' := Set.mem_of_eq_of_mem (s := unitary_set_from_matrix D M ε) gl_int_to_matrix_R_one.symm (image_in o.pl (one_mem _))
  inv_mem' := fun {g} h => by
    obtain ⟨p, q, s⟩ := (membership_iff_norm_conditions o.pl).1 h
    refine (membership_iff_norm_conditions o.pl).2 ?_
    rw [← coe_units_inv g⁻¹, inv_inv, coe_units_inv]
    exact ⟨inverse_closed_in p, s, q⟩
  mul_mem' := fun {g h} u v => by
    obtain ⟨p, q, s⟩ := (membership_iff_norm_conditions o.pl).1 u
    obtain ⟨p', q', s'⟩ := (membership_iff_norm_conditions o.pl).1 v
    have k : ∀ α ∈ submodule_extension_structure D l M, ∀ β, ‖(1 - ε) * le_pow_base_bound ℚ_[l] α‖ ≤ 1 → ‖(1 - ε) * le_pow_base_bound ℚ_[l] β‖ ≤ 1 → ‖(1 - ε) * le_pow_base_bound ℚ_[l] (α * β)‖ ≤ 1 :=
      fun α m β x y => by
        rw [map_mul, ← (IsIdempotentElem.one_sub o.pl.1.1).eq, mul_assoc, ← mul_assoc _ (le_pow_base_bound _ α), o.mapped_G_satisfies_condition m, mul_assoc, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_one₀ x (norm_nonneg _) y)
    exact (membership_iff_norm_conditions o.pl).2 ⟨product_closed_in p p', k _ p _ q q', Matrix.mul_inv_rev g.1 h.1 ▸ k _ (inverse_closed_in p') _ s' s⟩
theorem mk (h : α ∈ unitary_set_from_matrix D M ε) : ∃ g : unit_subgroup o, g.1.1 = α := ⟨⟨nonsingInvUnit α (det_unit_of (member_implies_condition h.1)), h⟩, rfl⟩
def Q : unit_subgroup o →* sq_matrix D.n ℚ_[l] := ((le_pow_base_bound ℚ_[l]).toMonoidHom.comp (Units.coeHom _)).comp (unit_subgroup o).subtype
def structure_factorization_bound (r : ℕ) : Set (unit_subgroup o) := {g | ‖Q o g‖ ≤ (l : ℝ) ^ r ∧ ‖Q o g⁻¹‖ ≤ (l : ℝ) ^ r}
def local_data_structure_weight_decomposition_proximity (a : ℕ) : Subgroup (unit_subgroup o) := ((D.tag_of (M * l ^ a)).map (Units.map (matrix_int_cast D.n).toMonoidHom)).comap (unit_subgroup o).subtype
instance : MulAction (unit_subgroup o) (vec_2 D.n ℝ) where
  smul g y := integrality_conditions_main g.1.1 y
  one_smul := one_one_id
  mul_smul _ _ := transitivity_of _ _
variable {o} {g h : unit_subgroup o}
theorem Q_inv_eq_embedding_inv : Q o g⁻¹ = le_pow_base_bound ℚ_[l] g.1.1⁻¹ := congrArg (le_pow_base_bound ℚ_[l]) (coe_units_inv g.1)
theorem lift_map_ring_equiv_compat (g : unit_subgroup o) : D.matroid_isomorphism D g.1.1 := member_implies_condition g.2.1
theorem mem_congruent_subgroup_iff_approx : g ∈ structure_factorization_bound o r ↔ is_clearable_by_scaling (l ^ r) g.1.1 := by rw [membership_char_q_scaled g.2.1, ← Q_inv_eq_embedding_inv]; rfl
theorem mem_open_subgroup_iff_gamma : g ∈ local_data_structure_weight_decomposition_proximity o a ↔ ∃ γ ∈ D.tag_of (M * l ^ a), int_vec_to_rat γ = g.1.1 :=
  exists_congr fun _ => and_congr_right fun _ => Units.ext_iff
theorem mem_open_subgroup_iff_norm_bound : g ∈ local_data_structure_weight_decomposition_proximity o a ↔ ‖Q o g - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ := mem_open_subgroup_iff_gamma.trans (norm_embedding_approx_iff_existence o.distance_bound_for_approximants_probabilistic_independence_bounds g.2.1).symm
theorem gamma_maps_into_open_subgroup {γ : gl_int D.n} (h : γ ∈ D.tag_of (M * l ^ a)) : ∃ g ∈ local_data_structure_weight_decomposition_proximity o a, g.1.1 = int_vec_to_rat γ :=
  let ⟨g, e⟩ := mk o (image_in o.pl (set_antitone_in_M (dvd_mul_right _ _) h)); ⟨g, mem_open_subgroup_iff_gamma.2 ⟨γ, h, e.symm⟩, e⟩
theorem open_sub_monotone (h : g ∈ local_data_structure_weight_decomposition_proximity o a) : g ∈ structure_factorization_bound o 0 :=
  have k : ∀ g ∈ local_data_structure_weight_decomposition_proximity o a, ‖Q o g‖ ≤ (l : ℝ) ^ 0 := fun _ h => let ⟨γ, _, e⟩ := mem_open_subgroup_iff_gamma.1 h; (real_pow_mono_int ⟨γ.1, e⟩).trans_eq (pow_zero _).symm
  ⟨k _ h, k _ (inv_mem h)⟩
theorem congruent_subgroup_inv_closed (p : g ∈ structure_factorization_bound o r) : g⁻¹ ∈ structure_factorization_bound o r := ⟨p.2, by rw [inv_inv]; exact p.1⟩
theorem congruent_subgroup_mul (p : g ∈ structure_factorization_bound o r) (q : h ∈ structure_factorization_bound o j) : g * h ∈ structure_factorization_bound o (r + j) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul p.1 q.1 (norm_nonneg _) (by positivity))
  · rw [_root_.mul_inv_rev, map_mul, add_comm, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul q.2 p.2 (norm_nonneg _) (by positivity))
theorem divisibility_property_univ (g : unit_subgroup o) : ∃ r, g ∈ structure_factorization_bound o r := g.2.1.2.1.imp fun _ => mem_congruent_subgroup_iff_approx.2
theorem conjugate_in_open_subgroup (e : a + 2 * r ≤ b) (p : g ∈ structure_factorization_bound o r) (q : h ∈ local_data_structure_weight_decomposition_proximity o b) : g * h * g⁻¹ ∈ local_data_structure_weight_decomposition_proximity o a := by
  have := zero_lt_one.trans (height_one_inv_le_two (l := l))
  rw [mem_open_subgroup_iff_norm_bound, show Q o (g * h * g⁻¹) - 1 = Q o g * (Q o h - 1) * Q o g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul p.1 ((mem_open_subgroup_iff_norm_bound.1 q).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ height_one_inv_le_two.le e)))
    (norm_nonneg _) (by positivity)) p.2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add, two_mul, pow_add]; field_simp
theorem finite_coset_covering (r a : ℕ) : ∃ s : Finset (unit_subgroup o), ∀ g ∈ structure_factorization_bound o r, ∃ t ∈ s, g * t⁻¹ ∈ local_data_structure_weight_decomposition_proximity o a := by
  have := zero_lt_one.trans (height_one_inv_le_two (l := l))
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 ((l : ℝ) ^ r)).totallyBounded.subset
    (show Q o '' structure_factorization_bound o r ⊆ _ by rintro _ ⟨g, p, rfl⟩; exact mem_closedBall_zero_iff.2 p.1)) ((l : ℝ) ^ (a + r))⁻¹ (by positivity)
  obtain ⟨s, s1, s2, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, t1, t2, rfl⟩
  refine ⟨s2.toFinset, fun g p => ?_⟩
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := Set.mem_iUnion₂.1 (sum_bounded_by_next_growth ⟨g, p, rfl⟩)
  refine ⟨u, s2.mem_toFinset.2 v, ?_⟩
  rw [mem_open_subgroup_iff_norm_bound, show Q o (g * u⁻¹) - 1 = (Q o g - Q o u) * Q o u⁻¹ by rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine ((norm_mul_le _ _).trans (mul_le_mul (mem_ball_iff_norm.1 w).le (s1 v).2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]; field_simp
theorem compactness_criterion {P : sq_matrix D.n ℚ → Prop} : specialized_witness_weighted_valuation_3 (l := l) {α ∈ unitary_set_from_matrix D M ε | P α} ↔ ∃ r, ∀ g : unit_subgroup o, P g.1.1 → g ∈ structure_factorization_bound o r :=
  exists_congr fun _ => ⟨fun h g p => mem_congruent_subgroup_iff_approx.2 (h _ ⟨g.2, p⟩), fun h _ m => by
    obtain ⟨g, rfl⟩ := mk o m.1; exact mem_congruent_subgroup_iff_approx.1 (h g m.2)⟩
theorem scalar_action_preserves_property (g : unit_subgroup o) (h : field_data D M ε y) : field_data D M ε (g • y) := by
  obtain ⟨s, e⟩ := divisibility_property_univ g
  have k : ∀ {P P' : sq_matrix D.n ℚ → Prop}, specialized_witness_weighted_valuation_3 (l := l) {α ∈ unitary_set_from_matrix D M ε | P α} → (∀ u : unit_subgroup o, P' u.1.1 → P (g⁻¹ * u * g).1.1) →
      specialized_witness_weighted_valuation_3 (l := l) {α ∈ unitary_set_from_matrix D M ε | P' α} := fun b c => let ⟨r, b⟩ := (compactness_criterion (o := o)).1 b
    (compactness_criterion (o := o)).2 ⟨_, fun u p => by simpa [mul_assoc] using congruent_subgroup_mul (congruent_subgroup_mul e (b _ (c u p))) (congruent_subgroup_inv_closed e)⟩
  have mm : ∀ (u v : unit_subgroup o) (U : nat_le_mul_class D.n), U.map (u * v).1.1.mulVecLin = (U.map v.1.1.mulVecLin).map u.1.1.mulVecLin := fun u v U => by
    rw [← Submodule.map_comp, ← mulVecLin_mul]; rfl
  have m1 : ∀ U : nat_le_mul_class D.n, U.map (1 : unit_subgroup o).1.1.mulVecLin = U := fun U => by
    rw [show (1 : unit_subgroup o).1.1 = 1 from rfl, mulVecLin_one, Submodule.map_id]
  refine ⟨matvec_mem_S (lift_map_ring_equiv_compat g) h.1, k h.2.1 fun u (p : u • g • y = g • y) => show (g⁻¹ * u * g) • y = y by simp [mul_smul, p],
    fun U t u v => k (h.2.2 (U.map g⁻¹.1.1.mulVecLin) ?_ (fun z => u ?_) fun z => v ?_) fun w p => ?_⟩
  · exact inv_smul_smul g y ▸ (f_property D D _ U _ (lift_map_ring_equiv_compat g⁻¹) t.1).2.2.2.2 t
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, Submodule.map_bot]
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, eq_top_iff]
    exact ((m1 ⊤).symm.trans (mul_inv_cancel g ▸ mm g g⁻¹ ⊤)).trans_le (Submodule.map_mono le_top)
  · rw [← mm, mul_inv_cancel_right, mm, p]
theorem of_lb_and (h : uniform_conjugation_bound D M ε) : ∃ c, ∀ H : Subgroup (unit_subgroup o), (∃ r, ∀ g ∈ H, g ∈ structure_factorization_bound o r) → ∃ β, ∀ g ∈ H, β * g * β⁻¹ ∈ structure_factorization_bound o c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt c (height_one_inv_le_two (l := l))
  refine ⟨k, fun H ⟨r, p⟩ => ?_⟩
  obtain ⟨β, m, q⟩ := h (H.map (Q o).toHomUnits) ⟨_, by rintro _ ⟨g, m, rfl⟩; exact (ball_iff_norm_le_adic_norm_subgroup_structure (by positivity)).2 (p g m).1⟩ (by
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨Units.isUnit _, matrix_set_preserved_under_ring_hom (Rat.castHom ℚ_[l]) (lift_map_ring_equiv_compat g).2.2.1⟩, fun ω w => ?_, (ball_iff_norm_le_adic_norm_subgroup_structure zero_le_one).2 ((membership_iff_norm_conditions o.pl).1 g.2).2.1⟩
    exact (map_mul (le_pow_base_bound ℚ_[l]) _ _).symm.trans ((congrArg _ (o.lin _ g.2.1 ω w)).trans (map_mul (le_pow_base_bound ℚ_[l]) _ _)))
  obtain ⟨β, rfl⟩ := mk o m
  have k : ∀ g ∈ H, ‖Q o (β * g * β⁻¹)‖ ≤ (l : ℝ) ^ k := fun g m => (nat_le_pow_T (by positivity)).2 fun i j => by
    rw [map_mul, map_mul, Q_inv_eq_embedding_inv]; exact (q _ ⟨g, m, rfl⟩ i j).trans e.le
  exact ⟨β, fun g m => ⟨k g m, by simpa [mul_assoc] using k _ (inv_mem m)⟩⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.adic_norm_subgroup_structure
