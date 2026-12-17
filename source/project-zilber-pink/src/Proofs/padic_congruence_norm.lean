import Proofs.dense_action_splitting_map
import Proofs.gl_modular_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence IsUltrametricDist
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
open frobenius_lift_framework (is_clearable_by_scaling)
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {L : structure_alt_jac n} {𝔥 : is_symplectic_form n ℚ_[l]} {g g' ε : sq_matrix n ℚ_[l]} {r : ℝ}
abbrev gl_n_over_l (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
theorem approx_norm (h : ‖g‖ ≤ r) (a : vec_2 n ℚ_[l]) : ‖g *ᵥ a‖ ≤ r * ‖a‖ :=
  have height_zero_real := (norm_nonneg g).trans h
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ k, g i k * a k‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul ((nat_le_pow_T height_zero_real).1 h i k) (norm_le_pi_norm a k) (norm_nonneg _) height_zero_real)
theorem t_pow_r_eq : (l : ℝ) ^ (-m : ℤ) = ‖(l : ℚ_[l])‖ ^ m := by rw [Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
theorem l_adic_norm_power_le_one : ‖(l : ℚ_[l])‖ ^ m ≤ 1 := pow_le_one₀ height_zero_real.le height_one_real.le
theorem three_way_shifted_sum {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b c : E} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')
theorem congruence_of_invariant_submodule (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : matrix_mv_polynomial_entries 𝔥 m g := fun a u _ => ⟨_, h a u, by rw [sub_self, norm_zero]; positivity⟩
theorem congruence_perturbation (h : matrix_mv_polynomial_entries 𝔥 m g) (d : ‖g' - g‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : matrix_mv_polynomial_entries 𝔥 m g' := fun a u v => (h a u v).imp fun _ q => ⟨q.1, three_way_shifted_sum (by
  rw [← sub_mulVec, t_pow_r_eq]; exact (approx_norm d a).trans (mul_le_of_le_one_right (by positivity) v)) q.2⟩
theorem matrix_product_preserves (b : ‖g‖ ≤ 1) (b' : ‖g'‖ ≤ 1) (h : matrix_mv_polynomial_entries 𝔥 m g) (h' : matrix_mv_polynomial_entries 𝔥 m g') : matrix_mv_polynomial_entries 𝔥 m (g * g') := fun a u v => by
  obtain ⟨c, c1, c2⟩ := h' a u v
  have abs_le_one_cases : ‖c - 0‖ ≤ 1 := three_way_shifted_sum (b := g' *ᵥ a) ((norm_sub_rev _ _).trans_le (c2.trans (t_pow_r_eq.trans_le l_adic_norm_power_le_one)))
    (by rw [sub_zero]; exact (approx_norm b' a).trans (by rwa [one_mul]))
  obtain ⟨d, d1, d2⟩ := h c c1 (by rwa [sub_zero] at abs_le_one_cases)
  refine ⟨d, d1, three_way_shifted_sum ?_ d2⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (approx_norm b _).trans (by rwa [one_mul])
theorem norm_mul_le_one (a : ‖g‖ ≤ 1) (b : ‖g'‖ ≤ 1) : ‖g * g'‖ ≤ 1 := (coordinate_cell a _).trans b
variable (L l) in
def units_subgroup : Subgroup (gl_n_over_l n l) where
  carrier := {g | parabolic_automorphism_structure L g.1 ∧ ‖g.1‖ ≤ 1 ∧ ‖g⁻¹.1‖ ≤ 1}
  mul_mem' a b := ⟨a.1.mul b.1, norm_mul_le_one a.2.1 b.2.1, norm_mul_le_one b.2.2 a.2.2⟩
  one_mem' := ⟨(nilpotent_ad_submonoid L).one_mem.2, sum_cubic_bound, sum_cubic_bound⟩
  inv_mem' {g} a := ⟨a.1.action_preserves_membership g.mul_inv, a.2.2, a.2.1⟩
theorem fixed_inv_of_fixed {u : gl_n_over_l n l} (k : u ∈ units_subgroup l L) (h : matrix_mv_polynomial_entries 𝔥 m u.1) : matrix_mv_polynomial_entries 𝔥 m u⁻¹.1 := by
  obtain ⟨j, ring_int_embedding, d⟩ := nat_poly_bound_growth_bound_predicates (G := (units_subgroup l L).toSubmonoid.map (Units.coeHom _)) (fun _ ⟨v, w, e⟩ => e ▸ ⟨w.2.1, _, ⟨_, (units_subgroup l L).inv_mem w, rfl⟩,
    v.mul_inv, v.inv_mul⟩) ⟨u, k, rfl⟩ (pow_pos (height_zero_real (l := l)) m)
  have p : ∀ i, matrix_mv_polynomial_entries 𝔥 m (u ^ i).1 := fun i => by
    induction i with
    | zero => exact congruence_of_invariant_submodule fun a v => by rwa [pow_zero, Units.val_one, one_mulVec]
    | succ i ih => exact pow_succ u i ▸ matrix_product_preserves (pow_mem k i).2.1 k.2.1 ih h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt ring_int_embedding
  refine congruence_perturbation (p i) ?_
  rw [norm_sub_rev, show (u ^ i).1 - u⁻¹.1 = (u.1 ^ (0 + i + 1) - 1) * u⁻¹.1 by
    rw [sub_mul, one_mul, pow_succ, mul_assoc, u.mul_inv, mul_one, zero_add, Units.val_pow_eq_pow_val]]
  exact (fiber_norm_scaling k.2.2 _).trans d.le
variable (L 𝔥 m) in
def matroid_structure_entropy_decomposition_determinant_4 : Subgroup (gl_n_over_l n l) where
  carrier := {g | g ∈ units_subgroup l L ∧ matrix_mv_polynomial_entries 𝔥 m g.1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, matrix_product_preserves a.1.2.1 b.1.2.1 a.2 b.2⟩
  one_mem' := ⟨one_mem _, congruence_of_invariant_submodule fun a v => by rwa [Units.val_one, one_mulVec]⟩
  inv_mem' a := ⟨inv_mem a.1, fixed_inv_of_fixed a.1 a.2⟩
theorem close_elements_ratio_in_fixed_subgroup {a b : gl_n_over_l n l} (p : a ∈ units_subgroup l L) (q : b ∈ units_subgroup l L) (d : ‖b.1 - a.1‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : a⁻¹ * b ∈ matroid_structure_entropy_decomposition_determinant_4 m L 𝔥 :=
  ⟨mul_mem (inv_mem p) q, congruence_perturbation (matroid_structure_entropy_decomposition_determinant_4 m L 𝔥).one_mem.2 (by
    rw [← inv_mul_cancel a, Units.val_mul, Units.val_mul, ← mul_sub]; exact (coordinate_cell p.2.2 _).trans d)⟩
theorem integral_unit_subgroup_iff {u : gl_n_over_l n l} : u ∈ units_subgroup l L ↔ unitary_condition L u.1 := by
  rw [unitary_condition, ← coe_units_inv, adic_norm_subgroup_structure.ball_iff_norm_le_adic_norm_subgroup_structure one_pos.le, adic_norm_subgroup_structure.ball_iff_norm_le_adic_norm_subgroup_structure one_pos.le]
  exact and_congr_left' ⟨fun h => ⟨u.isUnit, h⟩, And.right⟩
theorem integral_unit_subgroup_surj (h : unitary_condition L g) : ∃ u ∈ units_subgroup l L, u.1 = g := ⟨h.1.1.unit, integral_unit_subgroup_iff.2 h, rfl⟩
variable (L l) in
def bounded_at_level : Subgroup (gl_n_over_l n l) where
  carrier := {g | parabolic_automorphism_structure L g.1 ∧ g.1 ∈ height_inv_real_le_two L ℚ_[l]}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2 b.2⟩
  one_mem' := ⟨(nilpotent_ad_submonoid L).one_mem.2, one_mem _⟩
  inv_mem' {g} a := ⟨a.1.action_preserves_membership g.mul_inv, congruent_subgroup_inv_closed a.2 g.mul_inv⟩
def schwarz_vanishing_approximation (c : ε ∈ compose_single L ℚ_[l]) (i : ε * ε = ε) : bounded_at_level l L →* gl_n_over_l n l :=
  MonoidHom.toHomUnits ⟨⟨fun g => term_soudpy ε g.1.1, idempotent_interp_at_one⟩, fun a _ => idempotent_interp_multiplicative i (mem_congruent_subgroup_iff_approx.1 a.2.2 ε c)⟩
section
variable {c : ε ∈ compose_single L ℚ_[l]} {i : ε * ε = ε} {u : bounded_at_level l L}
theorem scalar_mul_in_integral_subgroup (b : ‖ε‖ ≤ 1) (p : ‖ε * u.1.1‖ ≤ 1) (q : ‖ε * u.1⁻¹.1‖ ≤ 1) : schwarz_vanishing_approximation c i u ∈ units_subgroup l L :=
  have e : ‖1 - ε‖ ≤ 1 := three_way_shifted_sum (b := 0) (by rw [sub_zero]; exact sum_cubic_bound) (by rwa [zero_sub, norm_neg])
  ⟨idempotent_preserves_unitary c i u.2.1, (norm_add_le_max _ _).trans (max_le p e), (norm_add_le_max _ _).trans (max_le q e)⟩
theorem scalar_mul_fixed_iff (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) : matrix_mv_polynomial_entries 𝔥 m (schwarz_vanishing_approximation c i u).1 ↔ matrix_mv_polynomial_entries 𝔥 m u.1.1 := forall₂_congr fun a v => by
  rw [show (schwarz_vanishing_approximation c i u).1 *ᵥ a = u.1.1 *ᵥ a by
    rw [← h a v, mulVec_mulVec, mulVec_mulVec, mem_congruent_subgroup_iff_approx.1 u.2.2 ε c]
    exact congrArg (· *ᵥ a) (idempotent_interp_right_absorb i (mem_congruent_subgroup_iff_approx.1 u.2.2 ε c))]
end
omit [Fact l.Prime] in
theorem norm_mul_product {N N' : ℕ} {α β : sq_matrix n ℚ} (a : is_clearable_by_scaling N α) (b : is_clearable_by_scaling N' β) : is_clearable_by_scaling (N * N') (α * β) := by
  obtain ⟨a1, a2, A, A', a3, a_le_t_minus_invR_times_J_with_Q⟩ := a
  obtain ⟨bound_iterated, k_leq_R_bound, B, B', card_le_two_pow_T, block_matrix_assembly⟩ := b
  refine ⟨Nat.mul_pos a1 bound_iterated, det_mul α β ▸ mul_ne_zero a2 k_leq_R_bound, A * B, B' * A', (map_mul (integer_cast_bound_at_level ℚ) _ _).trans ?_, (map_mul (integer_cast_bound_at_level ℚ) _ _).trans ?_⟩
  · rw [show integer_cast_bound_at_level ℚ A = _ from a3, show integer_cast_bound_at_level ℚ B = _ from card_le_two_pow_T, smul_mul_smul_comm, Nat.cast_mul]
  · rw [show integer_cast_bound_at_level ℚ B' = _ from block_matrix_assembly, show integer_cast_bound_at_level ℚ A' = _ from a_le_t_minus_invR_times_J_with_Q, smul_mul_smul_comm, Nat.cast_mul, mul_comm, Matrix.mul_inv_rev]
omit [Fact l.Prime] in
theorem unit_norm_one (γ : gl_int n) : is_clearable_by_scaling 1 (weight_decomposition_proximity.parameterized_level_map γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (weight_decomposition_proximity.parameterized_level_map γ).isUnit).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
omit [Fact l.Prime] in
theorem finite_transversal {A B : Type} [Inhabited A] {S : Set A} {s : Finset B} {R : A → B → Prop} (h : ∀ a ∈ S, ∃ t ∈ s, R a t) :
    ∃ s' : Finset A, s'.card ≤ s.card ∧ ∀ a ∈ S, ∃ a' ∈ s', a' ∈ S ∧ ∃ t, R a t ∧ R a' t := by
  classical
  choose! f q using fun t (u : ∃ a, a ∈ S ∧ R a t) => u
  exact ⟨s.image f, Finset.card_image_le, fun a u => let ⟨t, v, w⟩ := h a u
    ⟨f t, Finset.mem_image_of_mem f v, (q t ⟨a, u, w⟩).1, t, w, (q t ⟨a, u, w⟩).2⟩⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔥 : is_symplectic_form D.n ℚ_[l]} {γ : gl_int D.n} {ε T : sq_matrix D.n ℚ_[l]}
abbrev teichmuller_to_units (l : ℕ) [Fact l.Prime] : gl_int n →* gl_n_over_l n l := (weight_decomposition_proximity.shifted_finsupp_construction l).comp weight_decomposition_proximity.parameterized_level_map
theorem teichmuller_to_units_val (γ : gl_int n) : (teichmuller_to_units l γ).1 = zeta_eval_triple l γ.1 := integral_matrix_cast_to_l_adic _
variable (m 𝔥) in
def atom_collection : Subgroup (gl_int D.n) := D.tag_of 3 ⊓ (matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥).comap (teichmuller_to_units l)
theorem comap_membership {M : ℕ} (h : γ ∈ D.tag_of M) : teichmuller_to_units l γ ∈ units_subgroup l D.L :=
  ⟨teichmuller_to_units_val (l := l) γ ▸ ad_int_equivariance (((field_property_instance D M).1 γ).1 h).1, teichmuller_to_units_val (l := l) γ ▸ nz _, by rw [← map_inv, teichmuller_to_units_val]; exact nz _⟩
theorem element_in_intersection (h : γ ∈ D.tag_of 3) (c : congruent_mod_n (l ^ m) γ.1 1) : γ ∈ atom_collection m 𝔥 := ⟨h, comap_membership h, congruence_perturbation (matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥).one_mem.2 (by
  rw [teichmuller_to_units_val, Units.val_one, ← padic_matrix_one_map]; exact (nat_le_pow_T (by positivity)).2 (equiv_mod_l_pow_iff_entrywise_bound.1 c))⟩
theorem index_bound_e7_padic_matrix_and_dense_action {j : ℕ} (h : m ≤ j) : filtration_pair D (atom_collection m 𝔥) (15 * l ^ j) := ⟨Nat.mul_pos (by decide) (one_le_pow_2 j), Dvd.dvd.mul_right (by decide) _,
  fun γ u => element_in_intersection (p_adic_complete_regular.set_antitone_in_M (Dvd.dvd.mul_right (by decide) _) u) (approx_cong_of_dvd ((pow_dvd_pow l h).mul_left 15) (((field_property_instance D _).1 γ).1 u).2),
  inf_le_left⟩
variable (l) in
theorem property_R_monotone_with_params (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (implies_E : is_constructible_curve D) : ∃ r > 0, ∀ (𝔥 : is_symplectic_form D.n ℚ_[l]) (m : ℕ) (s : Finset (sq_matrix D.n ℚ_[l])),
    (∀ g ∈ s, unitary_condition D.L g ∧ approx_pair_polynomial_approximation_bounds_2 r g 1 ∧ ∀ g' ∈ s, matrix_mv_polynomial_entries 𝔥 m (g⁻¹ * g') → g = g') → s.card ≤ (atom_collection m 𝔥).relIndex (D.tag_of 3) := by
  obtain ⟨r, rho_preserves_integral_subring, H⟩ := mod_three_cancellation_stabilizer.cocycle_ray_open D l (D.tag_of 3) le_rfl (ad_in_span_of_level_set_differences extract_witness_from_existential_bounded_field_degree_framework implies_E three_pos dvd_rfl)
  refine ⟨r, rho_preserves_integral_subring, fun 𝔥 m s h => ?_⟩
  have p := pow_pos (height_zero_real (l := l)) m
  choose f f1 f2 using fun g : s => H g (h g g.2).1.1 (h g g.2).2.1 _ p
  choose u u1 double_submodule_via_product using fun g : s => integral_unit_subgroup_surj (h g g.2).1
  haveI : NeZero (l ^ m) := ⟨(one_le_pow_2 m).ne'⟩
  haveI : ((atom_collection m 𝔥).subgroupOf (D.tag_of 3)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod (l ^ m)))).comp (D.tag_of 3).subtype).ker) fun γ q =>
      element_in_intersection γ.2 (congruent_mod_N_iff_map_zmod.2 ((congrArg Units.val q).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have q : ∀ g, (u g)⁻¹ * teichmuller_to_units l (f g) ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥 := fun g => close_elements_ratio_in_fixed_subgroup (u1 g) (comap_membership (f1 g)) (double_submodule_via_product g ▸ ((matrix_norm_lt_iff_entries_lt p).2 (f2 g)).le)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g => (QuotientGroup.mk ⟨f g, f1 g⟩ : D.tag_of 3 ⧸ (atom_collection m 𝔥).subgroupOf _)) fun g g' e =>
    Subtype.ext ((h g g.2).2.2 g' g'.2 ?_)
  have := mul_mem (mul_mem (q g) (show teichmuller_to_units l ((f g)⁻¹ * f g') ∈ _ from (QuotientGroup.eq.1 e).2)) (inv_mem (q g'))
  rw [map_mul, map_inv, show (u g)⁻¹ * teichmuller_to_units l (f g) * ((teichmuller_to_units l (f g))⁻¹ * teichmuller_to_units l (f g')) * ((u g')⁻¹ * teichmuller_to_units l (f g'))⁻¹ = (u g)⁻¹ * u g' by
    group] at this
  rw [← double_submodule_via_product, ← double_submodule_via_product, ← coe_units_inv]
  exact this.2
omit [Fact l.Prime] in
theorem set_Q_membership {g : weight_decomposition_proximity.algebraic_group_decomposition D.n} (a : D.Hom D g.1) (b : g.1 ∈ height_inv_real_le_two D.L ℚ) : g ∈ weight_decomposition_proximity.Q D :=
  ⟨⟨⟨a.1, parabolic_automorphism_structure.action_preserves_membership a.1 g.mul_inv⟩, fun X c => (centralizer_iff_commute_with_W.1 b X c).symm, fun X c => (centralizer_iff_commute_with_W.1 (congruent_subgroup_inv_closed b g.mul_inv) X c).symm⟩,
    Subgroup.subset_closure a⟩
omit [Fact l.Prime] in
theorem component_in_rational (ul : commutativity_condition) (h : γ ∈ D.tag_of 3) : frobenius_lift_framework.map_int_to_rat γ.1 ∈ height_inv_real_le_two D.L ℚ :=
  centralizer_iff_commute_with_W.2 (ul D 2 3 Nat.prime_two le_rfl (by decide) _ (integral_matrix_maps_to_congruence_group two_pos h))
theorem Q_element_mapping {g : weight_decomposition_proximity.algebraic_group_decomposition D.n} (h : g ∈ weight_decomposition_proximity.Q D) : weight_decomposition_proximity.shifted_finsupp_construction l g ∈ bounded_at_level l D.L :=
  have a : parabolic_automorphism_structure D.L g.1 := h.1.1.1
  have b : g.1 ∈ height_inv_real_le_two D.L ℚ := centralizer_iff_commute_with_W.2 fun X c => (h.1.2.1 X c).symm
  show parabolic_automorphism_structure D.L (map_int_poly_to_rat ℚ_[l] g.1) ∧ map_int_poly_to_rat ℚ_[l] g.1 ∈ height_inv_real_le_two D.L ℚ_[l] from ⟨matrix_set_preserved_under_ring_hom (Rat.castHom ℚ_[l]) a, centralizer_scalar_extension b⟩
omit [Fact l.Prime] in
theorem dim_monotone_subset {Γ Ξ h_dense_subspace d} (h : covering_by_dependence D Γ h_dense_subspace d) (e : Ξ ⊆ h_dense_subspace) : covering_by_dependence D Γ Ξ d :=
  let ⟨k, U, x, d, p, q, H⟩ := h
  ⟨k, U, x, d, p, q, fun y u => H y (e u)⟩
variable (T 𝔥 m) in
def avg_det (c : ε ∈ compose_single D.L ℚ_[l]) (i : ε * ε = ε) (N : ℕ) : Set (weight_decomposition_proximity.algebraic_group_decomposition D.n) := {δ | δ ∈ weight_decomposition_proximity.Q D ∧ δ ≠ 1 ∧ is_clearable_by_scaling N δ.1 ∧
  ∃ κ : bounded_at_level l D.L, (weight_decomposition_proximity.shifted_finsupp_construction l δ * κ.1).1 = κ.1.1 * T ∧ schwarz_vanishing_approximation c i κ ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥}
set_option maxHeartbeats 800000 in
theorem main_bound_theorem_e7_padic_matrix_and_dense_action (ad_orthogonality : weight_decomposition_proximity.orbit_covering_bound) (ul : commutativity_condition) {w r Δ : ℕ} {z : _ → Fin r → ℂ} (em : W.embedding_data_automorphic_transfer_framework D 3 w z Δ) (N : ℕ) (c : ε ∈ compose_single D.L ℚ_[l])
    (i : ε * ε = ε) (b : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) (t : T * ε = ε * T) : ∃ C, ∀ (m : ℕ) (s : Finset (sq_matrix D.n ℚ_[l])) Ξ,
    (∀ g, unitary_condition D.L g → g * T = T * g → ∃ g' ∈ s, unitary_condition D.L g' ∧ matrix_mv_polynomial_entries 𝔥 m (g'⁻¹ * g)) →
    (∀ y ∈ Ξ, y ∈ D.X ∧ ∃ δ ∈ avg_det m 𝔥 T c i N, integrality_conditions_main δ.1 y = y) → covering_by_dependence D (atom_collection m 𝔥) Ξ (s.card * C) := by
  obtain ⟨c₀, ad_orthogonality⟩ := ad_orthogonality D.n
  refine ⟨(Δ + N + 2) ^ c₀, fun m s Ξ hs h_stabilizer_15 => ?_⟩
  have lq : ∀ g ∈ (D.tag_of 3).map weight_decomposition_proximity.parameterized_level_map, g ∈ weight_decomposition_proximity.Q D ∧ is_clearable_by_scaling 1 g.1 ∧ weight_decomposition_proximity.shifted_finsupp_construction l g ∈ units_subgroup l D.L := by
    rintro _ ⟨γ, u, rfl⟩
    exact ⟨set_Q_membership (integral_matrix_maps_to_congruence_group two_pos u).1 (component_in_rational ul u), unit_norm_one γ, comap_membership u⟩
  have eval_poly_mv_at : ∀ u : bounded_at_level l D.L, u.1 ∈ units_subgroup l D.L → schwarz_vanishing_approximation c i u ∈ units_subgroup l D.L := fun u k => scalar_mul_in_integral_subgroup b (norm_mul_le_one b k.2.1) (norm_mul_le_one b k.2.2)
  refine dim_monotone_subset (ad_orthogonality D w r z Δ N _ s.card (atom_collection m 𝔥)
    (fun δ => {g | δ.2 = δ.1 ∧ g ∈ (D.tag_of 3).map weight_decomposition_proximity.parameterized_level_map ∧ g⁻¹ * δ.1 * g ∈ avg_det m 𝔥 T c i N}) le_rfl em (index_bound_e7_padic_matrix_and_dense_action le_rfl) fun δ => ⟨?_, ?_⟩)
    fun y u => ?_
  rotate_right
  · obtain ⟨v, δ, a, e⟩ := h_stabilizer_15 y u
    exact ⟨(δ, δ), 1, ⟨rfl, one_mem _, by simpa using a⟩, y, v, e, e, ((congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)).symm⟩
  · rintro g ⟨e, u, a⟩
    have e' : δ.1 = g * (g⁻¹ * δ.1 * g) * g⁻¹ := by group
    have o : δ.1 ∈ weight_decomposition_proximity.Q D ∧ is_clearable_by_scaling N δ.1.1 := e' ▸ ⟨mul_mem (mul_mem (lq g u).1 a.1) (inv_mem (lq g u).1), by
      simpa only [one_mul, mul_one, Units.val_mul] using norm_mul_product (norm_mul_product (lq g u).2.1 a.2.2.1) (lq _ (inv_mem u)).2.1⟩
    refine ⟨(lq g u).1, fun z => a.2.1 (by simp [z]), by simpa [e] using o, fun γ v => ⟨by rw [e], mul_mem v u, ?_⟩⟩
    rwa [show (γ * g)⁻¹ * (γ * δ.1 * γ⁻¹) * (γ * g) = g⁻¹ * δ.1 * g by group]
  · have e : ∀ g, g ∈ (D.tag_of 3).map weight_decomposition_proximity.parameterized_level_map → g⁻¹ * δ.1 * g ∈ avg_det m 𝔥 T c i N → ∃ κ g' : bounded_at_level l D.L, g'.1 = weight_decomposition_proximity.shifted_finsupp_construction l g ∧
        schwarz_vanishing_approximation c i κ ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥 ∧ (weight_decomposition_proximity.shifted_finsupp_construction l δ.1).1 * (g' * κ).1.1 = (g' * κ).1.1 * T := fun g u ⟨_, _, _, κ, a, a'⟩ =>
      ⟨κ, ⟨_, Q_element_mapping (lq g u).1⟩, rfl, a', show _ * (weight_decomposition_proximity.shifted_finsupp_construction l g * κ.1).1 = (weight_decomposition_proximity.shifted_finsupp_construction l g * κ.1).1 * T by
        rw [Units.val_mul _ κ.1, mul_assoc, ← a, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul, map_inv]
        exact congrArg _ (by group)⟩
    by_cases z : ∃ g, g ∈ (D.tag_of 3).map weight_decomposition_proximity.parameterized_level_map ∧ g⁻¹ * δ.1 * g ∈ avg_det m 𝔥 T c i N
    swap
    · exact ⟨∅, Nat.zero_le _, fun g u => (z ⟨g, u.2⟩).elim⟩
    obtain ⟨g₀, u₀, a₀⟩ := z
    obtain ⟨infinite_place_coefficient_data, g₁, e₀, p₀, q₀⟩ := e g₀ u₀ a₀
    have k₀ : schwarz_vanishing_approximation c i (g₁ * infinite_place_coefficient_data) ∈ units_subgroup l D.L := map_mul (schwarz_vanishing_approximation c i) _ _ ▸ mul_mem (eval_poly_mv_at _ (e₀ ▸ (lq _ u₀).2.2)) p₀.1
    generalize g₁ * infinite_place_coefficient_data = v at q₀ k₀
    obtain ⟨s', s1, s2⟩ := finite_transversal (s := s) (S := {g | g ∈ (D.tag_of 3).map weight_decomposition_proximity.parameterized_level_map ∧ g⁻¹ * δ.1 * g ∈ avg_det m 𝔥 T c i N}) (R := fun g t =>
      ∃ (g' : bounded_at_level l D.L) (u : gl_n_over_l D.n l), g'.1 = weight_decomposition_proximity.shifted_finsupp_construction l g ∧ u.1 = t ∧ u⁻¹ * ((schwarz_vanishing_approximation c i v)⁻¹ * schwarz_vanishing_approximation c i g') ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥) fun g u => by
        obtain ⟨κ, g', e1, p, q⟩ := e g u.1 u.2
        have k : schwarz_vanishing_approximation c i (v⁻¹ * (g' * κ)) ∈ units_subgroup l D.L := by
          rw [map_mul, map_mul, map_inv]
          exact mul_mem (inv_mem k₀) (mul_mem (eval_poly_mv_at _ (e1 ▸ (lq _ u.1).2.2)) p.1)
        have cm : Commute (v.1⁻¹.1 * (g' * κ).1.1) T := by
          rw [commute_iff_eq, mul_assoc, ← q, ← mul_assoc, ← mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2
            q₀).trans (mul_assoc _ _ _))]
        obtain ⟨t', t1, t2, sum_bounded_by_next_growth⟩ := hs _ (integral_unit_subgroup_iff.1 k) (((Commute.symm t).mul_left cm).add_left ((Commute.one_left T).sub_left (Commute.symm t)))
        obtain ⟨u', u1, rfl⟩ := integral_unit_subgroup_surj t2
        have := mul_mem (show u'⁻¹ * _ ∈ matroid_structure_entropy_decomposition_determinant_4 m D.L 𝔥 from ⟨mul_mem (inv_mem u1) k, by rwa [← coe_units_inv] at sum_bounded_by_next_growth⟩) (inv_mem p)
        rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_right] at this
        exact ⟨_, t1, g', u', e1, rfl, this⟩
    refine ⟨s', s1, fun g u => ?_⟩
    obtain ⟨a, a1, a2, _, ⟨g', u', e1, rfl, p⟩, g'', u'', e2, g_inverse_lipschitz, p'⟩ := s2 g u.2
    obtain ⟨γ, w, eventually_property_c_at_top⟩ := mul_mem (inv_mem a2.1) u.2.1
    have := mul_mem (inv_mem p') p
    rw [Units.ext g_inverse_lipschitz, show (u'⁻¹ * ((schwarz_vanishing_approximation c i v)⁻¹ * schwarz_vanishing_approximation c i g''))⁻¹ * (u'⁻¹ * ((schwarz_vanishing_approximation c i v)⁻¹ * schwarz_vanishing_approximation c i g')) = (schwarz_vanishing_approximation c i g'')⁻¹ * schwarz_vanishing_approximation c i g' by
      group, ← map_inv, ← map_mul] at this
    refine ⟨a, a1, γ, ⟨w, comap_membership w, ?_⟩, eventually_property_c_at_top⟩
    rw [MonoidHom.comp_apply, eventually_property_c_at_top, map_mul, map_inv, ← e1, ← e2]
    have r := (scalar_mul_fixed_iff h).1 this.2
    rwa [Subgroup.coe_mul, Subgroup.coe_inv] at r
end almost_complex_lattice_automorphic.E7
