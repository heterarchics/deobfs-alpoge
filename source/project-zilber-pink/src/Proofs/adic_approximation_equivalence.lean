import Proofs.adic_approximation_submonoids

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix data_bundle_almost_complex_lattice_automorphic K
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p N : ℕ} {a b t t' κ γ : sq_matrix D.n (contraction_like_map p)} [Fact p.Prime] {C : D.galois_descent_data_approximation_admissibility}

structure hensel_lift_structure (e : p_adic_data_structure D C p) : Prop where
  h3 : 3 < p
  refl : ∀ {P : triplet_structure e}, P.base_change_data → approximable_by_witness P P
  pt : ∀ {P : triplet_structure e}, P.base_change_data → ∃ E c x, shift_le_x (⟨P.y, P.a, E⟩ : triplet_structure e) c x 1
  free : ∀ {P : triplet_structure e}, P.base_change_data → ∀ k ∈ unit_approximation_set D p 3, approximable_by_witness P (P.mul_preservation k) → k = 1
  symm : ∀ {P Q : triplet_structure e}, approximable_by_witness P Q → approximable_by_witness Q P
  trans : ∀ {P Q T : triplet_structure e}, approximable_by_witness P Q → approximable_by_witness Q T → approximable_by_witness P T
  hk : ∀ {P Q : triplet_structure e} {η}, η ∈ transfer_structure_congruence D p → approximable_by_witness P Q → approximable_by_witness (P.mul_preservation η) (Q.mul_preservation η)
  Z_satisfies_relation : ∀ {P : triplet_structure e} {c x h}, shift_le_x P c x h → ∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h', ∃ Q, approximable_by_witness P Q ∧ shift_le_x Q c x' h'
  matrix_conjugate : ∀ {P : triplet_structure e} {c x h}, shift_le_x P c x h → ∃ P', compatible_data e.v.σ P P'
  matrix_conjugation_alg_hom : ∀ {P P' Q Q' : triplet_structure e}, compatible_data e.v.σ P P' → compatible_data e.v.σ Q Q' → approximable_by_witness P Q → approximable_by_witness P' Q'
variable {e : p_adic_data_structure D C p} {P Q P' Q' : triplet_structure e}
def gamma_condition (P : triplet_structure e) (γ : sq_matrix D.n (contraction_like_map p)) : Prop := ∀ P', period_domain_seminorm_axiom_bundle P P' → approximable_by_witness P' (P.mul_preservation γ)
theorem zeta_norm_bounds : equivalence_relation_def_adic_approximation_submonoids P P := component_equality_implies_equivalence rfl rfl
namespace hensel_lift_structure
variable (k : hensel_lift_structure e)
include k

theorem relation_transitive_kappa_relation_properties (r : approximable_by_witness P Q) (h : period_domain_seminorm_axiom_bundle P P') (h' : period_domain_seminorm_axiom_bundle Q Q') : approximable_by_witness P' Q' := by
  have l : ∀ P P' : triplet_structure e, P.base_change_data → period_domain_seminorm_axiom_bundle P P' → ∃ P₀ P₁, equivalence_relation_def_adic_approximation_submonoids P₀ P ∧ compatible_data e.v.σ P₀ P₁ ∧ equivalence_relation_def_adic_approximation_submonoids P' P₁ := fun P P' o h => by
    obtain ⟨E, c, x, a⟩ := k.pt o
    obtain ⟨P₁, c⟩ := k.matrix_conjugate a
    obtain ⟨_, _, _, _, -, -, -, y, u, u', E', m, l, q⟩ := id c
    exact ⟨⟨P.y, P.a, E⟩, _, component_equality_implies_equivalence rfl rfl, c, (relation_transitivity_via_common_source k.h3 h (Q' := ⟨y, u' * P.a, E'⟩) ⟨u, u', m, l, rfl⟩).trans (eq' q)⟩
  obtain ⟨_, _, a1, a2, a3⟩ := l _ _ (implies_adic_approximation_submonoids r) h
  obtain ⟨_, _, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := l _ _ (implies_adic_approximation_submonoids (k.symm r)) h'
  exact rel_implies a3 card_le_two_pow_T (k.matrix_conjugation_alg_hom a2 k_leq_R_bound (rel_implies a1 bound_iterated r))

theorem exists_related_via_kappa (u : P.a ∈ unit_approximation_set D p 3) (v : Q.a ∈ unit_approximation_set D p 3) (s : matrix_degree_bounded.multiplicative_submultiplicative e.w C 3 0 P.y Q.y) : ∃ κ ∈ unit_approximation_set D p 3, approximable_by_witness P (Q.mul_preservation κ) := by
  have o : matrix_degree_bounded.has_good_index e.w C P.y := s.imp fun _ h => h.1
  obtain ⟨c, m, x, E, on⟩ : ∃ c ∈ e.𝒜 3, ∃ x E, c.is_pull_family x P.y E := e.full_system_cond.cover 1 _ (Nat.coprime_one_left p) o
  obtain ⟨x', ⟨E', h_valid_index⟩, d⟩ := ((c.p_adic_norm_bound x _ E on _).1 s).exists
  obtain ⟨Q₁, r, -, -, Q₂, q_bracket_bound, pm_identity, E₀, ev_negation_identity, -⟩ := k.Z_satisfies_relation (P := ⟨P.y, P.a, E⟩) (h := 1) ⟨m, ⟨o, u.1⟩, ⟨P.y, P.a, E⟩,
    ⟨1, Nat.coprime_one_left p, 1, positive_d, (hom_identity_action _).symm, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul], by rw [one_integral_extension_automorphism, Matrix.mul_one]⟩, u, E, on,
    (Matrix.one_mul E).symm⟩ x' (fun f => (valuation_lt_instance e.toLoc _).2 ((Valuation.map_sub_swap _ _ _).trans_lt (d f))) 1
  obtain ⟨δ, g, e1, -⟩ := ((c.fr x' _ E' h_valid_index).2.2 _ _).1 ev_negation_identity
  have w := modular_set_mul_closed (unit_in_level_set k.h3 (gamma_construction_in_special_set g)) v
  refine ⟨_, modular_set_mul_closed (inverse_in_level_set k.h3 w) pm_identity, rel_implies (P' := ⟨P.y, P.a, E⟩) (component_equality_implies_equivalence rfl rfl) ((rel_from_delta_conditions (P := Q.mul_preservation _) g e1 ?_).trans (eq' q_bracket_bound).symm) r⟩
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← mul_assoc, right_inverse_in_units_set k.h3 w.1, one_mul]

theorem ultrafilter_prod (o : P.base_change_data) (u : P.a ∈ unit_approximation_set D p 3) (g : γ ∈ transfer_structure_congruence D p) (z : gamma_condition P γ) (j : ℕ) : ∃ Q : triplet_structure e, Q.a ∈ unit_approximation_set D p 3 ∧
    approximable_by_witness Q (P.mul_preservation (γ ^ j)) ∧ valid_params_probabilistic_independence_bounds (fun i => (e.v.σ ^ j) (C.θ 3 P.y i)) (C.θ 3 Q.y) := by
  induction j with
  | zero => exact ⟨P, u, by rw [pow_zero, one_p_adic_valuation_galois_2_2]; exact k.refl o, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ j ih =>
    obtain ⟨Q, a, b, s, s0, c⟩ := ih
    obtain ⟨P', f, -⟩ := existence_of_transformed_point k.h3 o
    obtain ⟨Q', f', a', s', s1, c'⟩ := existence_of_transformed_point k.h3 (implies_adic_approximation_submonoids b)
    refine ⟨Q', a' a, ?_, s' * e.v.σ s, mul_ne_zero s1 ((map_ne_zero _).2 s0), funext fun i => ?_⟩
    · rw [pow_succ', ← mul_p_adic_valuation_galois_2_5]
      exact k.trans (k.relation_transitive_kappa_relation_properties b f' (f.mul_preservation _)) (k.hk (mem_set_pow_closed g j) (z _ f))
    · rw [c', c, pow_succ']
      exact (congrArg (s' * ·) (map_mul e.v.σ _ _)).trans (mul_assoc _ _ _).symm

theorem group_action_fixes_z (o : P.base_change_data) (u : P.a ∈ unit_approximation_set D p 3) (g : γ ∈ transfer_structure_congruence D p) (z : gamma_condition P γ) {f : ℕ} (g' : γ ^ f ∈ unit_approximation_set D p 3) :
    ∃ (i : _) (x : _ → e.w.V), matrix_degree_bounded.matrix_inverse_data e.w C i P.y ∧ ∀ j, (x j : ℂ) = C.θ 3 P.y j / C.θ 3 P.y i ∧
      IsLocalRing.residue _ (x j) ^ p ^ f = IsLocalRing.residue _ (x j) := by
  obtain ⟨Q, a, b, c⟩ := k.ultrafilter_prod o u g z f
  obtain ⟨i, -, ch, h⟩ := (e.M_of.red _ _).1 (existence_scaled_bound k.h3 b a (modular_set_mul_closed u g') (implies_y_in_X o :))
  refine ⟨i, fun j => ⟨_, ch.2.2.1 j⟩, ch, fun j => ⟨rfl, ?_⟩⟩
  obtain ⟨m, r⟩ := sigma_iterate_residue_power e.toLoc ⟨_, ch.2.2.1 j⟩ f
  have := h j
  rw [growth_factor_growth_sequence_moments c, ← map_div₀] at this
  exact r.symm.trans ((reindex_eq_standard _ _).2 this)

theorem special_perm_commutes_with_product (u : t ∈ transfer_structure_congruence D p) (u' : t' ∈ transfer_structure_congruence D p) (h : unit_norm_condition_p_adic_valuation_galois_2 N t) (h' : unit_norm_condition_p_adic_valuation_galois_2 N t')
    (c : p_adic_approximation_p_adic_valuation_galois_2 (3 * N ^ 2) ((N : contraction_like_map p) • t') ((N : contraction_like_map p) • t)) (v : κ ∈ unit_approximation_set D p (3 * N ^ 2)) (r : approximable_by_witness (P.mul_preservation κ) Q)
    (a : approximable_by_witness P' (P.mul_preservation t)) (b : approximable_by_witness Q' (Q.mul_preservation t')) (r' : approximable_by_witness (P'.mul_preservation κ) Q') : t * κ = κ * t' := by
  have g := target_set_mul_closed u v.1
  have := k.hk (inverse_in_units_set k.h3 g).2 (k.trans (k.trans (k.trans (k.symm (k.hk v.1 a)) r') b) (k.symm (k.hk u' r)))
  rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, ← mul_assoc, right_inverse_in_units_set k.h3 g, one_p_adic_valuation_galois_2_2] at this
  have := k.free (implies_adic_approximation_submonoids this) _ (by
    rw [Matrix.mul_inv_rev, ← mul_assoc t']
    exact modular_set_mul_closed (membership_divisibility_monotone (dvd_mul_right _ _) v) (scaled_conjugate_in_level_3 k.h3 u' u h' h c (inverse_in_level_set k.h3 v))) this
  rw [← one_mul (t * κ), ← this, mul_assoc, mul_assoc, left_inverse_in_units_set k.h3 g, mul_one]

theorem conjugate_sandwich_eq_id (u : a ∈ transfer_structure_congruence D p) (v : b ∈ transfer_structure_congruence D p) (h : a⁻¹ * t * a * κ = κ * (b⁻¹ * t * b)) : a * κ * b⁻¹ * t = t * (a * κ * b⁻¹) := by
  linear_combination (norm := noncomm_ring) right_inverse_in_units_set k.h3 u * t * a * κ * b⁻¹ - a * h * b⁻¹ - a * κ * b⁻¹ * t * right_inverse_in_units_set k.h3 v

theorem norm (g : a ∈ transfer_structure_congruence D p) (g' : t ∈ transfer_structure_congruence D p) (z : normalized_ratio_power P γ) (r : approximable_by_witness P (P.mul_preservation t)) : ∃ Q : triplet_structure e, equivalence_relation_def_adic_approximation_submonoids (P.mul_preservation a) Q ∧ Q.base_change_data ∧
    Q.a ∈ unit_approximation_set D p 3 ∧ gamma_condition Q (a⁻¹ * γ * a) ∧ approximable_by_witness Q (Q.mul_preservation (a⁻¹ * t * a)) := by
  have o : (P.mul_preservation a).base_change_data := ⟨(implies_adic_approximation_submonoids r).1, target_set_mul_closed (implies_adic_approximation_submonoids r).2 g⟩
  obtain ⟨E, _, _, -, -, Q, q, u, -⟩ := k.pt o
  replace q : equivalence_relation_def_adic_approximation_submonoids (P.mul_preservation a) Q := (eq' q :)
  have s : ∀ x, (P.mul_preservation x).mul_preservation a = (P.mul_preservation a).mul_preservation (a⁻¹ * x * a) := fun x => by
    rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, ← mul_assoc, ← mul_assoc, right_inverse_in_units_set k.h3 g, one_mul]
  obtain ⟨-, y, v, v', E', m, l, z⟩ := z
  replace z := k.hk g z
  replace r := k.hk g r
  rw [s] at z r
  exact ⟨Q, q, q.integral_at_top o, u, fun _ f => k.trans (k.relation_transitive_kappa_relation_properties (rel_implies q.symm zeta_norm_bounds (k.refl o)) f (period_domain_seminorm_axiom_bundle.mul_preservation (P' := ⟨y, v' * P.a, E'⟩)
    ⟨v, v', m, l, rfl⟩ a)) (rel_implies zeta_norm_bounds (q.symm.mul_preservation _) z), rel_implies q.symm (q.symm.mul_preservation _) r⟩
end hensel_lift_structure

variable (e) in
def polynomially_bounded_polynomial_bounded_homomorphism (n₀ M N B : ℕ) : Prop := ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → triplet_structure e) (a : ι → sq_matrix D.n (contraction_like_map p)),
  OpSubgroupStructure p M → B < s.card → θ ∈ transfer_structure_congruence D p → (∀ i ∈ s, normalized_ratio_power (P i) γ ∧ approximable_by_witness (P i) ((P i).mul_preservation θ) ∧ a i ∈ transfer_structure_congruence D p ∧
    (∀ k, unit_norm_condition_p_adic_valuation_galois_2 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ unit_norm_condition_p_adic_valuation_galois_2 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ unit_approximation_set D p M,
    let η := a i * κ * (a j)⁻¹
    η ∈ e.good_p_adic_elements ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ approximable_by_witness ((P i).mul_preservation η) (P j)
variable (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : combined_implications) (trace_norm_lt_one_implies_x_small : finite_class_number_property) (approximation_main_estimate : auxiliary_field_reduction) (red : self_referential_property) (property_one_from_group_and_function : equivariant_polynomial_functor_property)
include ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function
theorem uniform_bound_exists_adic_approximation_submonoids (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : local_data_structure_weight_decomposition_proximity D C) (s : Top.is_zero_or_monomial D) : ∃ (c : ℕ) (F : ℕ → ℕ), ∀ (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D C p),
    e.tolocal_data_structure_weight_decomposition_proximity = g → c < p → ∀ n₀ M N, polynomially_bounded_polynomial_bounded_homomorphism e n₀ M N ((M * N * p) ^ F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g s
  obtain ⟨N₀, -, fintype_index⟩ := property_R_monotone_with_params matrix_block_embedding trace_norm_lt_one_implies_x_small g
  refine ⟨c₁ + c₂ + 3, fun n₀ => C.r 3 + ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial * C.r 3 + ((2 + n₀ ^ 2) * D.n * D.n +
    (3 * n₀ ^ 2 * D.n * D.n + (2 * D.n * D.n + N₀))), fun p _ e eg l n₀ M N γ θ ι S P a lv card small_power_threshold h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  beta_reduce at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := red p e eg (by omega)
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega) 1
  rw [pow_one] at property_one_from_group_and_function
  have k : hensel_lift_structure e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (minimum_exponential_sum_implies_zero_derivative _ _ _ _ a).2.2.1,
    fun a => (property_one_from_group_and_function _).1 _ _ _ a, fun a b => (((property_one_from_group_and_function _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := reduction_type_nonempty p
  obtain ⟨-, cl, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := fintype_index p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have triangular_action_conditions := (h i₀ m₀).2.2.2.2.1
  have h_height_growth := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ transfer_structure_congruence D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ transfer_structure_congruence D p, (a i)⁻¹ * t * a i ∈ transfer_structure_congruence D p := fun i t m => target_set_mul_closed (target_set_mul_closed (inverse_in_units_set h3 (ga i)).2 m) (ga i)
  choose Q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure using fun i : S => k.norm (ga i) small_power_threshold (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 c0_prime_bound n0_times_c0_cubed_bound using fun i : S => k.group_action_fixes_z (pm_identity i) (ev_negation_identity i) (gc i _ h_height_growth) (four_arg_typed_product i) (power_factorial_in_level_set h3 (gc i _ h_height_growth) fun j => by
    rw [conjugate_power_identity_adic_approximation_submonoids (right_inverse_in_units_set h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at n0_times_c0_cubed_bound
  obtain ⟨R, bad_reduction_condition, galois_root_adjoin⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have f_i_nonzero : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ f_i_nonzero (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ f_i_nonzero (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ unit_approximation_set D p 3, approximable_by_witness (Q i) ((Q j).mul_preservation κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, galois_root_adjoin _ (n0_times_c0_cubed_bound i j)⟩), fun i j c => k.exists_related_via_kappa (ev_negation_identity i) (ev_negation_identity j) ((e.M_of.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (reindex_eq_standard _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [c0_prime_bound] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ matrix_right_inverse matrix_left_inverse using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos triangular_action_conditions 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨obtain_pair, hκ⟩ := zmod_char_group_homomorphism D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨h_left_kernel_2, hγ⟩ := zmod_char_group_homomorphism D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨h_convergence_2, hθ⟩ := zmod_char_group_homomorphism D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, obtain_pair (κ i),
      h_left_kernel_2 ((n₀ : contraction_like_map p) • ((a i)⁻¹ * γ * a i)), h_convergence_2 ((N : contraction_like_map p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have block_matrix_type := Nat.le_of_dvd lv.1 lv.2.1
    have w_of_EE_identity : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 triangular_action_conditions)
    have w_of_WEx_identity : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have W_cubed_zero := (Nat.mul_le_mul_right (N ^ 2) block_matrix_type).trans w_of_WEx_identity
    have W_Ex_zero_if_EE_eigen := bad_reduction_condition.trans (Nat.pow_le_pow_left w_of_EE_identity f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card w_of_EE_identity w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen
    refine lt_of_le_of_lt ?_ card
    have h_val_eq_max : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have extended_weight_root_height_bounds_3 := (Nat.mul_le_mul w_of_WEx_identity (h_val_eq_max (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have weight_two_lt_one_implies_seven_and_six_seven := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (h_val_eq_max _) (Nat.pow_le_pow_left W_Ex_zero_if_EE_eigen _)) (Nat.mul_le_mul (weight_two_lt_one_implies_seven_and_six_seven _ _ extended_weight_root_height_bounds_3) (Nat.mul_le_mul
      (weight_two_lt_one_implies_seven_and_six_seven _ _ (h_val_eq_max _)) (Nat.mul_le_mul (weight_two_lt_one_implies_seven_and_six_seven _ _ W_cubed_zero) (h_val_eq_max _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := E
  have v := mem_via_pairing h3 (membership_divisibility_monotone (one_dvd _) (matrix_right_inverse i)) (membership_divisibility_monotone (one_dvd _) (matrix_right_inverse j)) (hκ _ _ (integral_iff_unit_everywhere.2 fun _ => modular_set_implies_condition (matrix_right_inverse i))
    (integral_iff_unit_everywhere.2 fun _ => modular_set_implies_condition (matrix_right_inverse j)) e2)
  have r := k.hk (inverse_in_units_set h3 (matrix_right_inverse j).1).2 (k.trans (k.symm (matrix_left_inverse i)) (e1 ▸ matrix_left_inverse j))
  rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, right_inverse_in_units_set h3 (matrix_right_inverse j).1, one_p_adic_valuation_galois_2_2] at r
  have v' := membership_divisibility_monotone ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := existence_of_transformed_point h3 (pm_identity i)
  obtain ⟨B, fb, -⟩ := existence_of_transformed_point h3 (pm_identity j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, D4_vec_mul_injective⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, membership_divisibility_monotone ((dvd_mul_right _ _).mul_right _) v, ?_, k.conjugate_sandwich_eq_id (ga i) (ga j) (k.special_perm_commutes_with_product (gc i _ h_height_growth)
    (gc j _ h_height_growth) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 g_inverse_lipschitz.symm) (membership_divisibility_monotone (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (four_arg_typed_product i _ fa) (four_arg_typed_product j _ fb)
    (k.relation_transitive_kappa_relation_properties r (fa.mul_preservation _) fb)), k.conjugate_sandwich_eq_id (ga i) (ga j) (k.special_perm_commutes_with_product (gc i _ small_power_threshold) (gc j _ small_power_threshold) d2 D4_vec_mul_injective (hθ _ _ D4_vec_mul_injective.2.2.1 d2.2.2.1 eventually_property_c_at_top.symm) v' r
    (field_extension_rational_function_closure i) (field_extension_rational_function_closure j) r), ?_⟩
  · have := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _ _ (mem_set_implies_property h3 (target_set_mul_closed (ga i) (matrix_right_inverse i).1)) (mem_set_implies_property h3 (target_set_mul_closed (ga j) (matrix_right_inverse j).1)) bounded_height_and_index_main_implication
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (mem_eiff_intersection h3 ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small (approximation_main_estimate D _ s g.tower_one_lower_bound).1 e q).2 ⟨target_set_mul_closed (target_set_mul_closed (ga i) v.1) (inverse_in_units_set h3 (ga j)).2, this⟩
  · have := k.hk (inverse_in_units_set h3 (ga j)).2 (rel_implies ((q_bracket_bound i).mul_preservation _) (q_bracket_bound j) r)
    rwa [mul_p_adic_valuation_galois_2_5 (P j), right_inverse_in_units_set h3 (ga j), one_p_adic_valuation_galois_2_2, mul_p_adic_valuation_galois_2_5 (P i), mul_p_adic_valuation_galois_2_5] at this

theorem pigeonhole_commuting_element_exists : pigeonhole_commuting_element_p_adic_valuation_galois_2 := fun D C g s => let ⟨c, _, h⟩ := uniform_bound_exists_adic_approximation_submonoids ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem pigeonhole_for_fixed_n0 (n₀ : ℕ) : uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e c => ∀ M N, polynomially_bounded_polynomial_bounded_homomorphism e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let ⟨c, F, h⟩ := uniform_bound_exists_adic_approximation_submonoids ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function D C g s
  ⟨c + 1 + F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) hasDerivAt_product_scaled.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem adic_cover_finite_subcover : telescoping_average_bound := fun D C g s => (pigeonhole_for_fixed_n0 ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small approximation_main_estimate red property_one_from_group_and_function 1 D C g s).imp fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, conjugate_power_preserves_property v, w⟩⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
