import Proofs.adic_unit_group_membership
import Proofs.integral_extension_automorphism_2
import Proofs.commutator_pigeonhole
import Proofs.ultrametric_valuation_frobenius
import Proofs.equivariant_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix data_bundle_almost_complex_lattice_automorphic K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N : ℕ} {α : sq_matrix D.n ℚ} {a b k τ τ' : sq_matrix D.n (contraction_like_map p)} {q q' : primes_neq_p p} {r : ℝ}

def invertible_matrix_prop : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} _ _ => coprime_factorization_p_adic_valuation_galois_2 D p

theorem hom_of_inverse_matrix (h : D.Hom D α) (d : α.det ≠ 0) : D.Hom D α⁻¹ := ⟨parabolic_automorphism_structure.action_preserves_membership h.1 (mul_nonsing_inv _ d.isUnit), fun y m => by
  obtain ⟨x, m', rfl⟩ := (L.equiv_implies_bijective_and_image_containment ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.isUnit)).trans (Fintype.card_fin _), rfl, h⟩).2 m
  exact Set.mem_of_eq_of_mem ((hom_composition_action _ _ x).symm.trans (by rw [nonsing_inv_mul _ d.isUnit, hom_identity_action])) m'⟩
theorem relation_preserved_under_basis_vector (h : norm_bounded_by_p_adic_valuation_galois_2 q r a) (height_zero_real : 0 ≤ r) (i) : norm_bounded_by_p_adic_valuation_galois_2 q r (ad D.L _ (a *ᵥ Pi.single i 1)) := fun j k => by
  rw [mulVec_single_one, ad, Matrix.sum_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg height_zero_real fun l _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h l i))
theorem inverse_relation_from_unit (h : norm_bounded_by_p_adic_valuation_galois_2 q r (a - 1)) (height_zero_real : 0 ≤ r) (r1 : r < 1) (e : b * a = 1) : norm_bounded_by_p_adic_valuation_galois_2 q 1 b := fun i j => by
  haveI : Nonempty (Fin D.n × Fin D.n) := ⟨(i, j)⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Fin D.n × Fin D.n => ‖b x.1 x.2 q‖
  have := (rho_identity_quotient_lift_trivial.mono (le_max_left _ _)).add ((norm_bounded_by_p_adic_valuation_galois_2.mul (a := b) (fun i j => hx (i, j)) h (norm_nonneg _) height_zero_real).neg_2.mono (le_max_right _ _)) x.1 x.2
  rw [mul_sub, e, mul_one, neg_sub, add_sub_cancel] at this
  refine (hx (i, j)).trans ((le_max_iff.1 this).elim id fun c => ?_)
  nlinarith [norm_nonneg (b x.1 x.2 q)]
theorem membership_char_q_scaled (h : 0 < N) : p_adic_approximation_p_adic_valuation_galois_2 1 ((N : contraction_like_map p) • a) 0 ↔ ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q ‖(N : ℚ_[q.1.1])‖⁻¹ a :=
  integral_iff_unit_everywhere.trans (forall₃_congr fun q i j => by rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (norm_self_positive q h), ← norm_mul]; rfl)
theorem congruent_implies_prime_congruence (hp : p.Prime) {A B : sq_matrix D.n ℤ} (h : congruent_mod_n M A B) : p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat A)) (semiconj_map p (map_int_to_rat B)) := by
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using h
  exact equiv_of_eqv hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
    simpa [map_int_to_rat] using this⟩
theorem valuation_lt_instance (e : Loc p) (x : ℂ) : e.v.ν x < 1 ↔ e.w.V.valuation x < 1 := by
  by_cases z : x = 0
  · simp [z]
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos z), ← inv_le_one₀ (e.w.V.valuation.pos_iff.2 z), ← map_inv₀, ← map_inv₀,
    e.w.V.valuation_le_one_iff, e.valuation_power_set_bound]
theorem sigma_is_unit (e : Loc p) : e.w.near_frobenius_condition e.v.σ := fun x m => (valuation_lt_instance e _).1 ((e.v.fr x).2 ((e.valuation_power_set_bound x).1 m))

def ψ (q : primes_neq_p p) : contraction_like_map p →+* PadicAlgCl q.1.1 := (algebraMap _ _).comp (Pi.evalRingHom _ q)
variable (D) in
def polynomial_system_condition (q : primes_neq_p p) : Submonoid (sq_matrix D.n (contraction_like_map p)) := (U D.L _).comap (ψ q).mapMatrix
theorem mem_submonoid_iff_complex_unit : semiconj_map p α ∈ polynomial_system_condition D q ↔ le_pow_base_bound α ∈ U D.L ℂ := by
  obtain ⟨ι⟩ := E.ultrametric_frobenius_embedding.complex_padic_algcl_ring_equiv q.1.1
  have e : (ψ q).mapMatrix (semiconj_map p α) = α.map Rat.cast := Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[q.1.1] _) _
  rw [polynomial_system_condition, Submonoid.mem_comap, e]
  exact ⟨fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι.symm _).symm) (unipotent_map_ring_hom_adic_approximation_submonoids_3 ι.symm.toRingHom h),
    fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι _).symm) (unipotent_map_ring_hom_adic_approximation_submonoids_3 ι.toRingHom h)⟩
theorem submonoid_right_div_cancel (h : b ∈ polynomial_system_condition D q) (h' : a * b ∈ polynomial_system_condition D q) : a ∈ polynomial_system_condition D q := unipotent_left_division h (map_mul (ψ q).mapMatrix a b ▸ h')

theorem Z_F_family (q : primes_neq_p p) : ∃ χ : contraction_like_map p →+* ℂ, ∀ a, χ.mapMatrix a ∈ U D.L ℂ → a ∈ polynomial_system_condition D q :=
  let ⟨ι⟩ := E.ultrametric_frobenius_embedding.complex_padic_algcl_ring_equiv q.1.1
  ⟨ι.symm.toRingHom.comp (ψ q), fun a h => show (ψ q).mapMatrix a ∈ U D.L _ from Set.mem_of_eq_of_mem
    (Matrix.ext fun _ _ => (ι.apply_symm_apply _).symm) (unipotent_map_ring_hom_adic_approximation_submonoids_3 ι.toRingHom h)⟩
theorem property_R_monotone_with_params (matrix_block_embedding : combined_implications) (trace_norm_lt_one_implies_x_small : finite_class_number_property) {C : D.galois_descent_data_approximation_admissibility} (g : local_data_structure_weight_decomposition_proximity D C) : ∃ N, 0 < N ∧ ∀ (p : ℕ) (q : primes_neq_p p),
    (∀ a, is_good_transform D.L a → a ^ N ∈ polynomial_system_condition D q) ∧ ∃ cl : sq_matrix D.n (contraction_like_map p) → Fin N, ∀ a b, is_good_transform D.L a → is_good_transform D.L b → cl a = cl b → a * b⁻¹ ∈ polynomial_system_condition D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.approximation_main_estimate
  rw [← hP] at e
  obtain ⟨N, triangular_action_conditions, h1, cl, h2⟩ := trace_norm_lt_one_implies_x_small _ _ _ σ
  refine ⟨N, triangular_action_conditions, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := Z_F_family (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : sq_matrix D.n (contraction_like_map p) →+* sq_matrix D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(matrix_conjugate P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, is_good_transform D.L a → is_good_transform g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (ad_intertwining_map χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ algebraic_group_decomposition.G g.H₀ ⊤ ⊤ → a ∈ polynomial_system_condition D q := fun a h => let ⟨_, m, k⟩ := intertwining_unipotent_via_split_surjection P.mul_inv e (g_le_b matrix_block_embedding σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k

def trivial_at_other_places (q : primes_neq_p p) (u : sq_matrix D.n ℚ_[q.1.1]) (τ : sq_matrix D.n (contraction_like_map p)) : Prop := τ.map (· q) = u ∧ ∀ q', q' ≠ q → τ.map (· q') = 1
theorem cong_app_one (q : primes_neq_p p) : (1 : sq_matrix D.n (contraction_like_map p)).map (· q) = 1 := map_one (Pi.evalRingHom _ q).mapMatrix
theorem mul_maps_to_mul (q : primes_neq_p p) : (a * b).map (· q) = a.map (· q) * b.map (· q) := Matrix.map_mul (f := Pi.evalRingHom _ q)
theorem trivial_at_other_places.mul {u u'} (h : trivial_at_other_places q u τ) (h' : trivial_at_other_places q u' τ') : trivial_at_other_places q (u * u') (τ * τ') :=
  ⟨by rw [mul_maps_to_mul, h.1, h'.1], fun q' n => by rw [mul_maps_to_mul, h.2 q' n, h'.2 q' n, mul_one]⟩
theorem exists_trivial_at_other_places (u : sq_matrix D.n ℚ_[q.1.1]) : ∃ τ, trivial_at_other_places q u τ := by
  classical
  exact ⟨of fun i j => Function.update ((1 : sq_matrix D.n (contraction_like_map p)) i j) q (u i j), Matrix.ext fun _ _ => Function.update_self _ _ _,
    fun q' n => (Matrix.ext fun _ _ => Function.update_of_ne n _ _).trans (cong_app_one q')⟩
theorem sub_one_adic_close (h : τ.map (· q) = 1) (height_zero_real : 0 ≤ r) : norm_bounded_by_p_adic_valuation_galois_2 q r (τ - 1) := fun i j =>
  (norm_eq_zero.2 (sub_eq_zero.2 (congrFun₂ (h.trans (cong_app_one q).symm) i j))).trans_le height_zero_real

variable [Fact p.Prime]
theorem mem_set_pow_closed (h : a ∈ transfer_structure_congruence D p) (j : ℕ) : a ^ j ∈ transfer_structure_congruence D p := by
  induction j with
  | zero => rw [pow_zero]; exact special_set_subset_of_target zero_set_in_family
  | succ j ih => rw [pow_succ]; exact target_set_mul_closed ih h
theorem exists_group_elem_scaling (trace_norm_lt_one_implies_x_small : finite_class_number_property) {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) (h : le_pow_base_bound α ∈ U D.L ℂ) {c : matrix_degree_bounded.refined_local_solution_data e.w C e.s M} {x y E} (on : c.is_pull_family x y E) :
    ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E * le_pow_base_bound α = g * E := by
  have g2 : U e.s.L ℂ ≤ algebraic_group_decomposition.G e.H ⊤ ⊤ := e.hH.2.1 ▸ u_bounded_between_zero_and_c trace_norm_lt_one_implies_x_small e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := finite_selection_bound (L.M_nonsingular D.mem) (e.hH.2.1 ▸ e.hH.1.transpose_relation) f1 f2
  exact (intertwining_unipotent_via_split_surjection s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
theorem exists_transition_and_convergence {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) {y} (h : y ∈ D.X) : ∃ y' u, C.is_Galois_equivariant_pair e.v.σ y y' u ∧
    matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (fun i => e.v.σ (C.θ 3 y i)) (C.θ 3 y') :=
  let ⟨a, b⟩ := C.ex 3 _ three_pos dvd_rfl (e.M_of.fix _ (.inl (sigma_is_unit e.toLoc))).1
  let ⟨y', u, m, c⟩ := a y h
  ⟨y', u, m, (b _ _ _ m c).2.2⟩
variable (h3 : 3 < p)
include h3
theorem mem_set_implies_property (h : a ∈ transfer_structure_congruence D p) : is_good_transform D.L a := by
  refine ⟨⟨⟨a, _, right_inverse_in_units_set h3 h, left_inverse_in_units_set h3 h⟩, rfl⟩, ?_⟩
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  refine parabolic_automorphism_structure.mul (ad_intertwining_map (to_rat_alg_hom p) h1.2.1.1) (of_commute_condition fun i => prime_gt_three_implies_equal hasDerivAt_product_scaled h3 fun M l => equiv_iff_valuation.2 fun q => ?_)
  obtain ⟨γ, g, e⟩ := h2 M l.1 l.2.2
  replace e := equiv_iff_valuation.1 e q
  have a1 := e.symm.sandwich_mul_distrib (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (special_set_implies_condition h2) (relation_preserved_under_basis_vector rho_identity_quotient_lift_trivial one_pos.le i)
  have a2 := relation_preserved_under_basis_vector e (norm_nonneg _) i
  rw [one_mulVec, show semiconj_map p (int_vec_to_rat γ) * _ = _ from ad_intertwining_map (to_rat_alg_hom p) (unit_for g).2.1.1 _] at a1
  rw [sub_mulVec, L.ad_subtractive_simultaneous_diagonalization_lie] at a2
  exact a1.trans (a2.sandwich_mul_distrib e (norm_nonneg _) (relation_preserved_under_basis_vector (base_element_satisfies_condition γ) one_pos.le i) (special_set_implies_condition h2))
theorem coprime_condition_implies_membership (i : τ * τ' = 1) (h : ∀ M, 0 < M → ∃ d α, Nat.Coprime d p ∧ multiplier_structure D D d α ∧ p_adic_approximation_p_adic_valuation_galois_2 M (τ' * semiconj_map p α) 1 ∧
    ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α⁻¹ * τ)) : τ ∈ transfer_structure_congruence D p := by
  obtain ⟨d₀, α₀, c₀, a1, a2, a3⟩ := h 3 three_pos
  have e : ∀ x y : sq_matrix D.n (contraction_like_map p), x * τ * (τ' * y) = x * y := fun x y => by rw [mul_assoc, ← mul_assoc τ, i, one_mul]
  refine ⟨_, _, semiconj_map p α₀⁻¹ * τ, a1, by rw [← mul_assoc, det_mul_inv_eq_one a1, one_mul], fun M m c => ?_⟩
  obtain ⟨d, α, c₁, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h (3 * M) (by positivity)
  have t : ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q ‖((3 * M : ℕ) : ℚ_[q.1.1])‖ (semiconj_map p (α₀⁻¹ * α) - semiconj_map p α₀⁻¹ * τ) := fun q => by
    have := (integral_zero_diff (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 k_leq_R_bound q) (norm_nonneg _) (a3 q) rho_identity_quotient_lift_trivial
    rwa [e, mul_one, ← map_preserves_multiplication_p_adic_valuation_galois_2] at this
  have k := mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism a1) bound_iterated
  obtain ⟨γ, g, e'⟩ := lift_to_set_member k (c₀.mul_left c₁) three_pos (abs_le_one_cases h3) ⟨alpha_construction_in_target_set k, equiv_iff_valuation.2 fun q => ((t q).mono
    (norm_monotone_divisibility q (dvd_mul_right _ _))).trans (difference_of_units_is_unit (equiv_iff_valuation.1 a2 q) (norm_nonneg _) ((e _ _).trans (inv_det_mul_det_eq_one a1)) (mul_one 1) (a3 q) rho_identity_quotient_lift_trivial),
    integral_iff_unit_everywhere.2 fun q => by
      rw [map_preserves_multiplication_p_adic_valuation_galois_2, Matrix.mul_inv_rev, det_inv_eq_inv_det bound_iterated, inv_eq_left_inv (det_mul_inv_eq_one a1), ← e]
      exact (card_le_two_pow_T q).hasDeriv_mul_eventuallyEq ((equiv_iff_valuation.1 a2 q).integral_of_close_and_integral (nat_le_pow_T q 3) rho_identity_quotient_lift_trivial)⟩
  exact ⟨γ, g, equiv_iff_valuation.2 fun q => e' ▸ (t q).mono (norm_monotone_divisibility q (dvd_mul_left _ _))⟩
theorem exists_tau_in_set_satisfying_relation (map_preserves_matrix : E.nilpotent_exp_approximation) (implies_E : E.is_constructible_curve D) {u : sq_matrix D.n ℚ_[q.1.1]} (h : u ∈ U D.L _) : ∃ τ ∈ transfer_structure_congruence D p, trivial_at_other_places q u τ := by
  refine unipotent_group_induction (P := fun u => ∃ τ ∈ transfer_structure_congruence D p, trivial_at_other_places q u τ) ⟨1, special_set_subset_of_target zero_set_in_family, cong_app_one q, fun q' _ => cong_app_one q'⟩ (fun Z z => ?_)
    (fun _ _ _ _ ⟨τ, a, b⟩ ⟨τ', a', b'⟩ => ⟨_, target_set_mul_closed a a', b.mul b'⟩) h
  obtain ⟨τ, t⟩ := exists_trivial_at_other_places (exp (ad D.L _ Z))
  obtain ⟨τ', t'⟩ := exists_trivial_at_other_places (exp (-ad D.L _ Z))
  have i : τ * τ' = 1 := prime_gt_three_implies_equal hasDerivAt_product_scaled h3 fun M _ => equiv_iff_valuation.2 fun q' => sub_one_adic_close (by
    by_cases c : q' = q
    exacts [c ▸ (t.mul t').1.trans z.exp_mul_exp_neg_self, (t.mul t').2 q' c]) (norm_nonneg _)
  obtain ⟨B, e_base_sequence, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => τ' x.1 x.2 q).isBounded.exists_pos_norm_le
  refine ⟨τ, coprime_condition_implies_membership h3 i fun M m => ?_, t⟩
  obtain ⟨M', m', c', -, n'⟩ := index_var q.1.2 m
  have o := norm_self_positive q (Nat.mul_pos m q.1.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩, iterate_ack_four_le_ack_six⟩, a7⟩ := map_preserves_matrix D q.1.1 M' Z implies_E m' c' z _ (div_pos o e_base_sequence)
  have k := iff_integral_extension_automorphism.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, hom_of_inverse_matrix a1 a3, ⟨A, a_le_t_minus_invR_times_J_with_Q⟩, A', ackermann_bound_by_A⟩
  have s : norm_bounded_by_p_adic_valuation_galois_2 q ‖((M * q.1.1 : ℕ) : ℚ_[q.1.1])‖ (τ' * semiconj_map p α - 1) := by
    rw [← mul_div_cancel₀ ‖_‖ e_base_sequence.ne', ← mul_eq_one_comm.1 i, ← mul_sub]
    rw [← t.1] at a7
    exact norm_bounded_by_p_adic_valuation_galois_2.mul (fun i j => hB _ ⟨(i, j), rfl⟩) (fun i j => (a7 i j).le) e_base_sequence.le (div_pos o e_base_sequence).le
  refine ⟨_, α, distance_bound_for_approximants_probabilistic_independence_bounds hasDerivAt_product_scaled q j, k, equiv_iff_valuation.2 fun q' => ?_, fun q' => ?_⟩ <;> by_cases c : q' = q
  · exact c ▸ s.mono (norm_monotone_divisibility q (dvd_mul_right _ _))
  · have := (sub_one_adic_close (t'.2 q' c) (norm_nonneg _)).sandwich_mul_distrib (b := semiconj_map p α) (b' := semiconj_map p 1) (fun i j => (equiv_of_eqv q.1.2 iterate_ack_four_le_ack_six i j ⟨q'.1, fun e =>
      c (Subtype.ext (Subtype.ext e))⟩).trans_eq (n' _)) (norm_nonneg _) ((sub_one_adic_close (t'.2 q' c) le_rfl).integral_of_close_and_integral one_pos.le rho_identity_quotient_lift_trivial)
      (by rw [map_preserves_one_p_adic_valuation_galois_2]; exact rho_identity_quotient_lift_trivial)
    rwa [map_preserves_one_p_adic_valuation_galois_2, mul_one] at this
  · exact c ▸ inverse_relation_from_unit s o.le ((norm_monotone_divisibility q (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one) (by
      rw [mul_assoc, ← mul_assoc τ, i, one_mul, inv_det_mul_det_eq_one k])
  · exact ((det_is_unit_in_completion (inv_integral_extension_automorphism k)).mono (by
      rw [Nat.cast_pow, norm_pow, p_is_nonunit q.1.2 ⟨q'.1, fun e => c (Subtype.ext (Subtype.ext e))⟩, one_pow, inv_one])).hasDeriv_mul_eventuallyEq
      ((sub_one_adic_close (t.2 q' c) le_rfl).integral_of_close_and_integral one_pos.le rho_identity_quotient_lift_trivial)
theorem exists_u_prime_in_set {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) {y y' u} (h : C.is_Galois_equivariant_pair e.v.σ y y' u) : ∃ u' ∈ unit_approximation_set D p 3, structure_good_function u u' := by
  obtain ⟨u', l⟩ := ultralimit hasDerivAt_product_scaled (fun M => semiconj_map p (map_int_to_rat (u M))) fun M M' m _ d => congruent_implies_prime_congruence hasDerivAt_product_scaled ((C.wf _ _ _ _ h).2.2.2.1 M M' m d)
  obtain ⟨⟨j, d1⟩, -, d2, -⟩ := e.M_of.opaque_composition_claim
  have k := power_construction_in_modular_set d1 d2
  have : u' * (semiconj_map p e.δ)⁻¹ ∈ compatible_subring_structure D p := fun M m c => by
    obtain ⟨_, -, a⟩ := C.lin (3 * M) _ _ _ _ (by positivity) (dvd_mul_right _ _) h
    obtain ⟨x', v, a1, a2⟩ := (a D.y₀ e.tower_one_lower_bound.1.1).1
    obtain ⟨γ, g, -, b, -⟩ := e.M_of.gamma_component_divisibility.1 _ _ _ (sigma_is_unit e.toLoc) a1 M 0 c
    refine ⟨γ, g, equiv_iff_valuation.2 fun q => ?_⟩
    have := ((((equiv_iff_valuation.1 (equiv_of_eqv hasDerivAt_product_scaled b) q).trans (equiv_iff_valuation.1 (congruent_implies_prime_congruence hasDerivAt_product_scaled a2) q)).trans (equiv_iff_valuation.1 (l _ (by positivity)
      ((abs_le_one_cases h3).mul_left c)) q)).mono (norm_monotone_divisibility q (dvd_mul_left M 3))).mul (integral_iff_unit_everywhere.1 k.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, right_inverse_in_units_set h3 k.1, mul_one] at this
  have m := modular_set_mul_closed (unit_in_level_set h3 this) k
  rw [mul_assoc, left_inverse_in_units_set h3 k.1, mul_one] at m
  exact ⟨u', m, l⟩
omit h3 in
theorem monomial_sum_is_homogeneous : refinement_property := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, unit_in_level_set h3 (gamma_construction_in_special_set g), fun M m _ => congruent_implies_prime_congruence hasDerivAt_product_scaled (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := exists_transition_and_convergence e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := exists_u_prime_in_set h3 e m
    refine ⟨a * b, modular_set_mul_closed a1 bound_iterated, fun M m c => equiv_iff_valuation.2 fun q => norm_bounded_by_p_adic_valuation_galois_2.trans ?_ ((equiv_iff_valuation.1 (a2 M m c) q).sandwich_mul_distrib
      (equiv_iff_valuation.1 (k_leq_R_bound M m c) q) (norm_nonneg _) (int_reduction_norm_bounded _) (modular_set_implies_condition bound_iterated))⟩
    have := (equiv_iff_valuation.1 (congruent_implies_prime_congruence hasDerivAt_product_scaled (L.relation_M_multiplicative (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, mul_integral_extension_automorphism_2, map_preserves_multiplication_p_adic_valuation_galois_2] at this⟩

variable (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : combined_implications)
include ideal_map_preservation matrix_block_embedding
theorem norm_condition_implies_membership (h : a ∈ transfer_structure_congruence D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : norm_bounded_by_p_adic_valuation_galois_2 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ polynomial_system_condition D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine Z_satisfies_relation ideal_map_preservation matrix_block_embedding (L.M_nonsingular D.mem) (invertibility_preserved_under_map (ψ q) (mem_set_implies_property h3 h)) (pow_nonneg (norm_self_positive q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (norm_self_positive q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (p_is_nonunit t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem set_implies_mem_2 (h : k ∈ unit_approximation_set D p 3) : k ∈ polynomial_system_condition D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  norm_condition_implies_membership h3 ideal_map_preservation matrix_block_embedding h.1 (j := 1) one_lt_two (by rw [pow_one]; exact equiv_iff_valuation.1 h.2.1 _)
theorem set_implies_mem (h : k ∈ compatible_subring_structure D p) : k ∈ polynomial_system_condition D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (distance_bound_for_approximants_probabilistic_independence_bounds hasDerivAt_product_scaled q 2)
  have := mul_mem (mem_submonoid_iff_complex_unit.2 (mem_submonoid_iff_complex_unit.1 (set_implies_mem_2 h3 ideal_map_preservation matrix_block_embedding (unit_in_level_set h3 (gamma_construction_in_special_set g))))) (norm_condition_implies_membership h3 ideal_map_preservation matrix_block_embedding (q := q) (j := 2)
    (target_set_mul_closed (alpha_construction_in_target_set (inv_integral_extension_automorphism (unit_for g))) (special_set_subset_of_target h)) (by have := q.1.2.two_le; omega) (by
      rw [← inv_det_mul_det_eq_one (unit_for g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, is_unit_inverse, ← one_mul ‖_‖]
      exact (base_element_satisfies_condition _).mul (equiv_iff_valuation.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, det_mul_inv_eq_one (unit_for g), one_mul] at this
theorem set_implies_mem_q (h : k ∈ unit_approximation_set D p 3) : k ∈ polynomial_system_condition D q := by
  have := set_implies_mem_2 h3 ideal_map_preservation matrix_block_embedding h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (mem_submonoid_iff_complex_unit.2 (mem_submonoid_iff_complex_unit.1 (submonoid_right_div_cancel (set_implies_mem h3 ideal_map_preservation matrix_block_embedding h2) this))) (set_implies_mem h3 ideal_map_preservation matrix_block_embedding h2)
theorem mem_eiff_intersection (trace_norm_lt_one_implies_x_small : finite_class_number_property) (implies_E : E.is_constructible_curve D) {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) (q : primes_neq_p p) : a ∈ e.good_p_adic_elements ↔ a ∈ transfer_structure_congruence D p ∧ a ∈ polynomial_system_condition D q := by
  have hk : (transpose_relation e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.transpose_relation
  have g1 : algebraic_group_decomposition.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ g_le_b matrix_block_embedding e.hH.1
  constructor
  · rintro ⟨d, α, k, matrix_right_inverse, a1, rfl, h⟩
    refine ⟨target_set_mul_closed (alpha_construction_in_target_set a1) matrix_right_inverse.1, mul_mem (mem_submonoid_iff_complex_unit.2 ?_) (set_implies_mem_q h3 ideal_map_preservation matrix_block_embedding matrix_right_inverse)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.M_of.gamma_component_divisibility.2
    obtain ⟨c, m, x, E, on⟩ := e.full_system_cond.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, l_fixes_vector_c, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, cancellation_mod_three⟩ := finite_selection_bound (L.M_nonsingular D.mem) hk f1 f2
    have existence_bound_nat_param : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [cancellation_mod_three, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := intertwining_unipotent_transfer (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (cancellation_mod_three x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← intertwining_matrix_power (existence_bound_nat_param x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, existence_bound_nat_param x⟩) (g1 m')
    have c1 : S * E ∈ compose_single D.L ℂ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact integral_scaling_membership implies_E (h_complexity_nn := 1 - S * E) (fun x => (l_fixes_vector_c _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, central_idempotent_commutes_with_unit c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, matrix_right_inverse⟩, h⟩
    exact ⟨d, α, k, unit_in_level_set h3 matrix_right_inverse, a1, rfl, fun _ _ _ _ _ => exists_group_elem_scaling trace_norm_lt_one_implies_x_small e (mem_submonoid_iff_complex_unit.1 (submonoid_right_div_cancel (set_implies_mem h3 ideal_map_preservation matrix_block_embedding matrix_right_inverse) h))⟩
omit h3

theorem main_result_group_scaling (trace_norm_lt_one_implies_x_small : finite_class_number_property) : uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ d α, multiplier_structure D D d α → semiconj_map p α ∈ unit_approximation_set D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.is_pull_family x y E →
    ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E * le_pow_base_bound α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => exists_group_elem_scaling trace_norm_lt_one_implies_x_small e (mem_submonoid_iff_complex_unit.1 (set_implies_mem_2 h3 ideal_map_preservation matrix_block_embedding m))⟩

theorem property_downward (trace_norm_lt_one_implies_x_small : finite_class_number_property) (approximation_main_estimate : auxiliary_field_reduction) : joint_property_prop := fun D _ g s => by
  obtain ⟨N, triangular_action_conditions, h⟩ := property_R_monotone_with_params matrix_block_embedding trace_norm_lt_one_implies_x_small g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => mem_eiff_intersection (a := a) h3 ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small (approximation_main_estimate D _ s g.tower_one_lower_bound).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨mem_set_implies_property h3 m, (k (reduction_type_nonempty p).some _).2 ⟨mem_set_pow_closed m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (mem_set_implies_property h3 m)) 3⟩⟩⟩

theorem six_zero_instance (trace_norm_lt_one_implies_x_small : finite_class_number_property) (approximation_main_estimate : auxiliary_field_reduction) (map_preserves_matrix : E.nilpotent_exp_approximation) (main_result_assembly_adic_approximation_submonoids : invertible_matrix_prop) : ring_structure_axiom := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := matrix_block_embedding _ D.L (L.M_nonsingular D.mem)
  obtain ⟨c', -, main_result_assembly_adic_approximation_submonoids⟩ := main_result_assembly_adic_approximation_submonoids D C g s
  have implies_E := (approximation_main_estimate D _ s g.tower_one_lower_bound).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => mem_eiff_intersection (a := a) h3 ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small implies_E e q
  obtain ⟨q⟩ := reduction_type_nonempty p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => exists_u_prime_in_set h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨special_set_subset_of_target zero_set_in_family, fun a m => ⟨(mem_set_implies_property h3 m).1, (inverse_in_units_set h3 m).2, fun _ => target_set_mul_closed m⟩⟩
    · simp only [gi q]
      exact ⟨⟨special_set_subset_of_target zero_set_in_family, one_mem _⟩, fun a m => ⟨(mem_set_implies_property h3 m.1).1, ⟨(inverse_in_units_set h3 m.1).2, submonoid_right_div_cancel m.2 (by
        rw [left_inverse_in_units_set h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨target_set_mul_closed m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨one_in_modular_set, fun a m => ⟨(mem_set_implies_property h3 m.1).1, inverse_in_level_set h3 m, fun _ => modular_set_mul_closed m⟩⟩
  · have u := (mem_set_implies_property h3 m).1
    obtain ⟨d, α, k, a1, rfl, matrix_right_inverse⟩ := m
    refine ⟨d, a1.1, u, (membership_char_q_scaled a1.1).2 fun q => ?_, (membership_char_q_scaled a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (det_is_unit_in_completion a1).mul (special_set_implies_condition matrix_right_inverse) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, det_inv_eq_inv_det a1]
      simpa only [one_mul] using (integral_iff_unit_everywhere.1 (unit_in_level_set h3 matrix_right_inverse).2.2 q).mul (det_is_unit_in_completion (inv_integral_extension_automorphism a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := product_sum_eval h3 (main_result_assembly_adic_approximation_submonoids p e eg (by omega)) m
    exact ⟨d, _, a1, inv_integral_extension_automorphism a2, by rwa [inv_eq_left_inv (det_mul_inv_eq_one a2)]⟩
  · obtain ⟨u, u1, double_submodule_via_product⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := exists_tau_in_set_satisfying_relation h3 map_preserves_matrix implies_E u1
    exact ⟨τ, (gi q τ).2 ⟨t1, unipotent_map_ring_hom_adic_approximation_submonoids_3 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [double_submodule_via_product x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
